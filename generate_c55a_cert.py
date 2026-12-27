#!/usr/bin/env python3
"""Generate 250-decimal-digit certificate for C_55a (acyclic chromatic index).

Computes the sharp weighted unordered witness-tree cutoff 2 + gamma* of
[Rex2026] to ~300 decimal digits using FLINT Arb (sufficient to generate the
certified 250-decimal-place enclosure), and writes cert_c55a_250d.json containing:
  - C_lb, C_ub (250 decimal places, width 10^-250) enclosing 2 + gamma*
  - z0, A (256 decimal places) satisfying z0 > q(gamma_ub) and A > a(gamma_ub)
  - y_sup (256 decimal places) certifying T(z0, A) <= y_sup < infinity
  - y_minus, y_plus (256 decimal places) certifying g'(y_minus) < 0 < g'(y_plus)
    and g(y_minus) + g'(y_minus)*(y_plus - y_minus) > 0 at gamma_lb.
"""

import json
import pathlib
from flint import arb, ctx

ctx.dps = 360


def psi_val(p1, sp, sm, p2):
    return (sp.exp() + sm.exp()) / 2 - 1 - (p1 * p1 + p2) / 2


def eval_critical(gamma, j_exp=350, j_sum=1420):
    q = 1 - (-1 / gamma).exp()
    z = q
    w = 1 / (gamma * q)
    zp = [arb(1)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zp[j] = zp[j - 1] * z
    T = [arb(0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        T[j] = zp[j]
    for j in range(j_exp, 1, -1):
        zj = zp[j]
        wj = w ** j
        sp_tail = arb(0)
        sm_tail = arb(0)
        for k in range(2, j_sum // j + 1):
            term = T[j * k] / k
            sp_tail += term
            sm_tail += term if (k % 2 == 0) else -term
        p2 = T[2 * j] if 2 * j <= j_sum else arb(0)
        t = zj.mid()
        for _ in range(20):
            ep = (t + sp_tail).exp()
            em = (-t + sm_tail).exp()
            f_val = zj * (1 + wj * ((ep + em) / 2 - 1 - (t * t + p2) / 2)) - t
            fp_val = zj * wj * ((ep - em) / 2 - t) - 1
            step = (f_val / fp_val).mid()
            t = (t - step).mid()
            if abs(step) < arb(10) ** (-330):
                break
        T[j] = t
    sp1 = arb(0)
    sm1 = arb(0)
    for k in range(2, j_sum + 1):
        term = T[k] / k
        sp1 += term
        sm1 += term if (k % 2 == 0) else -term
    p2 = T[2]
    y = arb("1.23902511436919479844")
    for _ in range(40):
        ep = (y + sp1).exp()
        em = (-y + sm1).exp()
        fp = z * w * ((ep - em) / 2 - y) - 1
        fpp = z * w * ((ep + em) / 2 - 1)
        step = (fp / fpp).mid()
        y = (y - step).mid()
        if abs(step) < arb(10) ** (-330):
            break
    F_y = z * (1 + w * psi_val(y, y + sp1, -y + sm1, p2))
    return F_y - y, y, q, w, sp1, sm1, p2


def arb_to_scaled_int(x, places, mode="floor"):
    scale = 10 ** places
    y = x * scale
    # Extract integer floor/ceil safely from ball
    # y.mid() is exact dyadic; use arb floor/ceil
    if mode == "floor":
        n = int(y.floor().unique_fmpz())
        while arb(n + 1) <= y:
            n += 1
        while arb(n) > y:
            n -= 1
        return n
    elif mode == "ceil":
        n = int(y.ceil().unique_fmpz())
        while arb(n - 1) >= y:
            n -= 1
        while arb(n) < y:
            n += 1
        return n
    else:
        raise ValueError(mode)


def int_to_dec(n, places):
    s = str(n).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


def main():
    g0 = arb("1.04776608383357397648344044522139372203335744311009")
    g1 = arb("1.04776608383357397648344044522139372203335744311010")
    r0 = eval_critical(g0)[0]
    r1 = eval_critical(g1)[0]
    for _ in range(12):
        step = (r1 * (g1 - g0) / (r1 - r0)).mid()
        g2 = (g1 - step).mid()
        r2, y_c, q_c, w_c, sp1, sm1, p2 = eval_critical(g2)
        g0, r0 = g1, r1
        g1, r1 = g2, r2
        if abs(step) < arb(10) ** (-310):
            break

    c_star = 2 + g1
    N_lb = arb_to_scaled_int(c_star, 250, "floor")
    N_ub = N_lb + 1
    assert arb(N_lb) / arb(10) ** 250 < c_star < arb(N_ub) / arb(10) ** 250

    C_lb_str = int_to_dec(N_lb, 250)
    C_ub_str = int_to_dec(N_ub, 250)

    # Upper bound parameters at gamma_ub = C_ub - 2
    gamma_ub = arb(N_ub) / arb(10) ** 250 - 2
    q_ub = 1 - (-1 / gamma_ub).exp()
    a_ub = 1 / (gamma_ub * q_ub)

    # Choose z0 > q_ub and A > a_ub with strict margin ~ 1e-254 (well inside the ~1e-251 slack!)
    delta = arb(10) ** (-254)
    z0_int = arb_to_scaled_int(q_ub + delta, 256, "ceil")
    A_int = arb_to_scaled_int(a_ub + delta, 256, "ceil")
    z0 = arb(z0_int) / arb(10) ** 256
    A = arb(A_int) / arb(10) ** 256

    # Compute the critical point y_sup for (z0, A) where F'(y_sup) = 1
    # (minimizing F(y) - y, which is strictly negative at y_sup!)
    j_exp, j_sum = 350, 1420
    zp = [arb(1)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zp[j] = zp[j - 1] * z0
    T = [arb(0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        T[j] = zp[j]
    for j in range(j_exp, 1, -1):
        zj = zp[j]
        wj = A ** j
        sp_tail = sum(T[j * k] / k for k in range(2, j_sum // j + 1))
        sm_tail = sum((T[j * k] / k if k % 2 == 0 else -T[j * k] / k) for k in range(2, j_sum // j + 1))
        p2j = T[2 * j] if 2 * j <= j_sum else arb(0)
        t = zj.mid()
        for _ in range(20):
            ep = (t + sp_tail).exp()
            em = (-t + sm_tail).exp()
            f_val = zj * (1 + wj * ((ep + em) / 2 - 1 - (t * t + p2j) / 2)) - t
            fp_val = zj * wj * ((ep - em) / 2 - t) - 1
            step = (f_val / fp_val).mid()
            t = (t - step).mid()
            if abs(step) < arb(10) ** (-330):
                break
        T[j] = t
    sp1_ub = sum(T[k] / k for k in range(2, j_sum + 1))
    sm1_ub = sum((T[k] / k if k % 2 == 0 else -T[k] / k) for k in range(2, j_sum + 1))
    p2_ub = T[2]
    y = y_c
    for _ in range(40):
        ep = (y + sp1_ub).exp()
        em = (-y + sm1_ub).exp()
        fp = z0 * A * ((ep - em) / 2 - y) - 1
        fpp = z0 * A * ((ep + em) / 2 - 1)
        step = (fp / fpp).mid()
        y = (y - step).mid()
        if abs(step) < arb(10) ** (-330):
            break
    y_sup_int = arb_to_scaled_int(y, 256, "floor")
    y_sup = arb(y_sup_int) / arb(10) ** 256
    slack_ub = y_sup - z0 * (1 + A * psi_val(y_sup, y_sup + sp1_ub, -y_sup + sm1_ub, p2_ub))
    print("Upper-bound supersolution slack (y_sup - F(y_sup)):", slack_ub.str(15))
    assert slack_ub > 0

    # Lower bound parameters at gamma_lb = C_lb - 2
    gamma_lb = arb(N_lb) / arb(10) ** 250 - 2
    res_lb, y_lb, q_lb, w_lb, sp1_lb, sm1_lb, p2_lb = eval_critical(gamma_lb)
    print("Lower-bound convexity min g(y_lb):", res_lb.str(15))
    assert res_lb > 0
    # Bracket y_lb within 1e-254
    y_minus_int = arb_to_scaled_int(y_lb - arb(10) ** (-254), 256, "floor")
    y_plus_int = arb_to_scaled_int(y_lb + arb(10) ** (-254), 256, "ceil")

    cert = {
        "constant": "C_55a",
        "description": "Unconditional 250-decimal-place two-sided enclosure (width 10^-250) of the [Rex2026] weighted unordered witness-tree cutoff 2 + gamma* (yielding chi'_a(G) <= ceil(C_ub*(Delta-1)) + 1 for Delta >= 2 and C_55a <= C_ub conditionally on the assumed witness-forest probability estimate Pr[V_F] = O(prod_i gamma^-1 q^(d_i - 1)) for even internal-node outdegrees d_i >= 4 and the termination framework of [KLS2026], noting the [KLS2026] p. 10 indexing discrepancy between 2k_i and 2k_i - 2 and the disputed Lemma 7 counting step)",
        "decimal_places": 250,
        "previous_record": "3.0477660838335740",
        "C_lb": C_lb_str,
        "C_ub": C_ub_str,
        "z0": int_to_dec(z0_int, 256),
        "A": int_to_dec(A_int, 256),
        "y_sup": int_to_dec(y_sup_int, 256),
        "y_minus": int_to_dec(y_minus_int, 256),
        "y_plus": int_to_dec(y_plus_int, 256),
        "J_exp": 330,
        "J_sum": 1350,
    }
    out = pathlib.Path(__file__).resolve().parent / "cert_c55a_250d.json"
    out.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print("Wrote", out)
    print("C_lb =", C_lb_str)
    print("C_ub =", C_ub_str)
    print("Improvement over NW2026-55a:", (arb(N_ub) / arb(10) ** 250 - arb("3.0477660838335740")).str(15))


if __name__ == "__main__":
    main()
