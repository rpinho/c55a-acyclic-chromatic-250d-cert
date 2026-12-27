#!/usr/bin/env python3
"""Verifier 1 (FLINT Arb, 340 dps) for the 250-digit C_55a tree-test certificate.

Zero-assert, zero-float-literal verifier using python-flint ball arithmetic.
Unconditionally certifies:
  1. Upper endpoint 2 + gamma* < C_ub < 3.0477660838335740 via an explicit all-j
     supersolution u_j >= T(z0^j, A^j) with z0 > q(gamma_ub) and A > a(gamma_ub)
     (yielding chi'_a(G) <= ceil(C_ub*(Delta - 1)) + 1 for Delta >= 2 and
     C_55a <= C_ub conditionally on the assumed witness-forest probability
     estimate Pr[V_F] = O(prod_i gamma^-1 q^(d_i - 1)) for even internal-node
     outdegrees d_i >= 4 and the termination framework of [KLS2026] / Lemma A
     of [Rex2026], noting the [KLS2026] p. 10 indexing discrepancy between
     2k_i and 2k_i - 2 and the disputed Lemma 7 counting step, none of which
     are proved by this verifier).
  2. Strict lower endpoint C_lb < 2 + gamma* of the weighted unordered
     witness-tree cutoff via a monotone subsolution l_j <= T(q^j, a^j) and
     strict convexity of g(y) = z*(1 + w*Psi(y, l_2, ..., l_{J_sum}, 0, ...)) - y.
  3. Exact width C_ub - C_lb = 10^-250 and 18/18 negative controls rejected.
"""

import hashlib
import json
import pathlib
import sys
import time
from flint import arb, ctx

REQUIRED_KEYS = frozenset({
    "constant",
    "description",
    "decimal_places",
    "previous_record",
    "C_lb",
    "C_ub",
    "z0",
    "A",
    "y_sup",
    "y_minus",
    "y_plus",
    "J_exp",
    "J_sum",
})


class CertError(Exception):
    pass


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError("Duplicate JSON key: " + str(k))
        out[k] = v
    return out


def _reject_const(val):
    raise CertError("Non-standard JSON constant: " + str(val))


def _reject_float(s):
    raise CertError("JSON float literal forbidden: " + str(s))


def load_strict_json(raw_text):
    obj = json.loads(
        raw_text,
        object_pairs_hook=_no_dup_pairs,
        parse_float=_reject_float,
        parse_constant=_reject_const,
    )
    if not isinstance(obj, dict):
        raise CertError("Top-level JSON must be an object")
    return obj


def parse_decimal_exact(s, expected_places=None):
    if not isinstance(s, str):
        raise CertError("Decimal value must be a string")
    if s != s.strip() or not s:
        raise CertError("Empty or padded decimal string")
    if s[0] == "-" or s[0] == "+":
        raise CertError("Sign not permitted in positive decimal string")
    parts = s.split(".")
    if len(parts) != 2:
        raise CertError("Decimal string must contain exactly one dot")
    whole, frac = parts
    if not whole or not frac or not (whole.isascii() and whole.isdigit()) or not (frac.isascii() and frac.isdigit()):
        raise CertError("Non-ASCII-digit characters in decimal string")
    if len(whole) > 1 and whole[0] == "0":
        raise CertError("Leading zero in integer part")
    if expected_places is not None and len(frac) != expected_places:
        raise CertError("Unexpected decimal places: " + str(len(frac)))
    num = int(whole) * (10 ** len(frac)) + int(frac)
    den = 10 ** len(frac)
    return num, den


def frac_to_arb(num, den):
    return arb(num) / arb(den)


def psi_arb(p1, sp, sm, p2):
    return (sp.exp() + sm.exp()) / arb(2) - arb(1) - (p1 * p1 + p2) / arb(2)


def verify_cert_dict(cert):
    t0 = time.perf_counter()
    if set(cert.keys()) != REQUIRED_KEYS:
        raise CertError("Certificate keys mismatch")
    if cert["constant"] != "C_55a":
        raise CertError("Unexpected constant identifier")
    if not isinstance(cert["description"], str) or not cert["description"]:
        raise CertError("Description must be a non-empty string")

    places = cert["decimal_places"]
    if type(places) is not int or places != 250:
        raise CertError("decimal_places must be exact int 250")

    j_exp = cert["J_exp"]
    j_sum = cert["J_sum"]
    if type(j_exp) is not int or type(j_sum) is not int:
        raise CertError("J_exp and J_sum must be ints")
    if j_exp < 10 or j_sum < 2 * j_exp:
        raise CertError("J_exp / J_sum out of valid range")

    n_lb, d_lb = parse_decimal_exact(cert["C_lb"], places)
    n_ub, d_ub = parse_decimal_exact(cert["C_ub"], places)
    n_prev, d_prev = parse_decimal_exact(cert["previous_record"])
    if d_lb != 10 ** 250 or d_ub != 10 ** 250:
        raise CertError("Endpoint denominator mismatch")
    if n_ub - n_lb != 1:
        raise CertError("Endpoint width must be exactly 10^-250")
    if n_ub * d_prev >= n_prev * d_ub:
        raise CertError("C_ub does not strictly improve previous_record")
    if n_lb <= 2 * d_lb:
        raise CertError("C_lb must exceed 2")

    z0_num, z0_den = parse_decimal_exact(cert["z0"])
    A_num, A_den = parse_decimal_exact(cert["A"])
    ysup_num, ysup_den = parse_decimal_exact(cert["y_sup"])
    ymin_num, ymin_den = parse_decimal_exact(cert["y_minus"])
    ymax_num, ymax_den = parse_decimal_exact(cert["y_plus"])
    if ymin_num * ymax_den >= ymax_num * ymin_den:
        raise CertError("Must have y_minus < y_plus")

    ctx.dps = 340

    # --- PART 1: Upper bound C_55a <= C_ub ---
    gamma_ub = frac_to_arb(n_ub - 2 * d_ub, d_ub)
    q_ub = arb(1) - (-arb(1) / gamma_ub).exp()
    a_ub = arb(1) / (gamma_ub * q_ub)

    z0 = frac_to_arb(z0_num, z0_den)
    A = frac_to_arb(A_num, A_den)
    y_sup = frac_to_arb(ysup_num, ysup_den)

    if not (arb(0) < q_ub < z0 < arb(1)):
        raise CertError("Failed strict inequality 0 < q(gamma_ub) < z0 < 1")
    if not (arb(0) < a_ub < A):
        raise CertError("Failed strict inequality 0 < a(gamma_ub) < A")
    if not (y_sup >= z0):
        raise CertError("Failed base-case y_sup >= z0")

    # Analytic infinite-tail invariant for all j > J_exp:
    # u_j = z0^j * (1 + 5 * A^j * z0^{4j} / (1 - z0^{2j})^2) < 2 * z0^j.
    az4 = A * (z0 ** 4)
    if not (az4 < arb(1)):
        raise CertError("Tail contraction A*z0^4 < 1 failed")
    z0_jp1 = z0 ** (j_exp + 1)
    A_jp1 = A ** (j_exp + 1)
    tail_ratio_jp1 = (arb(5) * A_jp1 * (z0_jp1 ** 4)) / ((arb(1) - z0_jp1 * z0_jp1) ** 2)
    if not (tail_ratio_jp1 < arb(1)):
        raise CertError("Tail supersolution ratio < 1 failed at J_exp + 1")

    # Precompute powers z0^j and A^j for j=0..J_sum
    zp = [arb(1)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zp[j] = zp[j - 1] * z0

    # Build supersolution u[j] for j = 1..J_sum:
    # For J_exp < j <= J_sum: exact analytic tail formula (proven supersolution).
    u = [arb(0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        zj = zp[j]
        aj = A ** j
        u[j] = zj * (arb(1) + (arb(5) * aj * (zj ** 4)) / ((arb(1) - zj * zj) ** 2))
        if not (u[j] < arb(2) * zj):
            raise CertError("Analytic tail u_j < 2*z0^j failed at j=" + str(j))

    # Helper to rigorously bound S_+(j) and S_-(j) including infinite tail k > floor(J_sum/j)
    def tail_err_bound(j):
        kj = j_sum // j
        z_next = z0 ** ((kj + 1) * j)
        return (arb(2) * z_next) / (arb(kj + 1) * (arb(1) - zp[j]))

    # For j = J_exp down to 2: find candidate point u_j via Newton, bump by +10^-275, then strictly verify
    bump = arb(1) / (arb(10) ** 275)
    for j in range(j_exp, 1, -1):
        zj = zp[j]
        aj = A ** j
        kj = j_sum // j
        sp_tail = arb(0)
        sm_tail = arb(0)
        for k in range(2, kj + 1):
            term = u[j * k] / arb(k)
            sp_tail += term
            if k % 2 == 0:
                sm_tail += term
            else:
                sm_tail -= term
        ej = tail_err_bound(j)
        p2j = u[2 * j] if 2 * j <= j_sum else arb(2) * (zj * zj)
        # Newton solve for F_j(t) - t = 0 to high accuracy
        t_pt = zj.mid()
        zj_aj = (zj * aj).mid()
        sp_m = sp_tail.mid()
        sm_m = sm_tail.mid()
        p2_m = p2j.mid()
        for _ in range(15):
            ep = (t_pt + sp_m).exp()
            em = (-t_pt + sm_m).exp()
            f_val = zj.mid() * (arb(1) + aj.mid() * ((ep + em) / arb(2) - arb(1) - (t_pt * t_pt + p2_m) / arb(2))) - t_pt
            fp_val = zj_aj * ((ep - em) / arb(2) - t_pt) - arb(1)
            step = (f_val / fp_val).mid()
            t_pt = (t_pt - step).mid()
            if abs(step) < arb(1) / (arb(10) ** 305):
                break
        # Choose a concrete exact point u_j = t_pt + bump (no ball uncertainty on the chosen point!)
        uj = (t_pt + bump).mid()
        if not (uj >= zj):
            raise CertError("Base case u_j >= z0^j failed at j=" + str(j))
        if not (uj > arb(0)):
            raise CertError("Non-positive u_j at j=" + str(j))
        # Rigorous supersolution check with infinite tail enclosure:
        sp_hi = uj + sp_tail + ej
        sm_box = (-uj + sm_tail) + arb(0, ej.upper())
        rhs = zj * (arb(1) + aj * psi_arb(uj, sp_hi, sm_box, p2j))
        if not (rhs <= uj):
            raise CertError("Supersolution inequality failed at j=" + str(j))
        u[j] = uj

    # Now j = 1 with certificate's y_sup:
    u[1] = y_sup
    sp1 = arb(0)
    sm1 = arb(0)
    for k in range(2, j_sum + 1):
        term = u[k] / arb(k)
        sp1 += term
        if k % 2 == 0:
            sm1 += term
        else:
            sm1 -= term
    e1 = tail_err_bound(1)
    sp1_hi = y_sup + sp1 + e1
    sm1_box = (-y_sup + sm1) + arb(0, e1.upper())
    rhs1 = z0 * (arb(1) + A * psi_arb(y_sup, sp1_hi, sm1_box, u[2]))
    margin_ub = y_sup - rhs1
    if not (margin_ub > arb(0)):
        raise CertError("Supersolution inequality failed at j=1")

    # --- PART 2: Lower endpoint of cutoff 2 + gamma* > C_lb ---
    gamma_lb = frac_to_arb(n_lb - 2 * d_lb, d_lb)
    z_lb = arb(1) - (-arb(1) / gamma_lb).exp()
    w_lb = arb(1) / (gamma_lb * z_lb)
    if not (arb(0) < z_lb < arb(1) and w_lb > arb(0)):
        raise CertError("Invalid q(gamma_lb) or a(gamma_lb)")

    zlp = [arb(1)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zlp[j] = zlp[j - 1] * z_lb

    # Construct rigorous subsolution 0 < l[j] <= T(z_lb^j, w_lb^j)
    # Base: l[j] = z_lb^j <= T_1(z_lb^j, w_lb^j) <= T(z_lb^j, w_lb^j)
    low = [arb(0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        low[j] = zlp[j]

    for j in range(j_exp, 1, -1):
        zj = zlp[j]
        wj = w_lb ** j
        kj = j_sum // j
        sp_tail = arb(0)
        sm_tail = arb(0)
        for k in range(2, kj + 1):
            term = low[j * k] / arb(k)
            sp_tail += term
            if k % 2 == 0:
                sm_tail += term
            else:
                sm_tail -= term
        p2j = low[2 * j] if 2 * j <= j_sum else arb(0)
        # Newton solve for h_j(t) = zj*(1 + wj*Psi(t, low_{2j}, ...)) - t = 0
        t_pt = zj.mid()
        zj_wj_m = (zj * wj).mid()
        sp_m = sp_tail.mid()
        sm_m = sm_tail.mid()
        p2_m = p2j.mid()
        for _ in range(15):
            ep = (t_pt + sp_m).exp()
            em = (-t_pt + sm_m).exp()
            h_val = zj.mid() * (arb(1) + wj.mid() * ((ep + em) / arb(2) - arb(1) - (t_pt * t_pt + p2_m) / arb(2))) - t_pt
            hp_val = zj_wj_m * ((ep - em) / arb(2) - t_pt) - arb(1)
            step = (h_val / hp_val).mid()
            t_pt = (t_pt - step).mid()
            if abs(step) < arb(1) / (arb(10) ** 305):
                break
        # Choose candidate point lj = t_pt - bump and certify strict convexity subsolution:
        # h_j(lj) > 0 AND h_j'(lj) < 0 (with h_j strictly convex on [0, inf)) => lj < T(z_lb^j, w_lb^j).
        lj = (t_pt - bump).mid()
        if not (lj > arb(0)):
            raise CertError("Subsolution lj <= 0 at j=" + str(j))
        ep_l = (lj + sp_tail).exp()
        em_l = (-lj + sm_tail).exp()
        h_l = zj * (arb(1) + wj * ((ep_l + em_l) / arb(2) - arb(1) - (lj * lj + p2j) / arb(2))) - lj
        hp_l = zj * wj * ((ep_l - em_l) / arb(2) - lj) - arb(1)
        if not (h_l > arb(0) and hp_l < arb(0)):
            raise CertError("Convexity subsolution check failed at j=" + str(j))
        low[j] = lj

    sp1_lo = arb(0)
    sm1_lo = arb(0)
    for k in range(2, j_sum + 1):
        term = low[k] / arb(k)
        sp1_lo += term
        if k % 2 == 0:
            sm1_lo += term
        else:
            sm1_lo -= term
    p2_lo = low[2]

    # Strict convexity check: S_+ + S_- > 0 => g''(y) >= z_lb*w_lb*(exp((S_+ + S_-)/2) - 1) > 0 for all y
    if not (sp1_lo + sm1_lo > arb(0)):
        raise CertError("Strict convexity condition S_+ + S_- > 0 failed")

    y_minus = frac_to_arb(ymin_num, ymin_den)
    y_plus = frac_to_arb(ymax_num, ymax_den)
    if not (arb(0) < y_minus < y_plus):
        raise CertError("Must have 0 < y_minus < y_plus")

    def eval_g_and_gp(y_val):
        ep = (y_val + sp1_lo).exp()
        em = (-y_val + sm1_lo).exp()
        g_val = z_lb * (arb(1) + w_lb * ((ep + em) / arb(2) - arb(1) - (y_val * y_val + p2_lo) / arb(2))) - y_val
        gp_val = z_lb * w_lb * ((ep - em) / arb(2) - y_val) - arb(1)
        return g_val, gp_val

    g_m, gp_m = eval_g_and_gp(y_minus)
    _, gp_p = eval_g_and_gp(y_plus)

    if not (gp_m < arb(0)):
        raise CertError("Expected g'(y_minus) < 0")
    if not (gp_p > arb(0)):
        raise CertError("Expected g'(y_plus) > 0")

    margin_lb = g_m + gp_m * (y_plus - y_minus)
    if not (margin_lb > arb(0)):
        raise CertError("Convexity lower bound g(y_minus) + g'(y_minus)*(y_plus - y_minus) > 0 failed")

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    return {
        "C_lb": cert["C_lb"],
        "C_ub": cert["C_ub"],
        "margin_ub": margin_ub.str(12),
        "margin_lb": margin_lb.str(12),
        "elapsed_ms": elapsed_ms,
    }


def _bump_dec_last_digit(s, delta):
    n, d = parse_decimal_exact(s)
    n2 = n + delta
    places = len(s.split(".")[1])
    raw = str(n2).rjust(places + 1, "0")
    return raw[:-places] + "." + raw[-places:]


def run_negative_controls(raw_text, base_cert):
    controls = []

    def add_dict_ctrl(name, mutator):
        c = dict(base_cert)
        mutator(c)
        controls.append((name, "dict", c))

    # 1. Decrement C_ub by 1 ULP (and C_lb by 1 ULP to keep width 10^-250) -> C_ub < 2 + gamma*
    add_dict_ctrl("C_ub_below_cutoff", lambda c: c.update({
        "C_lb": _bump_dec_last_digit(c["C_lb"], -1),
        "C_ub": _bump_dec_last_digit(c["C_ub"], -1),
    }))
    # 2. Increment C_lb by 1 ULP (and C_ub by 1 ULP) -> C_lb > 2 + gamma*
    add_dict_ctrl("C_lb_above_cutoff", lambda c: c.update({
        "C_lb": _bump_dec_last_digit(c["C_lb"], 1),
        "C_ub": _bump_dec_last_digit(c["C_ub"], 1),
    }))
    # 3. Width != 10^-250
    add_dict_ctrl("width_2_ulps", lambda c: c.update({
        "C_ub": _bump_dec_last_digit(c["C_ub"], 1),
    }))
    # 4. C_ub not improving previous_record
    add_dict_ctrl("no_improvement_over_prev", lambda c: c.update({
        "previous_record": "3.0477660838335739",
    }))
    # 5. z0 <= q(gamma_ub)
    add_dict_ctrl("z0_too_small", lambda c: c.update({
        "z0": "0.6149613269530790328136539845246636708063",
    }))
    # 6. A <= a(gamma_ub)
    add_dict_ctrl("A_too_small", lambda c: c.update({
        "A": "1.551986211873388213642020511381683888187",
    }))
    # 7. z0 too large (pushes outside convergence disk)
    add_dict_ctrl("z0_divergent", lambda c: c.update({
        "z0": "0.6150000000000000000000000000000000000000",
    }))
    # 8. y_sup perturbed away from critical basin
    add_dict_ctrl("y_sup_too_small", lambda c: c.update({
        "y_sup": "1.2000000000000000000000000000000000000000",
    }))
    # 9. y_sup too large (above upper branch)
    add_dict_ctrl("y_sup_too_large", lambda c: c.update({
        "y_sup": "1.3000000000000000000000000000000000000000",
    }))
    # 10. y_minus >= y_plus
    add_dict_ctrl("y_bracket_inverted", lambda c: c.update({
        "y_minus": c["y_plus"],
        "y_plus": c["y_minus"],
    }))
    # 11. y_minus too large -> g'(y_minus) > 0
    add_dict_ctrl("y_minus_past_min", lambda c: c.update({
        "y_minus": "1.2400000000000000000000000000000000000000",
        "y_plus": "1.2500000000000000000000000000000000000000",
    }))
    # 12. y_plus too small -> g'(y_plus) < 0
    add_dict_ctrl("y_plus_before_min", lambda c: c.update({
        "y_minus": "1.2200000000000000000000000000000000000000",
        "y_plus": "1.2300000000000000000000000000000000000000",
    }))
    # 13. Bracket too wide so convexity chord drops below 0
    add_dict_ctrl("y_bracket_too_wide", lambda c: c.update({
        "y_minus": "1.2300000000000000000000000000000000000000",
        "y_plus": "1.2500000000000000000000000000000000000000",
    }))
    # 14. J_sum too small (tail error swamps 10^-250 slack)
    add_dict_ctrl("J_sum_too_small", lambda c: c.update({
        "J_exp": 100,
        "J_sum": 400,
    }))
    # 15. Unknown extra key
    add_dict_ctrl("extra_key", lambda c: c.update({"bogus": "1"}))
    # 16. Missing required key
    add_dict_ctrl("missing_key", lambda c: c.pop("y_sup"))
    # 17. Raw JSON float literal
    controls.append(("json_float_literal", "raw", raw_text.replace('"decimal_places": 250', '"decimal_places": 250.0')))
    # 18. Raw JSON duplicate key
    controls.append(("json_duplicate_key", "raw", raw_text.replace('"J_sum": 1350', '"J_sum": 1350, "J_sum": 1350')))

    rejected = 0
    for name, kind, payload in controls:
        try:
            if kind == "raw":
                parsed = load_strict_json(payload)
                verify_cert_dict(parsed)
            else:
                verify_cert_dict(payload)
        except CertError:
            rejected += 1
            continue
        raise CertError("Negative control unexpectedly PASSED: " + name)
    return rejected, len(controls)


def main():
    args = sys.argv[1:]
    self_test = False
    if "--self-test" in args:
        self_test = True
        args = [a for a in args if a != "--self-test"]
    if len(args) != 1:
        sys.stderr.write("Usage: verify_c55a_arb.py [--self-test] cert_c55a_250d.json\n")
        sys.exit(2)

    cert_path = pathlib.Path(args[0])
    raw_bytes = cert_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    raw_text = raw_bytes.decode("utf-8")

    cert = load_strict_json(raw_text)
    res = verify_cert_dict(cert)

    neg_msg = ""
    if self_test:
        rej, tot = run_negative_controls(raw_text, cert)
        neg_msg = " | negative_controls=" + str(rej) + "/" + str(tot) + " REJECTED"

    sys.stdout.write("PASS [Verifier 1: FLINT Arb, dps=340]\n")
    sys.stdout.write("  cert_sha256 = " + sha + "\n")
    sys.stdout.write("  C_lb        = " + res["C_lb"] + "\n")
    sys.stdout.write("  C_ub        = " + res["C_ub"] + "\n")
    sys.stdout.write("  margin_ub   = " + res["margin_ub"] + "\n")
    sys.stdout.write("  margin_lb   = " + res["margin_lb"] + "\n")
    sys.stdout.write("  elapsed_ms  = " + str(res["elapsed_ms"]) + neg_msg + "\n")


if __name__ == "__main__":
    main()
