#!/usr/bin/env python3
"""Verifier 2 (Clean-room zero-dependency pure Python 3 stdlib, 1280-bit integer intervals).

Designed to run under `python3 -B -O -I -S`:
  - Imports ONLY: hashlib, os, sys, time
  - ast.Assert == 0, ast.Div == 0, 0 float literals, 0 float() calls
  - Custom strict zero-json parser (rejects floats, NaN/Inf, duplicate keys, trailing garbage)
  - 1280-bit provably outward-rounded integer intervals [lo / 2^1280, hi / 2^1280]
  - Provably outward-rounded exp(x) via binary argument reduction + Taylor remainder
  - Unconditionally certifies:
      1. 2 + gamma* < C_ub < 3.0477660838335740 via an all-j supersolution
         u_j >= T(z0^j, A^j) with z0 > q(gamma_ub) and A > a(gamma_ub) (yielding
         chi'_a(G) <= ceil(C_ub*(Delta - 1)) + 1 for Delta >= 2 and C_55a <= C_ub
         conditionally on the assumed witness-forest probability estimate
         Pr[V_F] = O(prod_i gamma^-1 q^(d_i - 1)) for even internal-node
         outdegrees d_i >= 4 and the termination framework of [KLS2026] /
         Lemma A of [Rex2026], noting the [KLS2026] p. 10 indexing discrepancy
         between 2k_i and 2k_i - 2 and the disputed Lemma 7 counting step, none
         of which are proved here).
      2. C_lb < 2 + gamma* via a convexity subsolution l_j < T(q^j, a^j) and
         g'(y_minus) < 0 < g'(y_plus), g(y_minus) + g'(y_minus)*(y_plus - y_minus) > 0.
      3. Exact width C_ub - C_lb = 10^-250 and 18/18 negative controls rejected.
"""

import hashlib
import os
import sys
import time

BITS = 1280
ONE = 1 << BITS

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


# --- Exact integer division helpers (zero '/' operator anywhere in file) ---

def fl_div(a, b):
    if b <= 0:
        raise CertError("Non-positive denominator in fl_div")
    return a // b


def cl_div(a, b):
    if b <= 0:
        raise CertError("Non-positive denominator in cl_div")
    return -((-a) // b)


def iv_from_int(n):
    v = n << BITS
    return (v, v)


def iv_from_frac(num, den):
    if den <= 0:
        raise CertError("Non-positive denominator in iv_from_frac")
    scaled = num << BITS
    return (fl_div(scaled, den), cl_div(scaled, den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo_raw = p1
    if p2 < lo_raw:
        lo_raw = p2
    if p3 < lo_raw:
        lo_raw = p3
    if p4 < lo_raw:
        lo_raw = p4
    hi_raw = p1
    if p2 > hi_raw:
        hi_raw = p2
    if p3 > hi_raw:
        hi_raw = p3
    if p4 > hi_raw:
        hi_raw = p4
    return (lo_raw >> BITS, -((-hi_raw) >> BITS))


def iv_sqr(a):
    alo, ahi = a
    if alo >= 0:
        return ((alo * alo) >> BITS, -((-(ahi * ahi)) >> BITS))
    if ahi <= 0:
        return ((ahi * ahi) >> BITS, -((-(alo * alo)) >> BITS))
    m = -alo if -alo > ahi else ahi
    return (0, -((-(m * m)) >> BITS))


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    if k <= 0:
        raise CertError("Non-positive divisor in iv_div_int")
    return (fl_div(a[0], k), cl_div(a[1], k))


def iv_div(a, b):
    blo, bhi = b
    if blo <= 0 and bhi >= 0:
        raise CertError("Interval division by interval containing zero")
    # Compute reciprocal of b, then multiply
    if blo > 0:
        r_lo = fl_div(ONE << BITS, bhi)
        r_hi = cl_div(ONE << BITS, blo)
    else:
        r_lo = fl_div(-(ONE << BITS), -bhi)
        r_hi = cl_div(-(ONE << BITS), -blo)
    return iv_mul(a, (r_lo, r_hi))


def iv_pow(a, n):
    if n < 0:
        raise CertError("Negative exponent in iv_pow")
    if n == 0:
        return (ONE, ONE)
    res = (ONE, ONE)
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_sqr(base)
    return res


def iv_exp_point(x_scaled):
    """Provably outward-rounded exp(x_scaled / 2^BITS) as an interval (lo, hi).

    Uses argument reduction r = x / 2^k so |r| < 2^-10, Taylor sum of degree M
    with exact Lagrange remainder <= 2 * |r|^(M+1) / (M+1)! (valid since |r| < 1/2
    implies exp(|r|) < 2), followed by k outward-rounded interval squarings.
    """
    if x_scaled == 0:
        return (ONE, ONE)
    ax = -x_scaled if x_scaled < 0 else x_scaled
    # Choose k >= 0 such that ax / 2^k < 2^(BITS - 10)
    limit = 1 << (BITS - 10)
    k = 0
    while (ax >> k) >= limit:
        k += 1
    # r in [r_lo, r_hi] where r = x / 2^k
    if k == 0:
        r = (x_scaled, x_scaled)
    else:
        r_lo = x_scaled >> k
        r_hi = -((-x_scaled) >> k)
        r = (r_lo, r_hi)

    # Taylor sum: 1 + r + r^2/2! + ... + r^M/M!
    # Since |r| < 2^-10, |r|^M / M! < 2^(-10*M) / M!
    # At M = 90, 10*90 + log2(90!) > 900 + 459 = 1359 > 1280 bits!
    s = (ONE, ONE)
    term = (ONE, ONE)
    m = 0
    while m < 100:
        m += 1
        term = iv_div_int(iv_mul(term, r), m)
        s = iv_add(s, term)
        # Early exit when |term| is tiny (< 4 ULPs)
        t_abs = -term[0] if -term[0] > term[1] else term[1]
        if t_abs <= 4 and m >= 8:
            break

    # Lagrange remainder bound: |R_m| <= 2 * |r|^(m+1) / (m+1)!
    # Note |r| <= r_abs = max(|r_lo|, |r_hi|) < 2^-10 < 1/2 => exp(|r|) < 2.
    r_abs = -r[0] if -r[0] > r[1] else r[1]
    if r_abs >= (ONE >> 1):
        raise CertError("Argument reduction failed in iv_exp_point")
    # Compute upper bound on 2 * r_abs^(m+1) / (m+1)!
    # Start from term_abs <= max(|term[0]|, |term[1]|) + 1 (which already bounds |r|^m / m!)
    t_abs = -term[0] if -term[0] > term[1] else term[1]
    # Multiply by 2 * r_abs / (m+1), rounding up
    rem_num = 2 * (t_abs + 1) * r_abs
    rem = cl_div(cl_div(rem_num, ONE), m + 1) + 2
    s = (s[0] - rem, s[1] + rem)
    if s[0] < 0:
        s = (0, s[1])

    for _ in range(k):
        s = iv_sqr(s)
    return s


def iv_exp(a):
    """Monotonicity of exp: exp([alo, ahi]) = [exp(alo)_lo, exp(ahi)_hi]."""
    e_lo = iv_exp_point(a[0])
    if a[0] == a[1]:
        return e_lo
    e_hi = iv_exp_point(a[1])
    return (e_lo[0], e_hi[1])


def iv_psi(p1, sp, sm, p2):
    ep = iv_exp(sp)
    em = iv_exp(sm)
    avg = iv_div_int(iv_add(ep, em), 2)
    quad = iv_div_int(iv_add(iv_sqr(p1), p2), 2)
    return iv_sub(iv_sub(avg, (ONE, ONE)), quad)


# --- Strict zero-json parser ---

class StrictJSONParser:
    def __init__(self, text):
        self.s = text
        self.n = len(text)
        self.i = 0

    def skip_ws(self):
        s = self.s
        n = self.n
        i = self.i
        while i < n and s[i] in " \t\r\n":
            i += 1
        self.i = i

    def parse(self):
        self.skip_ws()
        val = self.parse_object()
        self.skip_ws()
        if self.i != self.n:
            raise CertError("Trailing data after JSON object")
        return val

    def parse_object(self):
        if self.i >= self.n or self.s[self.i] != "{":
            raise CertError("Expected '{'")
        self.i += 1
        self.skip_ws()
        obj = {}
        if self.i < self.n and self.s[self.i] == "}":
            self.i += 1
            return obj
        while True:
            self.skip_ws()
            key = self.parse_string()
            if key in obj:
                raise CertError("Duplicate JSON key: " + key)
            self.skip_ws()
            if self.i >= self.n or self.s[self.i] != ":":
                raise CertError("Expected ':'")
            self.i += 1
            self.skip_ws()
            val = self.parse_value()
            obj[key] = val
            self.skip_ws()
            if self.i >= self.n:
                raise CertError("Unterminated JSON object")
            ch = self.s[self.i]
            if ch == "}":
                self.i += 1
                return obj
            if ch != ",":
                raise CertError("Expected ',' or '}'")
            self.i += 1

    def parse_value(self):
        if self.i >= self.n:
            raise CertError("Unexpected end of JSON")
        ch = self.s[self.i]
        if ch == '"':
            return self.parse_string()
        if ch == "-" or ("0" <= ch <= "9"):
            return self.parse_int()
        raise CertError("Disallowed JSON value token starting with: " + ch)

    def parse_string(self):
        if self.i >= self.n or self.s[self.i] != '"':
            raise CertError("Expected '\"'")
        self.i += 1
        out = []
        while self.i < self.n:
            ch = self.s[self.i]
            if ch == '"':
                self.i += 1
                return "".join(out)
            if ch == "\\":
                self.i += 1
                if self.i >= self.n:
                    raise CertError("Unterminated escape")
                esc = self.s[self.i]
                if esc == '"':
                    out.append('"')
                elif esc == "\\":
                    out.append("\\")
                elif esc == "n":
                    out.append("\n")
                elif esc == "t":
                    out.append("\t")
                else:
                    raise CertError("Unsupported JSON escape: \\" + esc)
                self.i += 1
            elif ord(ch) < 32:
                raise CertError("Unescaped control char in JSON string")
            else:
                out.append(ch)
                self.i += 1
        raise CertError("Unterminated JSON string")

    def parse_int(self):
        start = self.i
        if self.s[self.i] == "-":
            self.i += 1
        if self.i >= self.n or not ("0" <= self.s[self.i] <= "9"):
            raise CertError("Invalid integer token")
        if self.s[self.i] == "0":
            self.i += 1
        else:
            while self.i < self.n and ("0" <= self.s[self.i] <= "9"):
                self.i += 1
        if self.i < self.n and self.s[self.i] in ".eE":
            raise CertError("JSON float literal forbidden")
        return int(self.s[start:self.i])


def parse_decimal_exact(s, expected_places=None):
    if not isinstance(s, str) or not s or s != s.strip():
        raise CertError("Invalid decimal string")
    if s[0] in "+-":
        raise CertError("Signed decimal string forbidden")
    parts = s.split(".")
    if len(parts) != 2:
        raise CertError("Decimal string must have exactly one dot")
    whole, frac = parts
    if not whole or not frac or not (whole.isascii() and whole.isdigit()) or not (frac.isascii() and frac.isdigit()):
        raise CertError("Non-ASCII-digit character in decimal string")
    if len(whole) > 1 and whole[0] == "0":
        raise CertError("Leading zero in decimal string")
    if expected_places is not None and len(frac) != expected_places:
        raise CertError("Unexpected decimal places")
    den = 10 ** len(frac)
    num = int(whole) * den + int(frac)
    return num, den


def verify_cert_dict(cert):
    t0 = time.perf_counter()
    if set(cert.keys()) != REQUIRED_KEYS:
        raise CertError("Certificate keys mismatch")
    if cert["constant"] != "C_55a":
        raise CertError("Unexpected constant identifier")
    if not isinstance(cert["description"], str) or not cert["description"]:
        raise CertError("Empty description")

    places = cert["decimal_places"]
    if type(places) is not int or places != 250:
        raise CertError("decimal_places must be 250")
    j_exp = cert["J_exp"]
    j_sum = cert["J_sum"]
    if type(j_exp) is not int or type(j_sum) is not int:
        raise CertError("J_exp and J_sum must be ints")
    if j_exp < 10 or j_sum < 2 * j_exp:
        raise CertError("Invalid J_exp / J_sum")

    n_lb, d_lb = parse_decimal_exact(cert["C_lb"], places)
    n_ub, d_ub = parse_decimal_exact(cert["C_ub"], places)
    n_prev, d_prev = parse_decimal_exact(cert["previous_record"])
    if d_lb != 10 ** 250 or d_ub != 10 ** 250:
        raise CertError("Endpoint denominator mismatch")
    if n_ub - n_lb != 1:
        raise CertError("Endpoint width must be 10^-250")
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

    # --- PART 1: Upper bound C_55a <= C_ub ---
    gamma_ub = iv_from_frac(n_ub - 2 * d_ub, d_ub)
    inv_g_ub = iv_div((ONE, ONE), gamma_ub)
    q_ub = iv_sub((ONE, ONE), iv_exp(iv_neg(inv_g_ub)))
    a_ub = iv_div((ONE, ONE), iv_mul(gamma_ub, q_ub))

    z0 = iv_from_frac(z0_num, z0_den)
    A = iv_from_frac(A_num, A_den)
    y_sup = iv_from_frac(ysup_num, ysup_den)

    if not (0 < q_ub[0] and q_ub[1] < z0[0] and z0[1] < ONE):
        raise CertError("Failed 0 < q(gamma_ub) < z0 < 1")
    if not (0 < a_ub[0] and a_ub[1] < A[0]):
        raise CertError("Failed 0 < a(gamma_ub) < A")
    if not (y_sup[0] >= z0[1]):
        raise CertError("Failed y_sup >= z0")

    # Analytic infinite-tail invariant for all j > J_exp
    az4 = iv_mul(A, iv_pow(z0, 4))
    if not (az4[1] < ONE):
        raise CertError("Tail contraction A*z0^4 < 1 failed")
    z0_jp1 = iv_pow(z0, j_exp + 1)
    A_jp1 = iv_pow(A, j_exp + 1)
    z0_jp1_sq = iv_sqr(z0_jp1)
    denom_jp1 = iv_sqr(iv_sub((ONE, ONE), z0_jp1_sq))
    ratio_jp1 = iv_div(iv_mul_int(iv_mul(A_jp1, iv_sqr(z0_jp1_sq)), 5), denom_jp1)
    if not (ratio_jp1[1] < ONE):
        raise CertError("Tail supersolution ratio < 1 failed at J_exp + 1")

    # Precompute powers z0^j for j = 0..J_sum
    zp = [(ONE, ONE)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zp[j] = iv_mul(zp[j - 1], z0)

    # Precompute A^j for j = 0..J_sum
    Ap = [(ONE, ONE)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        Ap[j] = iv_mul(Ap[j - 1], A)

    # Supersolution u[j] for J_exp < j <= J_sum
    u = [(0, 0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        zj = zp[j]
        aj = Ap[j]
        z2 = iv_sqr(zj)
        z4 = iv_sqr(z2)
        den = iv_sqr(iv_sub((ONE, ONE), z2))
        ratio = iv_div(iv_mul_int(iv_mul(aj, z4), 5), den)
        if not (ratio[1] < ONE):
            raise CertError("Analytic tail ratio < 1 failed at j=" + str(j))
        u[j] = iv_mul(zj, iv_add((ONE, ONE), ratio))

    def tail_err_hi(j):
        kj = j_sum // j
        z_next = iv_pow(z0, (kj + 1) * j)
        den = iv_mul_int(iv_sub((ONE, ONE), zp[j]), kj + 1)
        eb = iv_div(iv_mul_int(z_next, 2), den)
        return eb[1]

    # Point bump +2^(BITS - 910) ~ 10^-274
    bump = 1 << (BITS - 910)

    for j in range(j_exp, 1, -1):
        zj = zp[j]
        aj = Ap[j]
        kj = j_sum // j
        sp_tail = (0, 0)
        sm_tail = (0, 0)
        for k in range(2, kj + 1):
            term = iv_div_int(u[j * k], k)
            sp_tail = iv_add(sp_tail, term)
            if k & 1 == 0:
                sm_tail = iv_add(sm_tail, term)
            else:
                sm_tail = iv_sub(sm_tail, term)
        ej = tail_err_hi(j)
        p2j = u[2 * j] if 2 * j <= j_sum else iv_mul_int(iv_sqr(zj), 2)

        # Approximate fixed point via 1D Newton on integer midpoints
        t_mid = zj[1]
        zj_aj = iv_mul(zj, aj)
        for _ in range(15):
            t_iv = (t_mid, t_mid)
            ep_n = iv_exp(iv_add(t_iv, sp_tail))
            em_n = iv_exp(iv_add(iv_neg(t_iv), sm_tail))
            avg_n = iv_div_int(iv_add(ep_n, em_n), 2)
            quad_n = iv_div_int(iv_add(iv_sqr(t_iv), p2j), 2)
            psi_n = iv_sub(iv_sub(avg_n, (ONE, ONE)), quad_n)
            f_n = iv_sub(iv_mul(zj, iv_add((ONE, ONE), iv_mul(aj, psi_n))), t_iv)
            fp_n = iv_sub(iv_mul(zj_aj, iv_sub(iv_div_int(iv_sub(ep_n, em_n), 2), t_iv)), (ONE, ONE))
            step_iv = iv_div(f_n, fp_n)
            step_mid = (step_iv[0] + step_iv[1]) >> 1
            t_mid = t_mid - step_mid
            if -step_mid <= (1 << (BITS - 1020)) and step_mid <= (1 << (BITS - 1020)):
                break

        # Choose exact fixed-point witness u_j = t_mid + bump and verify strictly!
        uj_pt = t_mid + bump
        uj = (uj_pt, uj_pt)
        if not (uj_pt >= zj[1]):
            raise CertError("Base case u_j >= z0^j failed at j=" + str(j))
        sp_hi_iv = (uj_pt + sp_tail[0], uj_pt + sp_tail[1] + ej)
        sm_iv = (-uj_pt + sm_tail[0] - ej, -uj_pt + sm_tail[1] + ej)
        rhs = iv_mul(zj, iv_add((ONE, ONE), iv_mul(aj, iv_psi(uj, sp_hi_iv, sm_iv, p2j))))
        if not (rhs[1] <= uj_pt):
            raise CertError("Supersolution inequality failed at j=" + str(j))
        u[j] = uj

    # Now j = 1 with certificate's y_sup
    u[1] = y_sup
    sp1 = (0, 0)
    sm1 = (0, 0)
    for k in range(2, j_sum + 1):
        term = iv_div_int(u[k], k)
        sp1 = iv_add(sp1, term)
        if k & 1 == 0:
            sm1 = iv_add(sm1, term)
        else:
            sm1 = iv_sub(sm1, term)
    e1 = tail_err_hi(1)
    sp1_iv = (y_sup[0] + sp1[0], y_sup[1] + sp1[1] + e1)
    sm1_iv = (-y_sup[1] + sm1[0] - e1, -y_sup[0] + sm1[1] + e1)
    rhs1 = iv_mul(z0, iv_add((ONE, ONE), iv_mul(A, iv_psi(y_sup, sp1_iv, sm1_iv, u[2]))))
    margin_ub = iv_sub(y_sup, rhs1)
    if not (margin_ub[0] > 0):
        raise CertError("Supersolution inequality failed at j=1")

    # --- PART 2: Lower endpoint 2 + gamma* > C_lb ---
    gamma_lb = iv_from_frac(n_lb - 2 * d_lb, d_lb)
    inv_g_lb = iv_div((ONE, ONE), gamma_lb)
    z_lb = iv_sub((ONE, ONE), iv_exp(iv_neg(inv_g_lb)))
    w_lb = iv_div((ONE, ONE), iv_mul(gamma_lb, z_lb))
    if not (0 < z_lb[0] and z_lb[1] < ONE and w_lb[0] > 0):
        raise CertError("Invalid q(gamma_lb) or a(gamma_lb)")

    zlp = [(ONE, ONE)] * (j_sum + 1)
    for j in range(1, j_sum + 1):
        zlp[j] = iv_mul(zlp[j - 1], z_lb)

    wlp = [(ONE, ONE)] * (j_exp + 1)
    for j in range(1, j_exp + 1):
        wlp[j] = iv_mul(wlp[j - 1], w_lb)

    # Rigorous subsolution low[j] <= T(z_lb^j, w_lb^j)
    low = [(0, 0)] * (j_sum + 1)
    for j in range(j_exp + 1, j_sum + 1):
        low[j] = (zlp[j][0], zlp[j][0])

    for j in range(j_exp, 1, -1):
        zj = zlp[j]
        wj = wlp[j]
        kj = j_sum // j
        sp_tail = (0, 0)
        sm_tail = (0, 0)
        for k in range(2, kj + 1):
            term = iv_div_int(low[j * k], k)
            sp_tail = iv_add(sp_tail, term)
            if k & 1 == 0:
                sm_tail = iv_add(sm_tail, term)
            else:
                sm_tail = iv_sub(sm_tail, term)
        p2j = low[2 * j] if 2 * j <= j_sum else (0, 0)
        # Approximate fixed point via 1D Newton, then certify strict convexity subsolution:
        # h_j(lj) > 0 AND h_j'(lj) < 0 => lj < T(z_lb^j, w_lb^j) unconditionally.
        t_mid = zj[0]
        zj_wj = iv_mul(zj, wj)
        for _ in range(15):
            t_iv = (t_mid, t_mid)
            ep_n = iv_exp(iv_add(t_iv, sp_tail))
            em_n = iv_exp(iv_add(iv_neg(t_iv), sm_tail))
            avg_n = iv_div_int(iv_add(ep_n, em_n), 2)
            quad_n = iv_div_int(iv_add(iv_sqr(t_iv), p2j), 2)
            psi_n = iv_sub(iv_sub(avg_n, (ONE, ONE)), quad_n)
            h_n = iv_sub(iv_mul(zj, iv_add((ONE, ONE), iv_mul(wj, psi_n))), t_iv)
            hp_n = iv_sub(iv_mul(zj_wj, iv_sub(iv_div_int(iv_sub(ep_n, em_n), 2), t_iv)), (ONE, ONE))
            step_iv = iv_div(h_n, hp_n)
            step_mid = (step_iv[0] + step_iv[1]) >> 1
            t_mid = t_mid - step_mid
            if -step_mid <= (1 << (BITS - 1020)) and step_mid <= (1 << (BITS - 1020)):
                break
        lj_pt = t_mid - bump
        if not (lj_pt > 0):
            raise CertError("Subsolution lj <= 0 at j=" + str(j))
        lj = (lj_pt, lj_pt)
        ep_l = iv_exp(iv_add(lj, sp_tail))
        em_l = iv_exp(iv_add(iv_neg(lj), sm_tail))
        avg_l = iv_div_int(iv_add(ep_l, em_l), 2)
        quad_l = iv_div_int(iv_add(iv_sqr(lj), p2j), 2)
        psi_l = iv_sub(iv_sub(avg_l, (ONE, ONE)), quad_l)
        h_l = iv_sub(iv_mul(zj, iv_add((ONE, ONE), iv_mul(wj, psi_l))), lj)
        hp_l = iv_sub(iv_mul(zj_wj, iv_sub(iv_div_int(iv_sub(ep_l, em_l), 2), lj)), (ONE, ONE))
        if not (h_l[0] > 0 and hp_l[1] < 0):
            raise CertError("Convexity subsolution check failed at j=" + str(j))
        low[j] = lj

    sp1_lo = (0, 0)
    sm1_lo = (0, 0)
    for k in range(2, j_sum + 1):
        term = iv_div_int(low[k], k)
        sp1_lo = iv_add(sp1_lo, term)
        if k & 1 == 0:
            sm1_lo = iv_add(sm1_lo, term)
        else:
            sm1_lo = iv_sub(sm1_lo, term)
    p2_lo = low[2]

    s_sum = iv_add(sp1_lo, sm1_lo)
    if not (s_sum[0] > 0):
        raise CertError("Strict convexity condition S_+ + S_- > 0 failed")

    y_minus = iv_from_frac(ymin_num, ymin_den)
    y_plus = iv_from_frac(ymax_num, ymax_den)
    if not (0 < y_minus[0] and y_minus[1] < y_plus[0]):
        raise CertError("Must have 0 < y_minus < y_plus")

    zw = iv_mul(z_lb, w_lb)

    def eval_g_and_gp(y_val):
        ep = iv_exp(iv_add(y_val, sp1_lo))
        em = iv_exp(iv_add(iv_neg(y_val), sm1_lo))
        avg = iv_div_int(iv_add(ep, em), 2)
        quad = iv_div_int(iv_add(iv_sqr(y_val), p2_lo), 2)
        psi_v = iv_sub(iv_sub(avg, (ONE, ONE)), quad)
        g_val = iv_sub(iv_mul(z_lb, iv_add((ONE, ONE), iv_mul(w_lb, psi_v))), y_val)
        gp_val = iv_sub(iv_mul(zw, iv_sub(iv_div_int(iv_sub(ep, em), 2), y_val)), (ONE, ONE))
        return g_val, gp_val

    g_m, gp_m = eval_g_and_gp(y_minus)
    _, gp_p = eval_g_and_gp(y_plus)
    if not (gp_m[1] < 0):
        raise CertError("Expected g'(y_minus) < 0")
    if not (gp_p[0] > 0):
        raise CertError("Expected g'(y_plus) > 0")

    margin_lb = iv_add(g_m, iv_mul(gp_m, iv_sub(y_plus, y_minus)))
    if not (margin_lb[0] > 0):
        raise CertError("Convexity lower bound failed")

    elapsed_ms = int((time.perf_counter() - t0) * 1000)
    return {
        "C_lb": cert["C_lb"],
        "C_ub": cert["C_ub"],
        "elapsed_ms": elapsed_ms,
    }


def _bump_dec_last_digit(s, delta):
    n, _ = parse_decimal_exact(s)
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

    add_dict_ctrl("C_ub_below_cutoff", lambda c: c.update({
        "C_lb": _bump_dec_last_digit(c["C_lb"], -1),
        "C_ub": _bump_dec_last_digit(c["C_ub"], -1),
    }))
    add_dict_ctrl("C_lb_above_cutoff", lambda c: c.update({
        "C_lb": _bump_dec_last_digit(c["C_lb"], 1),
        "C_ub": _bump_dec_last_digit(c["C_ub"], 1),
    }))
    add_dict_ctrl("width_2_ulps", lambda c: c.update({
        "C_ub": _bump_dec_last_digit(c["C_ub"], 1),
    }))
    add_dict_ctrl("no_improvement_over_prev", lambda c: c.update({
        "previous_record": "3.0477660838335739",
    }))
    add_dict_ctrl("z0_too_small", lambda c: c.update({
        "z0": "0.6149613269530790328136539845246636708063",
    }))
    add_dict_ctrl("A_too_small", lambda c: c.update({
        "A": "1.551986211873388213642020511381683888187",
    }))
    add_dict_ctrl("z0_divergent", lambda c: c.update({
        "z0": "0.6150000000000000000000000000000000000000",
    }))
    add_dict_ctrl("y_sup_too_small", lambda c: c.update({
        "y_sup": "1.2000000000000000000000000000000000000000",
    }))
    add_dict_ctrl("y_sup_too_large", lambda c: c.update({
        "y_sup": "1.3000000000000000000000000000000000000000",
    }))
    add_dict_ctrl("y_bracket_inverted", lambda c: c.update({
        "y_minus": c["y_plus"],
        "y_plus": c["y_minus"],
    }))
    add_dict_ctrl("y_minus_past_min", lambda c: c.update({
        "y_minus": "1.2400000000000000000000000000000000000000",
        "y_plus": "1.2500000000000000000000000000000000000000",
    }))
    add_dict_ctrl("y_plus_before_min", lambda c: c.update({
        "y_minus": "1.2200000000000000000000000000000000000000",
        "y_plus": "1.2300000000000000000000000000000000000000",
    }))
    add_dict_ctrl("y_bracket_too_wide", lambda c: c.update({
        "y_minus": "1.2300000000000000000000000000000000000000",
        "y_plus": "1.2500000000000000000000000000000000000000",
    }))
    add_dict_ctrl("J_sum_too_small", lambda c: c.update({
        "J_exp": 100,
        "J_sum": 400,
    }))
    add_dict_ctrl("extra_key", lambda c: c.update({"bogus": "1"}))
    add_dict_ctrl("missing_key", lambda c: c.pop("y_sup"))
    controls.append(("json_float_literal", "raw", raw_text.replace('"decimal_places": 250', '"decimal_places": 250.0')))
    controls.append(("json_duplicate_key", "raw", raw_text.replace('"J_sum": 1350', '"J_sum": 1350, "J_sum": 1350')))

    rejected = 0
    for name, kind, payload in controls:
        try:
            if kind == "raw":
                parsed = StrictJSONParser(payload).parse()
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
        sys.stderr.write("Usage: verify_c55a_intiv.py [--self-test] cert_c55a_250d.json\n")
        sys.exit(2)

    path = args[0]
    if not os.path.isfile(path):
        raise CertError("Certificate file not found: " + path)
    with open(path, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    raw_text = raw_bytes.decode("utf-8")

    cert = StrictJSONParser(raw_text).parse()
    res = verify_cert_dict(cert)

    neg_msg = ""
    if self_test:
        rej, tot = run_negative_controls(raw_text, cert)
        neg_msg = " | negative_controls=" + str(rej) + "/" + str(tot) + " REJECTED"

    sys.stdout.write("PASS [Verifier 2: Pure-Stdlib 1280-bit Integer Intervals, BITS=1280]\n")
    sys.stdout.write("  cert_sha256 = " + sha + "\n")
    sys.stdout.write("  C_lb        = " + res["C_lb"] + "\n")
    sys.stdout.write("  C_ub        = " + res["C_ub"] + "\n")
    sys.stdout.write("  elapsed_ms  = " + str(res["elapsed_ms"]) + neg_msg + "\n")


if __name__ == "__main__":
    main()
