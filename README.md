# 250-Decimal-Digit Certified Cutoff Enclosure and Supersolution Upper Bound for $C_{55a}$ (Acyclic Chromatic Index Coefficient)

This repository unconditionally certifies the exact convergence cutoff $2 + \gamma^*$ of the [Rex2026] weighted unordered witness-tree test to **250 decimal places** (`width = 10^-250`),
$$C_{\mathrm{lb}} < 2 + \gamma^* < C_{\mathrm{ub}} < 3.0477660838335740,$$
exhibiting explicit rational parameters $z_0 > q(\gamma_{\mathrm{ub}})$ and $A > a(\gamma_{\mathrm{ub}})$ with $T(z_0, A) \le y_{\mathrm{sup}} < \infty$, and proving $T(q(\gamma_{\mathrm{lb}}), a(\gamma_{\mathrm{lb}})) = +\infty$.

**Scope (conditional graph-theoretic corollary):** Conditional on the assumed witness-forest probability estimate $\Pr[V_F] = O(\prod_{i=1}^s \gamma^{-1} q(\gamma)^{d_i - 1})$ (where $d_i \ge 4$ even denotes internal-node outdegree, matching the $d_i = 2k_i - 2$ convention of [Rex2026], [Feng2026-55a], [NW2026-55a], and the proof of [KLS2026] Lemma 7, noting the printed p. 10 indexing discrepancy between $2k_i$ and $2k_i - 2$) and the termination framework (Lemma 3) of [KLS2026] (`arXiv:2602.14859`, unrefereed; not re-proved here, and its Lemma 7 counting step has been challenged in the literature), Lemma A of [Rex2026] yields, for every simple graph $G$ of maximum degree $\Delta \ge 2$, $\chi'_a(G) \le \lceil C_{\mathrm{ub}}(\Delta - 1)\rceil + 1$ and $C_{55a} \le C_{\mathrm{ub}}$, strictly improving the previously recorded upper bound `3.0477660838335740*` ([NW2026-55a]) in `teorth/optimizationproblems` by `-2.35165595547786...e-17` (`+234` certified decimal digits on the weighted unordered witness-tree cutoff).

## Certified Bounds

- Certified upper endpoint of $2 + \gamma^*$ (and conditional upper bound on $C_{55a}$):
  `C_ub = 3.0477660838335739764834404452213937220333574431100974501692551856766056653633722718076035866579179294304307490124565875487718276476208673347829818855581684952600625494280172899327036966436924534784505893431216058797658418978885625963258798300571402739`
- Certified lower endpoint of the [Rex2026] weighted unordered witness-tree cutoff $2 + \gamma^*$:
  `C_lb = 3.0477660838335739764834404452213937220333574431100974501692551856766056653633722718076035866579179294304307490124565875487718276476208673347829818855581684952600625494280172899327036966436924534784505893431216058797658418978885625963258798300571402738`
- Certificate file: `cert_c55a_250d.json` (SHA-256 `b42e177ad3ef502f3d2de19545d4343bc754741dc7bad268ff2515e6a75c59dd`)

## Two Independent Arithmetic Verifiers

1. **Verifier 1 (`verify_c55a_arb.py`)**: 340-dps FLINT `arb` ball arithmetic (`python3 -O`), certifying:
   - strict inequalities $0 < q(\gamma_{\mathrm{ub}}) < z_0 < 1$ and $0 < a(\gamma_{\mathrm{ub}}) < A$,
   - exact algebraic infinite-tail supersolution invariant for all $j > J_{\mathrm{exp}} = 330$ via $\Psi(2r, 2r^2, \dots) = r^4(5 - 3r^2)/(1 - r^2)^2$,
   - explicit supersolution inequalities $z_0^j(1 + A^j \Psi(u_j, u_{2j}, \dots)) \le u_j$ for all $j = 330, \dots, 2$ and strict inequality at $j = 1$ ($u_1 = y_{\mathrm{sup}}$, margin `+1.12885e-250`),
   - strict convexity subsolution $l_j < T(q^j, a^j)$ for $j = 330, \dots, 2$ and global positivity $g(y_-) + g'(y_-)(y_+ - y_-) > 0$ (margin `+1.09742e-250`) at $\gamma_{\mathrm{lb}}$,
   - exact width $C_{\mathrm{ub}} - C_{\mathrm{lb}} = 10^{-250}$, strict improvement $C_{\mathrm{ub}} < 3.0477660838335740$, and `18/18` adversarial negative controls rejected (`ast.Assert == 0`, 0 float literals, 0 `float()`).

2. **Verifier 2 (`verify_c55a_intiv.py`)**: Clean-room, zero-dependency pure Python 3 stdlib (`python3 -B -O -I -S`, imports ONLY `hashlib`, `os`, `sys`, `time`; custom zero-`json` strict parser; `ast.Assert == 0`, `ast.Div == 0`, 0 float literals, 0 `float()`):
   - 1280-bit outward-rounded fixed-point integer intervals `[lo / 2^1280, hi / 2^1280]`,
   - provably outward-rounded `iv_exp` via binary argument reduction ($|r| < 2^{-10}$) + Taylor series with explicit exact integer Lagrange remainder bound,
   - independently certifies the full all-$j$ supersolution, exact algebraic tail, lower-endpoint convexity subsolution, global divergence at $\gamma_{\mathrm{lb}}$, exact width $10^{-250}$, and strict improvement over `[NW2026-55a]`,
   - `18/18` adversarial negative controls rejected.

## Reproduction

```bash
# Verifier 1 (requires python-flint)
python3 -O verify_c55a_arb.py --self-test cert_c55a_250d.json

# Verifier 2 (zero dependencies, isolated stdlib Python 3)
python3 -B -O -I -S verify_c55a_intiv.py --self-test cert_c55a_250d.json
```

## Files

- `cert_c55a_250d.json`: Exact 250-decimal endpoints (`C_lb`, `C_ub`) and 256-decimal witness parameters (`z0`, `A`, `y_sup`, `y_minus`, `y_plus`).
- `verify_c55a_arb.py`: Independent Verifier 1 (`python-flint` Arb, 340 dps).
- `verify_c55a_intiv.py`: Independent Verifier 2 (zero-dependency pure Python 3 stdlib, 1280-bit integer intervals).
- `generate_c55a_cert.py`: Reproducible generator script for `cert_c55a_250d.json`.
- `PROOF.md`: Complete mathematical proof of the supersolution and convexity lower-endpoint arguments, with explicit scope separation.
- `run_logs.txt`: Recorded verification outputs, AST audit, em-dash check, and SHA-256 checksums.
- `LICENSE`: Creative Commons Attribution 4.0 International (`CC-BY-4.0`).

## Attribution and AI Disclosure

Prepared by Ricardo Pinho (ORCID `0009-0006-2744-2599`) with AI assistance for certificate generation, verifier implementation, proof drafting, and independent adversarial audit. Unrefereed; independent third-party replay is welcome.
