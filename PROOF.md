# Proof of the 250-Decimal-Digit Enclosure of the Weighted Unordered Witness-Tree Cutoff for $C_{55a}$

## 1. Statement of Results

Let $C_{55a}$ denote the coefficient of the acyclic chromatic index, i.e. the infimum of all $c > 0$ such that every simple graph $G$ of maximum degree $\Delta$ satisfies $\chi'_a(G) \le c \Delta + o(\Delta)$.

Define the bivariate generating function of rooted unordered trees in which every internal node has even outdegree $d \ge 4$, weighted by $z$ per vertex and $w$ per internal node:
$$T(z, w) = \sum_{n \ge 1} \sum_{i \ge 0} t(n, i)\, w^i z^n,$$
which satisfies the Pólya functional equation
$$T(z, w) = z\Big(1 + w\,\Psi\big(T(z, w), T(z^2, w^2), T(z^3, w^3), \dots\big)\Big),$$
where
$$\Psi(p_1, p_2, \dots) := \sum_{\substack{d \ge 4 \\ d \text{ even}}} Z(S_d)(p_1, p_2, \dots) = \frac{1}{2}\left[\exp\!\left(\sum_{k=1}^{\infty} \frac{p_k}{k}\right) + \exp\!\left(\sum_{k=1}^{\infty} \frac{(-1)^k p_k}{k}\right)\right] - 1 - \frac{p_1^2 + p_2}{2}.$$
For $\gamma > 0$, set
$$q(\gamma) := 1 - e^{-1/\gamma}, \qquad a(\gamma) := \frac{1}{\gamma\, q(\gamma)}.$$
Let $\gamma^*$ be the sharp convergence threshold of the weighted unordered witness-tree test introduced in [Rex2026]:
$$\gamma^* := \inf\big\{\gamma > 0 : \exists z_0 > q(\gamma),\; A \ge a(\gamma) \text{ such that } T(z_0, A) < \infty\big\}.$$

**Theorem 1 (Unconditional 250-Decimal-Place Enclosure of the Witness-Tree Cutoff).**
Let
$$C_{\mathrm{lb}} := \frac{N_{\mathrm{lb}}}{10^{250}} = 3.04776608383357397648344044522139372203335744311009\ldots 0571402738,$$
$$C_{\mathrm{ub}} := \frac{N_{\mathrm{lb}} + 1}{10^{250}} = 3.04776608383357397648344044522139372203335744311009\ldots 0571402739$$
(full 250-decimal-place values in `cert_c55a_250d.json`), and set $\gamma_{\mathrm{lb}} = C_{\mathrm{lb}} - 2$ and $\gamma_{\mathrm{ub}} = C_{\mathrm{ub}} - 2$. Then unconditionally:
1. There exist explicit rational numbers $z_0 > q(\gamma_{\mathrm{ub}})$ and $A > a(\gamma_{\mathrm{ub}})$ (stored in `cert_c55a_250d.json`) such that $T(z_0, A) \le y_{\mathrm{sup}} < \infty$.
2. $T(q(\gamma_{\mathrm{lb}}), a(\gamma_{\mathrm{lb}})) = +\infty$.
3. Consequently, the exact convergence cutoff $2 + \gamma^*$ of the [Rex2026] weighted unordered witness-tree test satisfies
   $$C_{\mathrm{lb}} < 2 + \gamma^* < C_{\mathrm{ub}} < 3.0477660838335740, \qquad C_{\mathrm{ub}} - C_{\mathrm{lb}} = 10^{-250},$$
   strictly improving the 16-decimal-place cutoff upper bound `3.0477660838335740*` of [NW2026-55a] by $-2.35165595547786\ldots \times 10^{-17}$ (`+234` certified decimal digits).

**Corollary 1 (Conditional Graph-Theoretic Upper Bound on $C_{55a}$).**
Assume the witness-forest probability estimate
$$\Pr[V_F] = O\!\left(\prod_{i=1}^{s} \frac{1}{\gamma}\, q(\gamma)^{d_i - 1}\right)$$
for unmarked unordered witness forests $F$ whose internal nodes have even outdegrees $d_i \ge 4$ (as used in [Rex2026], [Feng2026-55a], and [NW2026-55a], matching the proof of [KLS2026] Lemma 7 where $d_i = 2k_i - 2$; note that the printed statement of [KLS2026] Lemma 7 on p. 10 calls $2k_i$ the outdegree while writing exponent $2k_i - 3$, an indexing discrepancy between $d_i = 2k_i$ and $d_i = 2k_i - 2$, and the counting step in [KLS2026] Lemma 7 is unrefereed and has been challenged in the literature), together with the termination framework (Lemma 3) of [KLS2026]. *Conditional on* these external hypotheses, combining Theorem 1(1) with Lemma A of [Rex2026] yields, for every simple graph $G$ of maximum degree $\Delta \ge 2$,
$$\chi'_a(G) \le \lceil C_{\mathrm{ub}}(\Delta - 1)\rceil + 1,$$
and therefore
$$C_{55a} \le C_{\mathrm{ub}} < 3.0477660838335740.$$

---

## 2. Proof of Theorem 1(1) (All-$j$ Supersolution Certificate)

### 2.1 Monotonicity of $\Psi$ and Partial Sums

For each $N \ge 1$, let $T_N(z, w) = \sum_{n=1}^N \sum_{i \ge 0} t(n, i) w^i z^n$ be the partial sum of $T(z, w)$ over trees with at most $N$ vertices. Every coefficient $t(n, i)$ is a nonnegative integer, and $T_1(z, w) = z$. For $N \ge 2$, every tree of size at most $N$ is either a single vertex or a root attached to an unordered multiset of $d$ subtrees ($d \ge 4$ even), each of size at most $N - 1$; hence for all $z, w \ge 0$,
$$T_N(z, w) \le z\Big(1 + w\,\Psi\big(T_{N-1}(z, w), T_{N-1}(z^2, w^2), T_{N-1}(z^3, w^3), \dots\big)\Big).$$
Every cycle index polynomial $Z(S_d)(p_1, p_2, \dots)$ has strictly nonnegative rational coefficients, so $\Psi(p_1, p_2, \dots)$ is coordinatewise nondecreasing on $[0, \infty)^{\mathbb{N}}$ whenever $\sum_{k=1}^\infty p_k / k < \infty$.

### 2.2 Exact Closed Form on Geometric Tails

**Lemma 1 (Exact Geometric Tail Identity).** For every real $r \in [0, 1)$,
$$\Psi(2r, 2r^2, 2r^3, \dots) = \frac{r^4(5 - 3r^2)}{(1 - r^2)^2} \le \frac{5 r^4}{(1 - r^2)^2}.$$

*Proof.* Substituting $p_k = 2 r^k$ into the Pólya exponential gives
$$\sum_{k=1}^\infty \frac{2 r^k}{k} = -2\ln(1 - r), \qquad \sum_{k=1}^\infty \frac{(-1)^k 2 r^k}{k} = -2\ln(1 + r).$$
Therefore
$$\Psi(2r, 2r^2, 2r^3, \dots) = \frac{1}{2}\left(\frac{1}{(1-r)^2} + \frac{1}{(1+r)^2}\right) - 1 - \frac{(2r)^2 + 2r^2}{2} = \frac{1 + r^2}{(1 - r^2)^2} - (1 + 3r^2).$$
Clearing the common denominator $(1 - r^2)^2 = 1 - 2r^2 + r^4$ yields numerator
$$(1 + r^2) - (1 + 3r^2)(1 - 2r^2 + r^4) = (1 + r^2) - (1 + r^2 - 5r^4 + 3r^6) = 5r^4 - 3r^6 = r^4(5 - 3r^2) \le 5r^4.$$
Since $r \in [0, 1)$, $5 - 3r^2 \le 5$, establishing the lemma.

### 2.3 Infinite Supersolution Construction and Induction on $N$

Fix $0 < z_0 < 1$, $A > 0$, and integers $10 \le J_{\mathrm{exp}}$ and $J_{\mathrm{sum}} \ge 2 J_{\mathrm{exp}}$ (in our certificate, $J_{\mathrm{exp}} = 330$ and $J_{\mathrm{sum}} = 1350$). Suppose the verifiers certify:
1. $0 < q(\gamma_{\mathrm{ub}}) < z_0 < 1$ and $0 < a(\gamma_{\mathrm{ub}}) < A$.
2. $A z_0^4 < 1$ and $\dfrac{5 A^{J_{\mathrm{exp}}+1} z_0^{4(J_{\mathrm{exp}}+1)}}{(1 - z_0^{2(J_{\mathrm{exp}}+1)})^2} < 1$.
3. For every $j > J_{\mathrm{exp}}$, define analytically
   $$u_j := z_0^j \left(1 + \frac{5 A^j z_0^{4j}}{(1 - z_0^{2j})^2}\right).$$
   Because $A z_0^4 < 1$ and $0 < z_0^2 < 1$, the ratio $5 A^j z_0^{4j} / (1 - z_0^{2j})^2$ is strictly decreasing in $j$, so by (2) it is strictly less than $1$ for every $j > J_{\mathrm{exp}}$, giving $z_0^j \le u_j < 2 z_0^j$ for all $j > J_{\mathrm{exp}}$.
4. For every $j \in \{J_{\mathrm{exp}}, J_{\mathrm{exp}} - 1, \dots, 2, 1\}$ (with $u_1 = y_{\mathrm{sup}}$ read from `cert_c55a_250d.json`), we certify $u_j \ge z_0^j$ and
   $$z_0^j\Big(1 + A^j\,\Psi(u_j, u_{2j}, u_{3j}, \dots)\Big) \le u_j$$
   (with strict inequality at $j = 1$). To evaluate $\Psi(u_j, u_{2j}, \dots)$ rigorously without truncating the infinite sum, let $K_j = \lfloor J_{\mathrm{sum}} / j \rfloor$. For every $k > K_j$, we have $kj > J_{\mathrm{sum}} > J_{\mathrm{exp}}$, so $0 \le u_{kj} < 2 z_0^{kj}$, and hence
   $$0 \le \sum_{k = K_j + 1}^{\infty} \frac{u_{kj}}{k} \le \frac{2 z_0^{(K_j + 1)j}}{(K_j + 1)(1 - z_0^j)} =: E_j, \qquad \left|\sum_{k = K_j + 1}^{\infty} \frac{(-1)^k u_{kj}}{k}\right| \le E_j.$$
   Enclosing $S_+(j) \in [S_+^{\mathrm{fin}}(j), S_+^{\mathrm{fin}}(j) + E_j]$ and $S_-(j) \in [S_-^{\mathrm{fin}}(j) - E_j, S_-^{\mathrm{fin}}(j) + E_j]$ yields a valid upper bound on $\Psi(u_j, u_{2j}, \dots)$ for all $1 \le j \le J_{\mathrm{exp}}$.

**Proposition 1.** Under (1)-(4), $T_N(z_0^j, A^j) \le u_j$ for all $N \ge 1$ and all $j \ge 1$.

*Proof by induction on $N$.* For $N = 1$, $T_1(z_0^j, A^j) = z_0^j \le u_j$ for all $j \ge 1$. Assume $T_{N-1}(z_0^j, A^j) \le u_j$ for all $j \ge 1$.
- If $j > J_{\mathrm{exp}}$, then for every $k \ge 1$ we have $kj > J_{\mathrm{exp}}$, so $T_{N-1}(z_0^{kj}, A^{kj}) \le u_{kj} < 2 z_0^{kj}$. By coordinatewise monotonicity of $\Psi$ and Lemma 1 with $r = z_0^j$,
  $$T_N(z_0^j, A^j) \le z_0^j\Big(1 + A^j\,\Psi(2 z_0^j, 2 z_0^{2j}, \dots)\Big) \le z_0^j\left(1 + \frac{5 A^j z_0^{4j}}{(1 - z_0^{2j})^2}\right) = u_j.$$
- If $1 \le j \le J_{\mathrm{exp}}$, then by monotonicity of $\Psi$ and the certified inequality (4),
  $$T_N(z_0^j, A^j) \le z_0^j\Big(1 + A^j\,\Psi(u_j, u_{2j}, u_{3j}, \dots)\Big) \le u_j.$$
This completes the induction. Letting $N \to \infty$ gives $T(z_0, A) \le u_1 = y_{\mathrm{sup}} < \infty$.

---

## 3. Proof of Theorem 1(2)-(3) (Convexity Subsolution and Cutoff Lower Endpoint)

Set $\gamma = \gamma_{\mathrm{lb}} = C_{\mathrm{lb}} - 2$, $z = q(\gamma_{\mathrm{lb}})$, and $w = a(\gamma_{\mathrm{lb}})$. Both $q(\gamma) = 1 - e^{-1/\gamma}$ and $a(\gamma) = \frac{1/\gamma}{1 - e^{-1/\gamma}}$ are strictly decreasing on $(0, \infty)$ (since $\frac{d}{du}\frac{u}{1-e^{-u}} = \frac{1 - (1+u)e^{-u}}{(1-e^{-u})^2} > 0$ for all $u > 0$). Thus if $T(z, w) = +\infty$, then for every $\gamma \le \gamma_{\mathrm{lb}}$, $z_0 > q(\gamma) \ge z$ and $A \ge a(\gamma) \ge w$ imply $T(z_0, A) \ge T(z, w) = +\infty$, so $\gamma^* \ge \gamma_{\mathrm{lb}}$. (In fact $\gamma^* > \gamma_{\mathrm{lb}}$ strictly because the strict inequality below persists on a small neighborhood of $\gamma_{\mathrm{lb}}$.)

### 3.1 Convexity Subsolution Lemma

For $J_{\mathrm{exp}} < j \le J_{\mathrm{sum}}$, choose any certified lower witness $0 < l_j \le z^j$ (e.g. $z^j$ or a downward-rounded dyadic lower bound of $z^j$), so $0 < l_j \le T_1(z^j, w^j) \le T(z^j, w^j)$. Proceeding downward for $j = J_{\mathrm{exp}}, \dots, 2$, assume $0 < l_{kj} \le T(z^{kj}, w^{kj})$ for all $2 \le k \le K_j = \lfloor J_{\mathrm{sum}} / j \rfloor$, and define
$$h_j(t) := z^j\Big(1 + w^j\,\Psi(t, l_{2j}, \dots, l_{K_j j}, 0, 0, \dots)\Big) - t, \qquad t \ge 0.$$
Write $S_+^{(j)} = \sum_{k=2}^{K_j} l_{kj}/k$ and $S_-^{(j)} = \sum_{k=2}^{K_j} (-1)^k l_{kj}/k$. Then
$$S_+^{(j)} + S_-^{(j)} = 2 \sum_{m=1}^{\lfloor K_j/2 \rfloor} \frac{l_{2mj}}{2m} \ge 0,$$
so by AM-GM, for every $t > 0$,
$$h_j''(t) = z^j w^j \left(\frac{e^{t + S_+^{(j)}} + e^{-t + S_-^{(j)}}}{2} - 1\right) \ge z^j w^j \left(e^{(S_+^{(j)} + S_-^{(j)})/2} - 1\right) \ge 0,$$
with strict inequality $h_j''(t) > 0$ for every $t > 0$ (since if $S_+^{(j)} = S_-^{(j)} = 0$, then $\frac{e^t + e^{-t}}{2} = \cosh(t) > 1$ for all $t > 0$; and if $S_+^{(j)} + S_-^{(j)} > 0$, then $e^{(S_+^{(j)} + S_-^{(j)})/2} > 1$ everywhere). Thus $h_j$ is strictly convex on $[0, \infty)$.

If $l_j > 0$ satisfies $h_j(l_j) > 0$ and $h_j'(l_j) < 0$, then $h_j'$ is strictly negative on $[0, l_j]$, so $h_j(t) \ge h_j(l_j) > 0$ for every $t \in [0, l_j]$. On the other hand, if $T(z^j, w^j) < \infty$, then by coordinatewise monotonicity of $\Psi$ and $l_{kj} \le T(z^{kj}, w^{kj})$,
$$h_j(T(z^j, w^j)) \le z^j\Big(1 + w^j\,\Psi(T(z^j, w^j), T(z^{2j}, w^{2j}), \dots)\Big) - T(z^j, w^j) = 0.$$
Hence $l_j < T(z^j, w^j)$ unconditionally.

### 3.2 Proof of Divergence at $j = 1$

Define
$$g(y) := z\Big(1 + w\,\Psi(y, l_2, l_3, \dots, l_{J_{\mathrm{sum}}}, 0, 0, \dots)\Big) - y, \qquad y \ge 0.$$
Since $S_+^{\mathrm{lo}} + S_-^{\mathrm{lo}} = 2 \sum_{m=1}^{\lfloor J_{\mathrm{sum}}/2 \rfloor} l_{2m}/(2m) \ge l_2 > 0$, we have $g''(y) > 0$ for all $y \in \mathbb{R}$, so $g$ is strictly convex on $\mathbb{R}$. Both verifiers certify for the explicit rational bracket $0 < y_- < y_+$ in `cert_c55a_250d.json` that
$$g'(y_-) < 0 < g'(y_+) \qquad \text{and} \qquad g(y_-) + g'(y_-)(y_+ - y_-) > 0.$$
By strict convexity, the unique global minimizer $y_{\min}$ of $g$ lies in $(y_-, y_+)$, and for every $y \ge 0$,
$$g(y) \ge g(y_{\min}) \ge g(y_-) + g'(y_-)(y_{\min} - y_-) > g(y_-) + g'(y_-)(y_+ - y_-) > 0.$$
If $T(z, w)$ were finite, then monotonicity of $\Psi$ would give $0 = z(1 + w\Psi(T(z, w), T(z^2, w^2), \dots)) - T(z, w) \ge g(T(z, w)) > 0$, a contradiction. Thus $T(q(\gamma_{\mathrm{lb}}), a(\gamma_{\mathrm{lb}})) = +\infty$, and $2 + \gamma^* > C_{\mathrm{lb}}$.

---

## 4. Scope and Dependencies

- **Unconditionally certified in both verifiers (Theorem 1):** $T(z_0, A) \le y_{\mathrm{sup}} < \infty$ with $z_0 > q(\gamma_{\mathrm{ub}})$, $A > a(\gamma_{\mathrm{ub}})$; $T(q(\gamma_{\mathrm{lb}}), a(\gamma_{\mathrm{lb}})) = +\infty$; exact width $C_{\mathrm{ub}} - C_{\mathrm{lb}} = 10^{-250}$; and strict improvement $C_{\mathrm{ub}} < 3.0477660838335740$.
- **Inherited external hypotheses (Corollary 1, conditional):** The graph-theoretic deduction from $T(z_0, A) < \infty$ (with $z_0 > q(\gamma)$, $A \ge a(\gamma)$) to $\chi'_a(G) \le \lceil (2 + \gamma)(\Delta - 1)\rceil + 1$ (for $\Delta \ge 2$) and $C_{55a} \le 2 + \gamma$ is conditional on the witness-forest probability estimate $\Pr[V_F] = O(\prod_{i=1}^s \gamma^{-1} q(\gamma)^{d_i - 1})$ (with $d_i \ge 4$ even denoting internal-node outdegree, matching the $d_i = 2k_i - 2$ convention of [Rex2026] and the proof of [KLS2026] Lemma 7, rather than the literal printed $d_i = 2k_i$ wording on p. 10 of [KLS2026]) and the termination framework (Lemma 3) of [KLS2026] (`arXiv:2602.14859`), together with Lemma A of [Rex2026]. [KLS2026] is an unrefereed preprint whose Lemma 7 counting step has been challenged; this repository does not re-prove or vouch for that probability estimate.

## References

- [KLS2026] L. Kirousis, J. Livieratos, and A. Singh, *An improvement on the bound for the acyclic chromatic index*, `arXiv:2602.14859` (2026).
- [Rex2026] `@rexmhall09`, *Acyclic chromatic index: $C_{55} \le 3.048$, proof note and ball-arithmetic certificate*, commit `ef9e2301be6460972904ac895094855d99619411` (2026).
- [Feng2026-55a] K. Feng, *Rational supersolution and verification for the acyclic chromatic index*, commit `9c7f4d3e0305c7063f2f15064fa77a30acb8915b` (2026).
- [NW2026-55a] D. Wright (NIGHTFALL), *Exact cutoff bracket for weighted unordered witness trees*, commit `2de8add5f99ed9db9a30d7408bd2923c105f4f94` (2026).
