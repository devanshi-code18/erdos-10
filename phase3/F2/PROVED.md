# Erdős #10, phase 3, F2: PROVED items, referee-ready (final)

Private. Agent F2, [agent]. Each item states its exact hypotheses; proofs are copied from the final report (an internal note).
Standing inputs:
- RH = Riemann Hypothesis (Alpöge 2026, Lean-verified: Lean FRO statement 2026-11-21).
- GRH = no zeros of L(s,χ) with Re s > 1/2, for every Dirichlet character (same Lean development, theorem 3 on Sutherland's verification page). Dirichlet only.
- Selberg (under RH): ∫_X^{2X} |ψ(x+h) − ψ(x) − h|² dx ≪ hX log² X for 1 ≤ h ≤ X, and Σ_{p_j ≤ x} (p_{j+1} − p_j)² ≪ x log³ x.
- A05 ENTROPY.md (refereed in restart): a disjoint-deficiency bound (D) at (θ, γ) gives f(n) ≤ (θ/2 + (1−θ)H^{-1}(γ/(1−θ)) + o(1)) log2 n.
- A05 BORROWS.md: borrow rule and projection bijection for n − p.
- Bourgain, Prescribing the binary digits of primes II (arXiv 1307.0398); Swaenepoel, PLMS 121 (2020), c(2) = 0.0021.
- Gafni–Tao arXiv 2505.24017 Thm 1.3; Järviniemi arXiv 2212.10965v2 Thm "many".

## Summary of statements
- **P1 (§0.1, given RH).** For every n ≥ n0(ε): f(n) ≤ (0.23683776 + ε) log2 n, where f(n) = min_{p ≤ n} s_2(n − p). For every large L there are exactly-L-bit primes with ≥ (0.763162 − ε)L ones and exactly-L-bit primes with ≤ (0.236838 + ε)L ones.
- **P2 (§0.1, given RH).** E_{cL}(X) := #{n ≤ X : f(n) > c log2 n} ≪ X^{1−2c+ε} for 0 < c < 0.2368.
- **P3 (§0.3, given GRH).** Let C be a cylinder of L-bit integers with top bit 1 and bit 0 equal to 1 prescribed, whose free positions contain a contiguous block [K, K+h) ⊂ [1, L−2] with h ≥ L/2 + 4 log2 L; other positions arbitrary. Then #{primes in C} = (1 + O(1/L))·2|C|/(L log 2). Generalization: the same holds if h + F_below/2 ≥ L/2 + 3 log2 L + C0, F_below = number of free positions below K.
- **P4 (§0.5, given RH).** E_k(X) := #{n ≤ X : f(n) > k} ≪ X (log X)³ 2^{−k}, uniformly in k ≥ 1.
- **P5 (§0.6, given RH).** For fixed λ ∈ (0.2368378, 1/2] and ε > 0: #{p < X : s_2(p) ≤ λ log2 X} ≥ X^{e_RH(λ) − ε} for X ≥ X0(λ, ε), with e_RH(λ) = max_{θ ∈ (0,1/2]} [θ + (1−θ)H((λ−θ/2)/(1−θ))] subject to (1−θ)H((λ−θ/2)/(1−θ)) > 1 − 2θ. The same holds for zeros.
- **P6 (§3, unconditional given Bourgain II / Swaenepoel).** Transfer lemma: for 2^{L−1} ≤ n < 2^L and T ⊂ [1, L−3] a union of ρ maximal runs with |T| + ρ + 2 ≤ c(L−1), and any values on T, there are (1+o(1))·2^{L−1−|T|−ρ−2}·2/log(2^{L−1}) primes p ∈ [2^{L−2}, 2^{L−1}) with the digits of n − p prescribed on T. Consequence: f(n) ≤ ((1−c)/2 + o(1)) log2 n; 0.49895 with Swaenepoel's c(2) = 0.0021.
- **P7 (§5, unconditional given Gafni–Tao / Järviniemi).** For c > 0 and θ < 2c: E_{cL}(X) ≪ X^{μ(θ)+ε}, where μ is the short-interval PNT exceptional exponent; and E_{cL}(X) ≪ X^{θ+γ+ε} for Järviniemi's (θ, γ) ∈ {(0.45, 0.18), (0.5, 0.07)} with c > θ/2. P2 supersedes this for c < 0.2368.

## Proofs (verbatim from the report)

### 0.1 PROVED (given RH): coefficient 0.2368378, 76.316% ones at every length
Selberg (RH): ∫_X^{2X} |ψ(x+h) − ψ(x) − h|² dx ≪ hX log² X for 1 ≤ h ≤ X; equivalently μ(θ) ≤ 1 − θ for 0 < θ ≤ 1/2 (Bazzanella–Perelli Thm 2(ii), quoted as Gafni–Tao Lemma 1.5(ii)). Chebyshev: x ∈ [X, 2X] with fewer than h/(3 log 3X) primes in [x, x+h] form a set of measure ≪ X log⁴ X / h. A disjoint family of N deficient windows [a, a+a^θ] gives measure ≫ N·X^θ of deficient half-windows, so N ≪ X^{1−2θ+ε}: hypothesis (D) of A05 ENTROPY.md holds with γ(θ) = 1 − 2θ for every θ ∈ (0, 1/2). A05's upper-bound proof gives f(n) ≤ (θ/2 + (1−θ)h((1−2θ)/(1−θ)) + o(1))L; minimized at θ = 0.392253, value 0.23683776 (`calc/breakeven.py`; A04 R2's closed form 1/2 − (1/2 − c')/(2 − H(c')) gives the same 0.23683776 at c' = 0.066987; A04 printed 0.236841). The windows a_u = n − B(u+1) lie in [3n/4, n]; at n = 2^L − 1 every counted prime has exactly L bits, so L-bit primes with at most (0.236838 + ε)L zeros exist for every large L. The few-ones version: take a_u = 2^{L−1} + B·u with u sparse in the bits below position L−1; the same (D) bound applies to this disjoint family in [2^{L−1}, 2^L]. Exceptional sets (§5 argument with μ(θ) = 1 − θ): E_{cL}(X) ≪ X^{1−2c+ε} for 0 < c < 0.2368, and E = 0 eventually above.

### 0.3 PROVED (given GRH): prescribed bits up to half the length
Let C be a cylinder of L-bit integers: top bit 1 and bit 0 equal to 1 prescribed, and suppose the free positions contain a contiguous block [K, K+h) ⊂ [1, L−2] with h ≥ L/2 + 4 log2 L. Values on every other position are arbitrary (up to L/2 − 4 log2 L − 2 prescribed bits). Then #{primes in C} = (1 + O(1/L))·2|C|/(L log 2) (referee fix: log m varies by O(1) across [2^{L−1}, 2^L)); for Σ_{p∈C} log p the relative error is O(L^{−2}).
Proof. Fixing all bits outside [K, K+h) splits C into pieces P = {m ≡ b (mod 2^K)} ∩ [A, A + 2^{K+h}) with b odd. GRH (explicit formula for χ mod 2^K, truncated at T = x) gives ψ(A + 2^{K+h}; 2^K, b) − ψ(A; 2^K, b) = 2^{K+h}/2^{K−1} + O(2^{L/2} L²) uniformly. The main term 2^{h+1} exceeds the error by a factor ≥ L² since h ≥ L/2 + 4 log2 L. Prime powers p^k, k ≥ 2, in [2^{L−1}, 2^L) number ≪ 2^{L/2}, negligible against the main term 2^{h+1}/L of any piece. Pass from ψ to π by partial summation inside each piece (log m = L log 2 + O(1) on [2^{L−1}, 2^L)). Sum over pieces. ∎
Generalization (PROVED, same input). Let [K, K+h) be any contiguous free block and F_below the number of free positions below K, in any pattern. If h + F_below/2 ≥ L/2 + 3 log2 L + C, the asymptotic still holds. Fix the bits above K + h (free ones enumerated). The residues mod 2^K allowed by the cylinder form a set B' of odd classes with |B'| = 2^{F_below}. Write the piece-family count as Σ_{b∈B'} ψ(I; 2^K, b) = |B'|·|I|/2^{K−1} + (1/φ(2^K)) Σ_{χ≠χ0} B̂'(χ̄) E_χ(I) with |E_χ(I)| ≪ 2^{L/2}L² (GRH). Cauchy–Schwarz and Parseval (Σ_χ |B̂'(χ)|² = φ(2^K)|B'|) give error ≪ 2^{L/2}L²·|B'|^{1/2}, against the main term |B'|·2^{h+1}. Free bits below the block count half; free bits above it count nothing. The ones cap is unchanged: maximizing L − (h + F_below)/2 under h + F_below/2 ≥ L/2 gives F_below = 0, h = L/2, 75%.
Consequences: (i) primes with ones fraction 3/4 − o(1) (prescribe ones outside the block); (ii) by the §3 transfer lemma with two runs, every n has primes p with n − p zero outside one block of length L/2 + O(log L): f(n) ≤ L/4 + O(sqrt(L log L)), the same as RH windows. (iii) Swaenepoel's 0.21% becomes ≈ 50% for block-shaped patterns. Spread free sets with no long block are not covered: decomposing into interval-class pieces leaves pieces with fewer than 2^{L/2} elements, and the circle-method route under GRH pays the Gauss-sum factor 2^{k/2} at each dyadic level k. Parseval: any cylinder with r prescribed bits has normalized Fourier ℓ¹ ≥ 2^r, so r ≥ L/2 is beyond square-root cancellation for any method of this type.

### 0.5 PROVED (given RH): fixed-budget exceptional sets E_k(X) ≪ X (log X)³ 2^{−k}, uniformly in k
If (n − 2^k, n] contains a prime p then s_2(n − p) ≤ k, since n − p < 2^k. An n with no such prime lies in [p_j + 2^k, p_{j+1}) for a prime gap g_j = p_{j+1} − p_j > 2^k; such a gap holds fewer than g_j of them. Hence E_k(X) ≤ Σ_{p_j ≤ X, g_j > 2^k} g_j ≤ 2^{−k} Σ_{p_j ≤ X} g_j² ≪ X (log X)³ 2^{−k} by Selberg's theorem under RH (Σ_{p_j ≤ x} g_j² ≪ x log³ x). Compare A02 claim 9 (unconditional before RH): X·e^{−k/200} = X·2^{−k/138.6}. The RH bound is better once k ≥ 3.02·log2 log X. It is still far from the polylog target of F1: at fixed k it saves only 2^{−k}, and block amplification does not convert it. Relay to F1.

### 0.6 PROVED (given RH): large-deviation counts of primes with few ones (or few zeros)
For every fixed λ ∈ (0.2368378, 1/2] and ε > 0, #{p < X : s_2(p) ≤ λ log2 X} ≥ X^{e_RH(λ) − ε} for large X, where
e_RH(λ) = max over θ ∈ (0, 1/2] of θ + (1−θ)H((λ − θ/2)/(1−θ)), subject to (1−θ)H((λ−θ/2)/(1−θ)) > 1 − 2θ.
Proof: windows [a_u, a_u + a_u^θ] with a_u = 2^{L−1} + B·u, u of weight (λ − θ/2 − ε)L in the top (1−θ)L − 1 positions; RH (§0.1) leaves at most X^{1−2θ+ε} of them deficient, the constraint makes these a negligible fraction, and each good window holds ≫ X^θ/L primes, all but o(1) of them with low-block weight ≤ (θ/2 + ε)L (Hoeffding). The same holds for zeros (n = 2^L − 1 side). `calc/ldev.py`:

| λ | truth H(λ) | e_RH(λ) | Järviniemi only | GRH pieces only |
|---|---|---|---|---|
| 0.237 | 0.790 | 0.621 | — | — |
| 0.25 | 0.811 | 0.728 | — | 0.500 |
| 0.26 | 0.827 | 0.766 | 0.638 | 0.571 |
| 0.30 | 0.881 | 0.861 | 0.766 | 0.735 |
| 0.33 | 0.915 | 0.906 | 0.837 | 0.817 |
| 0.40 | 0.971 | 0.970 | 0.946 | 0.941 |
| 0.45 | 0.993 | 0.993 | 0.987 | 0.986 |

So for λ ≥ 0.33 the RH lower bound is within X^{0.01} of the trivial upper bound X^{H(λ)}. DMR's local law is asymptotic only in the central window |λ − 1/2| ≪ sqrt(log L/L); these are exponent-level lower bounds, not asymptotics.

## 3. PROVED: Bourgain / Swaenepoel transfer to differences n − p

**Lemma (cost one bit per run).** Let c > 0 be an admissible proportion for prescribed-digit primes in base 2 (Bourgain II with c_B, or Swaenepoel with c(2) = 0.0021 and her hypotheses: positions 0 and top prescribed, digit 0 odd, top digit 1). Let 2^{L−1} <= n < 2^L, and T ⊂ [1, L−3] a union of ρ maximal runs with |T| + ρ + 2 <= c(L−1). For any values (v_i)_{i∈T} there are (1+o(1))·2^{L−1−|T|−ρ−2}·2/log(2^{L−1}) primes p ∈ [2^{L−2}, 2^{L−1}) (constant adjusted by one bit if a run starts at position 1) such that the binary digits of r = n − p satisfy r_i = v_i for all i ∈ T. Uniform in n, T, v.

Proof. Write b_i for the borrow into bit i of n − p (b_0 = 0). From A05 BORROWS.md: r_i = n_i ⊕ p_i ⊕ b_i and b_{i+1} = b_i if n_i = p_i, else p_i. Prescribe p as follows: p_0 = 1, p_{L−2} = 1 (top bit of an (L−1)-bit integer), so p ∈ [2^{L−2}, 2^{L−1}) ⊂ (0, n). For each maximal run [s, e] ⊂ T with s >= 2 prescribe p_{s−1} = 1 − n_{s−1}; then b_s = p_{s−1} is determined. If s = 1, b_1 = [n_0 < p_0] = 1 − n_0 is already determined. Inside the run, for k = s, ..., e in increasing order, set p_k = n_k ⊕ v_k ⊕ b_k; then r_k = v_k, and b_{k+1} is determined by n_k, p_k, b_k. The prescribed positions s−1 lie outside T by maximality, are distinct for distinct runs, and are <= L−4, so no position is prescribed twice. The resulting cylinder has |T| + ρ + 2 prescribed bits (one fewer if a run starts at 1), and its primes all have the required pattern. Apply Bourgain II / Swaenepoel Theorem 1 in length L−1. ∎

**Consequence (exact reach of these inputs for f).** Take one run T of length t = ⌊c(L−1)⌋ − 3 and v = 0. On the free positions F of the cylinder, the map p ↦ (r_i)_{i∈F} is a bijection (A05 BORROWS.md, projection lemma), so r restricted to F is uniform over the cylinder. Positions outside T ∪ F number <= 4. By Hoeffding, all but a fraction L^{−2} of the cylinder has s_2(r) <= |F|/2 + sqrt(|F| log L) + 4; the primes form a fraction ≍ 1/L, so some prime p <= n has s_2(n−p) <= (L − t)/2 + O(sqrt(L log L)). Hence f(n) <= ((1−c)/2 + o(1))L for every n: 0.49895 with Swaenepoel's c(2). The run may be placed anywhere, so "n − p has a run of cL − O(1) zeros at any prescribed location" holds for every n. Spread patterns cost up to a factor 2 (one helper bit per isolated position).

## 5. PROVED: power-saving exceptional sets at budget cL

Let E_k(X) = #{n <= X : f(n) > k}. For fixed c > 0 and any θ < 2c:

E_{cL}(X) ≪ X^{μ(θ)+ε},  and, from Järviniemi (θ,γ) ∈ {(0.45, 0.18), (0.5, 0.07)} with c > θ/2, E_{cL}(X) ≪ X^{θ+γ+ε}.

Proof. If n is large and PNT holds in [x, x+x^θ] with x = n − n^θ up to factor 1/3 (x ∉ E_{1/3}(X, θ) of Gafni–Tao), the interval holds ≥ x^θ/(4 log x) primes (higher prime powers in it number ≪ x^{θ−1/2} + log x, each of weight ≤ log 3x), and the Hoeffding argument gives f(n) <= θL/2 + O(sqrt(L log L)) < cL. Shifting x by <= 1 changes the Λ-sum by O(log x), so integers n with x(n) ∈ E_{1/3} number ≪ |E_{1/4}(X, θ)| + 1 ≪ X^{μ(θ)+ε}. For the Järviniemi form, choose a maximal disjoint subfamily of the deficient windows (n − n^θ, n]; every deficient window meets a chosen one, so deficient n lie within 3X^θ of the <= CX^{γ+ν} chosen starts. ∎

Values (μ from Gafni–Tao Theorem 1.3 + Table 1, my implementation): c = 0.07: X^{0.9954}; 0.08: X^{0.9815}; 0.1: X^{0.9538}; 0.125: X^{0.9219}; 0.15: X^{0.910}; 0.2: X^{0.880}; c > 0.225: X^{0.63}; c > 0.25: X^{0.57}; c > α*: E = 0 eventually; under RH X^{1−2c}. Compare A02 claim 9: X·e^{−k/200} = X^{1 − c/138.6} at k = cL; the new bound is better for c > 0.0670, A02 remains the only power-type bound for bounded or slowly growing k. For F1: this does not touch the fixed-k polylog target.

## Data item under review (CHECKED)
z(L) ≤ 2 and w(L) ≤ 4 for all 3 ≤ L ≤ 6000; see `sparse/SUMMARY.md` in the final bundle (two codes, 0 mismatches).
