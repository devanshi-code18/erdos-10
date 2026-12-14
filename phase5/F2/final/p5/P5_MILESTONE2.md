# Erdős #10, phase 5, agent F2. Milestone 2: H_UHL numerics and the Type II wall in F_2[t] and Z

Private. CHECKED = exact computation with the code in the bundle (single code unless stated). HYPOTHESIS / PROVED as before.

## Summary
1. **H_UHL is supported numerically (CHECKED, L = 26 and 30).** At the structured points a/q, those with |G_1(a/q)| ≥ λL where G_1(θ) = Σ_{j<L} e(2^jθ), the error S(a/q) − μ(q)N/φ(q) has the same mean square as at all points: about 5–14·N. That is square-root size, not the size qN that GRH allows pointwise. q ranges over [2^14, 2^16] and includes Mersenne and Fermat-type q.
2. **The Fourier-ℓ¹ wall is a property of the method, not of the arithmetic (CHECKED, Z and F_2[t]).**
   - With arithmetic coefficients (prime × Möbius in Z; irreducible × Möbius in F_2[t]), the tilted Type II sum Σ a_m b_n (w(mn) − mean) behaves like the random model at q = 0.2368, within a factor of 2 for d = 12, 13, 14. There the ℓ¹ prediction exceeds 1 (it is 20–37, i.e. no information).
   - With worst-case coefficients over full polynomial spaces, the operator norm of (w(gh) − mean) nearly reaches the Hankel/Walsh ℓ¹ bound (within 0.03–0.06 per coefficient). The excess sits on degenerate rows (g = t^j, low-weight g).
   - So a proof that bypasses ℓ¹ must use flatness of the coefficient sequences (they put little mass on degenerate rows), not just |a|, |b| ≤ 1.
3. **Interpretation.** Gap (2) is now a precise target: a restricted-norm Type II bound for tilted digit weights, where the restriction excludes mass on low-weight multipliers. F_2[t] shows the same phenomenon with no carries. That makes it the right model for a first proof (plan in §4).

## 1. H_UHL numerics (`huhl/huhl.py`)
Method: N = 2^L, all primes p < N with weight log p. For each q, ψ(N;q,b) by residue-class sums (bincount); then S(a/q) = Σ_b ψ_b e(ab/q) by FFT; Err(a) = S(a/q) − μ(q)N/φ(q) over reduced a. A_q(λ) = {a : |G_1(a/q)| ≥ λL}.

L = 30 (N ≈ 1.07·10^9; q ≈ 2^15, so qN ≈ 3·10^4 N):
| q | mean\|Err\|²/N (all a) | max\|Err\|²/N | \|A(0.5)\| / mean on A(0.5) | \|A(0.6)\| / mean | \|A(0.7)\| / mean |
|---|---|---|---|---|---|
| 31711 | 7.86 | 73.7 | 110 / 6.70 | 30 / 8.40 | 2 / 7.99 |
| 56833 | 8.40 | 90.6 | 86 / 6.26 | 8 / 3.29 | — |
| 63101 | 8.61 | 119.9 | 52 / 10.88 | — | — |
| 32767 = 2^15 − 1 | 7.98 | 72.5 | 450 / 7.75 | 210 / 7.79 | 30 / 6.10 |
| 16385 = 2^14 + 1 | 7.30 | 62.1 | 194 / 7.56 | 48 / 9.21 | 26 / 11.71 |
| (11 further q in [2^14, 2^16]) | 7.0–8.5 | 65–100 | means 0.7–14.1 | — | — |

L = 26 gives the same picture (means about 6N, structured means 1.6–16N, max ≤ 81N).
- The GRH large sieve proves the all-a mean is ≲ qN/φ(q)·L. The data say the structured subsets have the same mean. That is exactly H_UHL in mean square, the input missing for UHL⁺.
- The max over all a is ≈ 100N ≪ qN, which also supports the pointwise Montgomery-type size.

## 2. UHL⁺ reduction lemma (PROVED as a reduction; write-up of milestone 1 §4(1)(i))
Let k ≥ K, where K is the uniform congruence-avoidance constant (report.md; three powers suffice for primes ≤ 10^4). Let S_k be the integers < N/2 with s_2 = k, r(n) = Σ_{s∈S_k} Λ(n−s), W = Π_{p≤w} p, Λ_w(n) = (W/φ(W))1_{(n,W)=1}, r_w(n) = Σ_s Λ_w(n−s).
- **Local positivity (PROVED).** For fixed k ≥ K and w, uniformly in n: r_w(n) ≥ c(k,w)|S_k|W/φ(W)(1 − o(1)) with c(k,w) > 0. Proof: the law of s mod W converges to the k-fold convolution of the law of 2^a mod W, and the finite congruence-avoidance theorem gives positive mass on {x : (n−x, W) = 1}.
- **Chebyshev.** #{n ∈ (N/2, N] : r(n) = 0} ≤ #{n : r_w(n) < η} + η^{−2} ∫_0^1 |F_w(θ)|²|G_k(θ)|² dθ, where F_w is the Fourier transform of (Λ − Λ_w)1_{[0,N)} and G_k(θ) = Σ_{s∈S_k} e(sθ) (Parseval).
- **Arcs.** Near a/q with q | W (and |β| small), F_w is small by Siegel–Walfisz. Near a/q with q ∤ W, q ≤ N^{1/2}, write S = μ(q)V(β)/φ(q) + Err.
  - The main-term part costs ≲ N|S_k|² Σ_{q>w} φ(q)^{−1}·avg_a|G_k(a/q)/S_k|² ≲ N|S_k|²/w. This is the classical Gallagher major-arc analysis; it uses avg_a|G_k(a/q)|² ≈ |S_k|²/q + |S_k|.
  - The Err part: ∫|Err|²|G_k|².
- **Conclusion.** Density 1 for P + S_k at fixed k ≥ K follows from
  **H_UHL (weighted mean square):** ∫_0^1 |Err(θ)|²|G_k(θ)|² dθ ≪ N(log N)^A ∫_0^1 |G_k|² = N(log N)^A|S_k|,
  because |S_k| ≍ (log N)^k/k! ≫ (log N)^{A}/(εc²) once k > A. Under GRH alone the left side is only ≤ N^{3/2+o(1)}|S_k| (pointwise √(qN)), or the class-Hölder analogue of A‴, which still fails at q ≍ N^{1/2}.
  - H_UHL follows from GRH + linear independence of zeros (random phases of ψ(N,χ) across χ mod q). It is not known to follow from GRH alone.
  - The table in §1 is the numerical test of its unweighted, thresholded form.

## 3. The ℓ¹ wall in F_2[t] and Z (`ff/*.py`)
Notation: w is the tilt (bit 1 with weight 2q, bit 0 with weight 2(1−q)) on the non-top bits of the product; ε = 1 − 2q; s(q) = log2(2(q²+(1−q)²)) = log2(1+ε²). In F_2[t], products are carry-less, Walsh coefficients are ŵ(S) = ε^{|S|}, and χ_S(gh) = (−1)^{g^T H_S h} with H_S Hankel.

### 3a. Worst-case coefficients: ℓ¹ is nearly sharp (`hankel.py`, full spaces dg = dh = 9, 18 coefficients)
Each column is log2(‖M‖_op/√(#g#h))/L′, with M = w(gh) − mean. A positive value means a Type II bound worse than trivial.
| q | actual | random-matrix prediction | Hankel ℓ¹ bound Σ_S ε^{\|S\|}2^{−rank(H_S)/2} |
|---|---|---|---|
| 0.40 | +0.013 | −0.150 | +0.074 |
| 0.35 | +0.118 | −0.052 | +0.167 |
| 0.30 | +0.223 | +0.048 | +0.259 |
| 0.2368 | +0.347 | +0.170 | +0.375 |
The actual operator norm sits within 0.03–0.06 per coefficient of the ℓ¹ bound, far above the random-matrix value. Restricting to g, h of exact degree with constant term 1 (`spectral.py`) removes most of it (at q = 0.2368: +0.12 vs random +0.004 at d = 10). The remaining excess is a few structured singular values: an outlier for F_2[t], low/top-bit structure for Z (`spectral_gap.py`). With the tilt on middle bits only (`spectral_mid.py`), the top singular values match the random-matrix value within 0.2–0.9 bits.

### 3b. Arithmetic coefficients: random-model cancellation beyond the wall (`typeII_scaling.py`)
rel = |Σ a b (w − mean)| / (Σ|a| Σ|b|) / mean; "random" = 2^{nb·s/2}/√(Σ|a|Σ|b|); "ℓ¹" = 2^{nb·r*}/√(Σ|a|Σ|b|).
| d (both factors of degree / bit length d) | system | q | rel | random model | ℓ¹ prediction |
|---|---|---|---|---|---|
| 12 | F_2[t] irreducible × μ | 0.2368 | 3.0e−3 | 3.4e−2 | 25 |
| 13 | F_2[t] | 0.2368 | 5.0e−2 | 2.3e−2 | 31 |
| 14 | F_2[t] | 0.2368 | 1.9e−2 | 1.5e−2 | 37 |
| 12 | Z prime × μ | 0.2368 | 2.1e−2 | 2.3e−2 | 19 |
| 13 | Z | 0.2368 | 1.3e−2 | 1.5e−2 | 25 |
| 14 | Z | 0.2368 | 6.2e−3 | 1.0e−2 | 31 |
| 14 | Z | 0.30 | 4.5e−3 | 3.1e−3 | 5.1 |
| 14 | Z | 0.40 | 1.6e−3 | 7.8e−4 | 0.22 |
- The errors track the random model within about 2× and decrease with d at about its rate.
- The ℓ¹ prediction exceeds 1 for every q ≤ 0.35.
- The irreducible × irreducible sums (no oscillation) also need local main-term corrections (constant term 1; odd weight from f(1) = 1). These are singular-series effects, not Type II failures.

## 4. Consequences and next pieces
- **(2) is now precise.** Needed: a Type II bound Σ_{m∼M,n∼N} a_m b_n (w_q(mn) − main) ≪ (MN)^{1−δ}E[w] for N ∈ [X^{0.353}, X^{0.647}] and q < 0.2368, for coefficient sequences that are flat: ℓ^∞ ≲ ℓ²/√(#rows)·X^{o(1)}, or supported away from low-weight multipliers.
  - Worst-case |a|, |b| ≤ 1 is false in F_2[t] (3a), so flatness must enter.
  - Vaughan/Heath-Brown coefficients are flat (divisor-bounded, spread mass), so a restricted bound suffices for the sieve.
- **F_2[t] first proof attempt (next piece, started).** In F_2[t] after one Cauchy–Schwarz, the off-diagonal is an exact weight enumerator: E_g[w(gh)w(gh′)] = Σ_{c ∈ V_{h,h′}^⊥} ε^{wt(c)} over the dual of the code V = {(gh, gh′)}. With g restricted to a non-subspace (exact degree, rough), signs appear.
  - Plan: bound the restricted enumerator with Weil-type bounds for the code {(gh, gh′)} (a quasi-cyclic code) at the tilted weight, using the flatness of b to discard degenerate (h, h′).
  - F_q[t] restricted-coefficient literature: Porritt 1711.06243; Arévalo–Lalín 2609.25367 (restricted digits in base b(T); asymptotic formula under Fourier-parameter conditions on the digit set). Both are Fourier/ℓ¹ based. So this is new ground there too.
- **(1).** H_UHL is now the single named input. Next: test its weighted form ∫|Err|²|G_k|² directly at L = 28–30, k = 2, 3. This is a finer test than the thresholded sets; it needs the continuous β-integral, done by evaluating at h/N for a sample of arcs.
- **Status of the coordinator's split.** (2b), the unconditional Maynard transfer, is on hold per instruction. Cost estimate kept: 40–60 pages; 3 agents × 1 week; window about [0.40, 0.60].
