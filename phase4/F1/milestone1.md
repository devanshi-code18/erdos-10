# Erdős #10 phase 4, target: density 1 for P + S_k at fixed k, via the thin-sequence method (final, v2)

Labels: PROVED (hand proof), CHECKED, HEURISTIC, HYPOTHESIS. "GRH" means GRH for Dirichlet L-functions, which the coordinator reports is a theorem.
This version applies referee phase4-F1 (an internal note). P4.2 and P4.4 were SOUND and are unchanged. P4.1 and P4.5 carry the referee's corrections. P4.3 is rebuilt on masked actual primes.

**Notation.** As in the F1 v4 report (an internal note):
- odd n ∈ (X, 2X], L = ⌊log₂(X/(4k))⌋, N = L^k;
- R(n) = Σ_{a∈[1,L]^k} Λ(n − s(a)), U(α) = Σ_{a≤L} e(2^a α), G = Ū^k;
- T = S − S_Q, the prime exponential sum minus the major-arc model;
- Λ_z and R_z are the z-sieved local model, and Δ_k = C_k − 1 = Var D_∞^{(k)}. This is G2's Δ_K (P4.4).

## Answer in brief
- The thin-sequence method proves, for S_k at fixed k, exactly F1 Theorem 4 (GRH): covered fraction of odd n ≥ (√(1+Δ_k) + √(v_k/2))^{−2}, with v_k = 11.22·0.75^{2k−2}. That is 1 − Δ_k/(1+Δ_k) − O(0.75^k).
- It does NOT prove density 1 at any fixed k.
- It does NOT prove 1 − Δ_k/(1+Δ_k) − o_X(1) unless UHL⁺_avg is added.
- Both negative statements are barriers (P4.3): masked actual primes satisfy every input of the method, at the precision it uses, and the conclusions fail for them.

## P4.1 The method, transcribed for S_k — PROVED (bookkeeping), with one HEURISTIC remark
Perelli, Brüdern–Kawada–Wooley and Kawada–Wooley control an exceptional set through one of two devices.

**(A) Mean square.** Σ_n |R − R*|² ≤ ∫|T|²|G|². The major arcs give the main term. The minor arcs are bounded by:
- (M1) sup_m|G|²·∫|T|², the thin-set saving;
- (M2) sup_m|T|²·∫|G|², Fourier sparsity, with ∫|G|² ≤ C_k·N;
- or the level-set combination of F1 T2.

**(B) Exceptional-set convolution (Kawada–Wooley)**, via ∫ S·G·K̄_E with K_E = Σ_{n∈E} e(nα).

**What (M1) gives: nothing at fixed k.** Take α = 1/2^m with 2^m ∈ [X^{1/2}, X^{3/4}). This is a minor-arc point (q = 2^m > X^{1/4}, and more than any polylog Q₀).
- U(1/2^m) = (L − m + 1) + Σ_{a<m} e(2^{a−m}), and Σ_{a<m} |1 − e(2^{a−m})| ≤ 2π·Σ_{j≥1} 2^{−j} = 2π.
- So |U(1/2^m)| ≥ L − 2π − O(1) and |G| ≥ N(1 − O(k/L)).
- Hence (M1) cannot give better than (1 − o(1))N²·∫|T|² ≍ N²·X log X, against the target o(XN²).
- This is Gallagher's mechanism. It works only at k ≍ log log X, which is A02's E_k ≪ X·e^{−k/200}.
- (Referee correction: the earlier claim |U(j/2^m)| ≥ L − m for general j is false.)

**What (M2) gives.** It needs sup_m|T| = o(√X·(log X)^{k/2}). The best known bounds are X^{4/5+o(1)} (Vaughan) and X^{3/4+o(1)} under GRH with Q = X^{1/4−δ} (F1 T3(1)). Both fall short by a power of X.

**Level-set combination.** F1 T2 gives the exact optimum of (M1)/(M2) over level sets of |U|. Under GRH, the optimum is (M2) on {|U| ≥ 0.75L}, of measure ≤ 2^{−0.517L} (CHECKED, two codes). On the rest one uses (M1) as (0.75L)^{2k−2}·∫|T|²|U|², with the factor-4 sieve. This is exactly F1 Theorem 4.
- HEURISTIC: Hölder interpolations ∫|T|^{2θ}|U|^{…} do not beat this. Each seems to need either a pointwise power saving for T or a log saving for G at matching exponents. Not proved.

**What (B) gives — PROVED.** Since E_k ⊆ {n : n − 2^a ∈ E_{k−1} for all a}, Cauchy–Schwarz gives
|E_k| ≤ (1/L + η_k)·|E_{k−1}|, with η_k := (L²|E_k|)^{−1}·Σ_{a≠b} #{n, n' ∈ E_k : n − n' = 2^a − 2^b}.
A gain needs η_k → 0. P4.5 shows that the inputs do not force it.

## P4.2 What holds — PROVED, using GRH (refereed SOUND)
This is F1 Theorem 4 written with Δ_k. For every k ≥ 10:
liminf_X #{odd n ∈ (X,2X] : n = p + (≤ k powers of 2)}/(X/2) ≥ (√(1+Δ_k) + √(v_k/2))^{−2},
with v_k = 0.75^{2k−2}·(3.75·c_R + 0.65), c_R ≤ 2.818, and Δ_k ≤ 0.0011 (A02's C_10 certificate). Values: 0.720 (k=10), 0.920 (k=15), 0.979 (k=20), 0.9942 (k=25), 0.9978 (k=30). For all n at total budget k, average with budget k − 1.

## P4.3 Barrier: no density 1, and no 1/(1+Δ_k) − o_X(1) via the second moment — PROVED
**Inputs, at the precision the method uses:**
- (I1) Major-arc asymptotics for S(a/q+β), q ≤ X^{1/4−δ}, error ≤ X^{3/4+δ}.
- (I2) sup_α|S − S_Q| ≤ X^{3/4+δ}.
- (I3) Σ_m Λ(m)Λ(m+h) ≤ (4+o(1))𝔖(h)X, uniformly in h, also inside progressions mod P_z.
- (I4) Distribution in progressions mod q ≤ X^{1/4−δ}, error ≤ X^{3/4+δ}.
- (I5) Thin-set mean values ∫|U|^{2j} ≤ C_j·L^j.

**Models: masked actual primes.**
- Start from Λ itself. Under GRH, (I1), (I2) and (I4) hold (F1 T3(1)). (I3) holds unconditionally (A02 SMALL_K (3)). (I5) does not involve the primes.
- Mask as in A02 MASKING.md §1–4, with a fixed α₀ < 1/2 and every μ_k scaled by ω ∈ (0, 1], so the weights b satisfy 1 ≤ b ≤ e^{ω/2} =: 1 + η.
- By A02 (1) and (2), the masking moves every additive and character sum by ≤ X^{1/2+α₀/2+o(1)} ≤ X^{3/4}, and the progression discrepancy summed over q ≤ X^{1/2} by ≪ X^{3/4+ξ}. So the weighted primes bΛ satisfy (I1), (I2) and (I4) at the stated precision. They satisfy (I3) with the constant (4+o(1))(1+η)².
- Every Cauchy–Schwarz or Hölder conclusion depends continuously on the constants, so η → 0 costs nothing.
- (Referee: the earlier Cramér base with local factors only up to z fails (I1), (I2) and (I4), because primes q ∈ (z, Q] have main terms ≍ X/q.)

**(a) No density 1.** For every fixed k, liminf E_k^{bΛ}(X)/X ≥ c(k, ξ, ω) > 0, by A02 (3). The exceptions are forced by deletion, whatever the actual pair correlations are.

**(b) No sharp second moment.**
- **Unconditional baseline.** Let w be Λ or bΛ, on any interval J of length ≍ X. Put R_w(n) = Σ_a w(n − s(a)). Siegel–Walfisz mod P_z holds for Λ, and for bΛ via A02 (2). So
Σ_J R_w R_z = Σ_J R_z² + o(XN²) = X·Σ_{a,a'} 𝔖_z(s−s')·|J|/X + o(XN²).
From Σ_J (R_w − R_z)² ≥ 0:
Σ_J R_w² ≥ Σ_J R_z² − o(XN²) = (1 + Δ_k^{(z)} − o(1))·(Σ_J R_w)²/(|J|/2).
Here Δ_k^{(z)} = E D_z² − 1 increases to Δ_k as z → ∞, since D_z is an L²-bounded martingale. Let z → ∞ slowly to get Σ_J R_w² ≥ (1 + Δ_k − o(1))(Σ_J R_w)²/(|J|/2).
- **Pair excess from masking.** Let C(m) be the centres of mask k whose radius-r ball contains m. Centres are independent, so
E_ω[b(m)b(m')] = ∏_{masks} (1 − t)^{−|C(m)∩C(m')|} ≥ 1 for all m ≠ m'.
For mask k it is ≥ exp(μ_k·|B_r ∩ (B_r + h)|/|B_r|) when m, m' lie in a common band and h = m' − m ∈ S_k − S_k ⊆ B_{2k}. Then B_{r−2k} + h ⊆ B_r, so with A02 (5) the ratio is ≥ 1 + μ_k·e^{−2Dk}, where μ_k = ω·2^{−k−1}.
- **A good interval.** Band boundaries of mask k are a factor 2^{k+3} apart, so at most one boundary β lies in [3X/4, 2X]. The n ∈ (X,2X] with β ∈ [n − X/4, n] form one interval of length X/4. So there is an interval J ⊆ (X,2X] with |J| ≥ 3X/8 on which every n − s(a) lies in a single band.
- **Expectation on J.** Using the baseline for Λ on J, and the diagonal O(N·X log X) = o(XN²):
E_ω Σ_{n∈J} R_b(n)² ≥ (1 + μ_k e^{−2Dk})·Σ_J Σ_{s≠s'} Λ(n−s)Λ(n−s') + Σ_J Σ_{s=s'} Λ² ≥ (1 + μ_k e^{−2Dk})(1 + Δ_k − o(1))·(Σ_J R)²/(|J|/2) − o(XN²).
- **Concentration of Σ_J R_b².** Treat all centre decisions in all active masks (O(log log X) of them) as a martingale.
  - One decision changes b on at most B ≤ X^{α₀+o(1)} points, by at most e^{1/2}. This affects R_b(n) for at most B·N values of n, each by at most e^{1/2}·N·log(2X), while R_b(n) ≤ e^{1/2}·N·log(2X).
  - So each increment of Σ_J R_b² is bounded by D₀ := 3e·B·N³·log²(2X).
  - The predictable variance is ≤ Σ_centres t·D₀² ≤ (8X/B)·D₀² ≪ X·B·N⁶·log⁴X.
  - Bernstein's martingale inequality with u = XN²/log X has exponent ≫ min(X/(B·N²·log⁶X), X/(B·N·log³X)) ≥ X^{1−α₀−o(1)}.
  - Summing over integer X and applying Borel–Cantelli: almost surely, Σ_J R_b² ≥ E_ω Σ_J R_b² − o(XN²) and Σ_J R_b = (1+o(1))·Σ_J R for all large X.
- **Assembly.** On (X,2X] \ J (at most two intervals), apply the baseline for bΛ, then Cauchy–Schwarz across the pieces. Since Σ_J R_b ≈ |J|N:
Σ_{(X,2X]} R_b² ≥ (1 + Δ_k − o(1))·(1 + μ_k e^{−2Dk}|J|/X)·(Σ R_b)²/(X/2).
That is, c'_k ≥ (3/8)·ω·2^{−k−1}·e^{−2Dk} > 0.
- **Conclusion.** Any bound on ΣR² derived from (I1)–(I5) that is stable under (1+η)-perturbation also holds for bΛ. So it is ≥ (1 + Δ_k + c'_k)(ΣR)²/(X/2), and Cauchy–Schwarz cannot reach covered ≥ 1/(1+Δ_k) − o_X(1). UHL⁺_avg (F1 Theorem 1) would reach it, and (I1)–(I5) do not imply UHL⁺_avg.

**Scope.** This is a barrier for the method class, not a statement about the actual primes.

## P4.4 Δ_k matches G2 Theorem V — PROVED (refereed SOUND)
- G2 defines Δ_K = Var D_∞ = Σ_{e>1} φ(e)^{−2}·Σ_{(ξ,e)=1} |φ_e(ξ)|^{2K}. This is exactly A02's C_K − 1, i.e. my Δ_k.
- The records are consistent: Δ_3 ∈ [0.0125, 0.0278], Δ_4 ∈ [0.0030, 0.00715], Δ_5 ∈ [0.00075, 0.00313].
- A02's C_10 ≤ 1.0011 is loose (Δ_8 ≈ 10^{−5}). A rigorous large-k upper bound for Δ_k would lower Theorem 4's large-k floor from 0.0011 to about 10^{−6}.

## P4.5 Inverse theorems over concentrated moduli do not give η_k → 0 — PROVED barrier
- G1's cluster lemma and the structured/unstructured split concern the local law φ_e, residues modulo e | 2^T − 1. They feed pointwise positivity of the local model. η_k concerns 2-adic differences inside the prime-generated set E_k.
- **Case split.**
  - If the actual E_k has positive upper density, density 1 already fails for the primes at that k, and there is nothing to prove.
  - Otherwise, work in the masked model bΛ of P4.3, mask of index k, radius r = c₀L, at a scale N = N_{k,j} ∈ [X/2^{k+3}, X]. Exceptions are forced only in the top interval I = [N − N/2^{k+2}, N).
- Put M := ∪_c (c + B_{r−k}) ∩ I ⊆ E_k and M₂ := ∪_c (c + B_{r−k−2}) ∩ I, with c over the chosen centres.
  - (i) **M is unstructured with respect to every modulus ≤ X^{1/2}.** Centres are uniform, so M is equidistributed in expectation modulo every odd q and every 2^j. The martingale bound of A02 (6), with U a residue class, gives discrepancy ≪ X^{3/4+ξ} summed over q ≤ X^{1/2}.
  - (ii) **Many points of M have all their neighbours in M.** For n ∈ M₂, every n − 2^a + 2^b lies in c + B_{r−k}, and in I except for a ≤ 1/5 fraction of pairs (a, b) (band edge). By A02 (5), E|M₂| ≥ (|I|/2)·μ_k·|B_{r−k−2}|/|B_r| ≥ (|I|/2)·μ_k·e^{−D(k+2)}. Concentration holds as in P4.3.
  - Hence #{n, n' ∈ E_k : n − n' = 2^a − 2^b, a ≠ b} ≥ (4/5)·L²·|M₂|. Since |E_k ∩ (X,2X]| ≤ X:
η_k ≥ c·e^{−D(k+2)}, with c = c(k, ω) ≥ (1/5)·ω·2^{−3k−7} > 0.
  Relative to M itself, η(M) ≥ (2/5)·e^{−2D}·(1 − o(1)).
- So no inverse theorem of the form "unstructured modulo all q ≤ X^{1/2} ⇒ η small" holds for sets satisfying (I1)–(I5). The masking structure is Hamming balls at full 2-adic precision, invisible to every modulus below X^{1/2}.

**Remark on Hamming balls (PROVED, using GRH; same proof as F1 T2 and Theorem 4).**
- Weight signed Hamming balls of radius r by ordered r-tuples from {0, ±2^a}; the transform is ((1 + 2Re U(α))/(2L+1))^r.
- For r ≥ C·log log X, primes are equidistributed in almost all such balls. The level set where the transform exceeds (log X)^{−1/2}·(its maximum) has measure ≤ X^{−1/2−ε}, and GRH gives sup|S − S_Q| ≪ X^{3/4+δ}. This is A02's growing-budget regime.
- For fixed radius k, the neighbourhood n − S_k is the original problem. The missing statement is "almost all fixed-radius neighbourhoods n − S_k contain a prime".
- UHL⁺_avg (F1 Theorem 1) is a sufficient input. It is not claimed to be equivalent.

## Conclusion
- The thin-sequence machinery gives exactly F1 Theorem 4 (GRH): 1 − Δ_k/(1+Δ_k) − O(0.75^k).
- It gives no density 1 and no o_X(1)-sharp density at fixed k. Both are proved barriers via masked actual primes.
- Residue-based inverse theorems do not supply η_k → 0.
- What remains is a prime statement on fixed-radius Hamming neighbourhoods; UHL⁺_avg suffices.
