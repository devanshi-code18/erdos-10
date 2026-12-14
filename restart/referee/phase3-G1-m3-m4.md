# Referee verdicts: G1 milestone 4 ([internal]) and milestone 3 ([internal])

Independent hostile referee, 2026-12-13.

**Summary:**
- (1) Lemma WF: SOUND. Consequence: GAP (exponent bookkeeping, fixable).
- (2) Lemma M: SOUND.
- (3) Revised items: SOUND, one wording fix.
- (4) LHL_k reduction: GAP. Sparse-dependency lemma: SOUND as a bound, GAP in its use.
- Nothing FALSE.

## (1) Lemma WF

**The lemma is SOUND.** Take α ≡ 1 on (D1, 2D1] and β = 1 on the d2's that occur. Then:
- each a in B_T contributes at least 1 to Σαβ A_{d1d2};
- the main term is at most C·|A|·(log 2 + 1/D1)·#supp β / D2 ≤ C·log 4·|A|·#supp β / D2;
- #supp β ≤ Σ_{a: τ(a) ≤ T} τ(a) ≤ |A|·T.

**The consequence ("beyond |A|^{2+o(1)}") has an exponent gap, which is fixable.** Iwaniec's well-factorable remainder is bilinear for any factorization D = M·N, and the prover chooses it (balanced, M = N = √D).
- As written, WF bites only at a factor D2 ≥ |A|²·T·log²X. For balanced factorizations that caps only levels D ≳ |A|^{4+o(1)}.
- Fix (sharpened WF). Let B be the set of a in A with a divisor d1·d2, d1 ∈ (D1, 2D1], d2 ∈ (D2, 2D2]. Pick one such d2(a) for each a in B, and let β be the indicator of {d2(a)}. Then
  Σαβ r_{d1d2} ≥ |B|·(1 − C·log 4·|A| / D2).
  No τ restriction and no |A|² term are needed. I checked this on 200 random sets.
- With the fix, any factorization with max(M, N) ≥ 2C·log 4·|A| forces |B| = o(|A|/log z). Here d1 = 1 is allowed, so B is just "elements with a divisor in (D2, 2D2]". Every factorization has such a factor once D ≥ (2C·log 4)²·|A|². This gives the claimed |A|^{2+o(1)} threshold.

**The Ford heuristic is correctly stated.**
- The proportion of integers ≤ x with a divisor in (y, 2y] is H(x,y,2y)/x ≍ (log y)^{−0.086}·(log log y)^{−3/2}, which is ≫ 1/log z. So the uniform bound is heuristically false on cubes.
- This is heuristic only: Ford is a statement about all integers, not about a polylog family.
- So the m4 line "Status: coefficient-uniform signed-remainder sieves are capped at level (log X)^{O(k)} on cubes" should read: capped unless almost every cube element avoids divisors in a dyadic box (heuristically false, unproven).

**Minor attribution point.**
- Iwaniec's 1980 bilinear form is coefficient-uniform.
- Chen's double sums use the structured variable coming from the weights, so not every Chen-type input is coefficient-uniform.
- The cap covers only the coefficient-uniform inputs.

## (2) Lemma M: SOUND

- The statement is unconditional for every t ≥ 7. Terms with j ≤ t−3 have 2^j/q ≤ 1/7 and lose at most 2π²·Σ4^j/q² ≈ 0.42 in total. The last two terms lose at most 2 each. So Re Σ ≥ t − 4.42.
- Numerically |Σ| ≈ t − 3.3 for t up to 60, and |Σ| ≥ t − 5 throughout 7 ≤ t ≤ 60.
- G1's figures 0.540, 0.618, 0.727, 0.763 (max over unit v, for t = 5, 7, 11, 13) are reproduced.
- |H| = t, and v = 1 is a unit.
- Scope: projections here have size t ≈ log p, which is outside Bourgain's hypothesis |H| ≥ q^ε. The lemma is consistent with Bourgain and says nothing about projections ≥ p^ε; G1 now says so.
- "ω-uniform" is degenerate: the example works whatever ω(q) is, including q prime.

## (3) Revised items from the previous verdicts: SOUND

- **(1) restated:** the ℓ¹ cap now applies only to ℓ¹ routes, plus the WF cap. SOUND, with the exponent fix from item (1) above and "heuristically" added on the status line.
- **(2) restated:** SOUND. The v = 0 slip is fixed, cluster existence is correctly marked OPEN, and the open core is correctly identified: multi-prime upper bounds Pr(e|m) ≤ C^{ω(e)}/e plus size-3 Fourier bounds.
- **(3) restated:** SOUND. The Luby–Velickovic cap now applies only to the generic, size-only route.

## (4) Milestone 3

### LHL_k reduction: GAP

- **Fourier identity: SOUND.** Σ_{s,s'} Σ_m Λ(m)Λ(m+s−s') = ∫|S_Λ|²|F_k|² is standard. The displayed normalization "o(X·L^{2k+1}/L²·…)" is garbled and should be o(X·L^{2k}).
- **"LHL_k gives E_k(X) = o(X) at fixed k": GAP.** The deduction is not written, and the naive version fails.
  - With the global mean, Cauchy–Schwarz gives #{n: R(n) > 0} ≥ X·|S_k|² / Σ_{s≠s'} 𝔖(s−s').
  - But the average singular series over S_k − S_k exceeds 1. Example (k = 2, p = 3): P(3 | s−s') = 3/8 > 1/3, and the average local factor is 33/32. So the naive route gives only a positive proportion of n.
  - Correct route: center R(n) at its local model μ(n). This needs:
    1. LHL_k;
    2. the twisted first moment Σ_n R(n)μ(n) ≈ Σ_n μ(n)², which is standard small-moduli Bombieri–Vinogradov;
    3. for each η > 0, μ(n) ≥ c_η·L^k outside ηX inputs (from the local lower-tail results).
  - Then E_k ≤ ηX + o(X)/c_η², which is o(X). Fixable, but it must be written.
- **Band decomposition: SOUND.**
  - |U| ≤ (log X)^{−a} is harmless when 2ak > 1.
  - meas(B) = exp(−(log X)^{1−2a+o(1)}) is a large-deviation estimate stated without proof; plausible.
- **"Mersenne-modulus equidistribution is NECESSARY for LHL_k": overstated.**
  - A bias of the primes mod a single large q changes the integral by ≪ X·L^{2k}·P(q | s−s')·(bias). That is negligible unless ord_q(2) is small.
  - LHL_k forces equidistribution only on average over such moduli, weighted by P(q | s−s'). Treat this as heuristic.
- **"Not sufficient; the sup-norm route needs |S_Λ| ≤ X^{1/2+o(1)} on B": SOUND** for the sup-norm × Parseval route, since ∫_B |S_Λ|²|F_k|² ≤ sup_B |S_Λ|²·|S_k|.

### Sparse-dependency lemma (§5): the bound is SOUND, its use is a GAP

- **The W bound is SOUND.**
  - Dependence forces p, p' ≡ 1 mod Q_ℓ, with Q_ℓ = ℓ^{v_ℓ(M)+1} > Y.
  - Brun–Titchmarsh gives Σ_{p ≡ 1 (Q)} 1/p ≪ (log log z)/φ(Q).
  - Σ_ℓ φ(Q_ℓ)^{−2} ≪ 1/(Y log Y), so W ≪ (log log E)/log E.
  - The head is exactly realizable: β is uniform mod M, and all head orders divide M.
- **Use in Brun's sieve: GAP.**
  1. Factorization over connected components is exact in the complete residue model (CRT on coprime t's). For the actual tail law, j ∈ [0, E/M), it needs lcm(t_p : p | e) ≤ (E/M)^{1−ε}, which is not addressed. Brun divisors with many primes violate it.
  2. "Components of size ≥ 4 cost ≪ (log z/log Y)·W³" assumes the multi-prime upper bound Pr(e|m) ≤ C^{ω(e)}/e. This is not proved; m4 now names it the open core.
     - The tree sums themselves are fine if bounded by summing over ℓ-labels. For a path the sum is ≪ (log log z)^4·(Y log Y)^{−3} ≲ W³.
     - Bounding by the maximum degree mass instead fails: max_p Σ_{p'∼p} 1/p' can be of order 1 when ω(t_p) ≍ log z/log Y.
  3. Size-≤3 components via a three-prime Bourgain analogue are sketched, not proved.
- The T2 blocker is correctly identified, and the status is correctly OPEN.

## Checks
All in one script on the referee node:
- the sharpened WF inequality on random sets;
- Lemma M for t ≤ 60;
- G1's maximum Fourier values;
- the singular-series bias at k = 2, p = 3.

All finite.
