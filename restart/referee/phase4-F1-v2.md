# Referee check: F1 phase-4 milestone 1, final v2 (an internal note), 14 Dec 2026

Verdict: the fixes are applied correctly. P4.3: SOUND. P4.5: SOUND, provided E_k is read as the exceptional set up to X (not the dyadic block). One leftover side remark is unjustified (point 4); it is not used. Nothing below changes a conclusion.

## P4.3, rebuilt on masked actual primes: SOUND
- **Base.** Λ under GRH meets (I1), (I2), (I4) by F1 T3(1); (I3) is A02's unconditional factor-4 sieve. A02 (1)–(2) move these by at most X^{1/2+α₀/2+o(1)}. For the fixed modulus P_z, the summed discrepancy bound in A02 (2) gives Siegel–Walfisz for bΛ, using E b = 1.
- **Baseline.** Σ_J (R_w − R_z)² ≥ 0 gives Σ_J R_w² ≥ Σ_J R_z² − o(XN²) = (1 + Δ_k^{(z)} − o(1))(Σ_J R_w)²/(|J|/2).
  - Δ_k^{(z)} increases to Δ_k because E D_z² is increasing (martingale) and converges in L².
  - Finite-L averages of 𝔖_z converge to the Haar average for slowly growing z.
- **Pair excess.** E[b(m)b(m')] = ∏(1−t)^{−|C(m)∩C(m')|} ≥ 1.
  - For a common band and h ∈ B_{2k}: C(m)∩C(m') ⊇ m − B_{r−2k}. So the ratio is ≥ exp(μ_k e^{−2Dk}) ≥ 1 + μ_k e^{−2Dk}, by A02 (5) with j = 2k ≤ r. N_{k,j} is a power of 2, so the high powers vanish mod N and S_k − S_k ⊆ B_{2k}.
  - Pairs in different bands have ratio 1. Other masks contribute ratios ≥ 1.
- **Good interval.** Mask-k bands are a factor 2^{k+3} apart, so at most one boundary meets [3X/4, 2X]. Removing the n with that boundary in [n − X/4, n] leaves a piece J with |J| ≥ 3X/8. Correct.
- **Concentration.** Constants are slightly off; the conclusion stands.
  - The increment bound is 2e·B·N³·log²(2X), not 3e (an upper bound, fine).
  - The number of centres times t is ≪ (X log X·log log X)/B, not 8X/B.
  - Both cost only log factors. The Bernstein exponent stays ≥ min(X/(B N² log^{O(1)} X), X/(B N log^{O(1)} X)) ≥ X^{1−α₀−o(1)}, which Borel–Cantelli sums.
  - The linear statistic Σ_J R_b is controlled by A02 (6).
- **Assembly.** Apply the baseline on each piece. With A_i/w_i asymptotically equal, Σ A_i²·(1+c_i)/w_i gives (1+Δ_k)(1 + c|J|/X)(ΣR_b)²/(X/2). Hence c′_k ≥ (3/8)·ω·2^{−k−1}·e^{−2Dk}. SOUND.
- **Logic.** As in A02/F1 T3(2): any bound derived from (I1)–(I5) that is stable under (1+η)-perturbation also applies to bΛ. Acceptable.

## P4.1 fix: SOUND
- |U(1/2^m)| ≥ L − 2π, since Σ_{a<m} |1 − e(2^{a−m})| ≤ 2π.
- 1/2^m is a minor-arc point for X^{1/4} < 2^m < X^{3/4}: its distance to a/q, q ≤ Q, is ≥ 1/(q 2^m) > Q/(qX).
- The Hölder claim is now labelled HEURISTIC. Leftover nit: the C_k in ∫|G|² ≤ C_k·N is a multiplicity constant, not 1 + Δ_k.

## P4.5 revised constants: SOUND, with two clarifications
1. **Range of E_k.** The scale N = N_{k,j} ∈ [X/2^{k+3}, X] puts I = [N − N/2^{k+2}, N) below X, not in (X, 2X]. So E_k must mean the exceptions up to X (or 2X), with |E_k| ≤ X. The Kawada–Wooley relation works equally well for that set. Then:
   - |I| ≥ X·2^{−2k−5};
   - P(n ∈ some radius-(r−k−2) ball) ≥ (1/2)μ_k e^{−D(k+2)};
   - restricting to odd n costs at most another factor 1/2;
   - so η_k ≥ (4/5)·2^{−2k−7}·ω2^{−k−1}·e^{−D(k+2)} ≥ (1/5)·ω·2^{−3k−7}·e^{−D(k+2)}. The stated constant holds with slack, for all large X (consecutive scales differ by 2^{k+3}).
2. **Source of the 1/5 loss.** It comes from the edges of I and from exponent size, not from band edges. Restrict to a, b ≤ log₂|I| − 4. Then n − 2^a + 2^b stays in I except for n within |I|/16 of an end (an expected fraction ≤ 1/8, by uniform centres), and the exponent restriction costs O(k/L). The retained fraction is (7/8)(1 − O(k/L)) ≥ 4/5 for large L. This line should replace "band edge".
3. **(i) Residue equidistribution and the case split:** correctly stated.
4. **Leftover side remark.** "Relative to M itself, η(M) ≥ (2/5)e^{−2D}" still uses |B_{r−k−2}|/|B_{r−k}| ≥ e^{−2D}, which A02 (5) does not give, since it compares only with B_r. Provable: (2/5)e^{−D(k+2)}, via |B_{r−k}| ≤ |B_r|. The remark is not used.
