# Referee verdicts: F1 phase-4 milestone 1 (an internal note, latest version with P4.4–P4.5), 14 Dec 2026

**Summary.** The conclusion "thin-sequence methods give nothing beyond Theorem 4" stands. The barrier proofs (P4.3, P4.5) have a real but fixable gap: the base model (Cramér with local factors at primes ≤ z, z → ∞ slowly) does NOT satisfy inputs (I1), (I2), (I4) at the stated precision. They can be repaired with masked actual primes plus an unconditional local lower bound. Two constants are mis-derived from A02 (5); the conclusions survive.

## P4.1
**(M1) thin-set saving: SOUND conclusion; FALSE intermediate claim.**
- The claim "|U(j/2^m)| ≥ L − m for α = j/2^m" is false for general odd j. In general only |U| ≥ L − 2m + 2 holds, which is ≤ 0 at 2^m ≈ X^{1/2}.
- Counterexample (own code, L = 60, m = 30 and m = 40): for j with alternating bits, |U(j/2^m)| = 17.5, which is below L − m = 30 and below L − m = 20 respectively.
- Fix, which is stronger: take j = 1. Then U(1/2^m) = (L − m + 1) + Σ_{b<m} e(2^{−b}), so |U| ≥ L − O(1); numerically 56.66 at L = 60.
- For 2^m in [X^{1/2}, X^{3/4+δ}), the point 1/2^m lies on the minor arcs: its distance to every a/q with q ≤ Q exceeds Q/(qX).
- So sup_m |G| ≥ (1 − O(1/L))^k N. Since ∫_m |T|² ≍ X log X, (M1) fails by a factor log X, as claimed.
- Second example: 1/(2^m − 1) gives |U| ≥ L(1 − 6/m) − 2m, not 1 − O(km/L). It is a minor-arc point only if 2^m − 1 > Q.

**(M2) Fourier sparsity: SOUND.**
- Requirement: sup_m |T| = o(√(XN)) = o(√X (log X)^{k/2}).
- Known: X^{4/5} unconditionally, X^{3/4+δ} under GRH. Both fall short by a power of X.
- Notation clash: "#{s(a) = s(a')} ≤ C_k·N" uses C_k for a multiplicity constant, but C_k = 1 + Δ_k elsewhere.

**Layer-cake / Hölder ("nothing better"): not proved here; heuristic.** F1 T2 gives the critical scale, but "Hölder interpolations do not help" is asserted without proof. The negative claim is really carried by the P4.3 barrier.

**Kawada–Wooley convolution |E_k| ≤ (1/L + η_k)|E_{k−1}|: SOUND.**
- n ∈ E_k implies n − 2^a ∈ E_{k−1} (odd, a ≥ 1). Cauchy–Schwarz and the identity ∫|K_{E_k}|²|U|² = L|E_k|(1 + Lη_k) check.
- Small fix: E_{k−1} must be counted on (3X/4, 2X], not (X, 2X].
- "η_k ≥ e^{−2D}/2 in masked models": see P4.5(ii). The correct constant is about e^{−D(k+2)}, still positive.

## P4.2: SOUND
- This is Theorem 4 with C_k = 1 + Δ_k, and (√(1+Δ) + √(v/2))^{−2} = 1/(1+Δ) − O(√v_k) holds.
- Own recomputation of the covered fractions: 0.7201 (k=10), 0.9197 (15), 0.9792 (20), 0.9942 (25), 0.9978 (30). Matches F1.
- The weighted Cauchy–Schwarz "sharpening" (covered ≥ P(D_∞ ≥ 2ε) − O_ε(√v_k)) is a sketch. It needs R_Q/(2N D_z) → 1 in mean square on {D_z ≥ ε}. It is not used for any claim.

## P4.3 barrier: GAP (fixable); the base model fails the inputs
**The gap.** "Cramér model with local factors at primes ≤ z (z → ∞ slowly) satisfies (I1)–(I4) a.s. with errors √X(log X)^{O(1)}" is false at the stated precision.
- For a prime q in (z, Q], the actual primes have major-arc main term μ(q)v(β)/φ(q) of size about X/q ≥ X^{3/4+δ}. The model has none.
- So |S_model − S_Q| ≳ X/q at a/q, violating (I1) and (I2).
- Likewise in progressions mod such q, the model puts mass about X/q on the class 0 mod q, violating (I4).
- Raising z to Q gives sieve-rough-number weights. Their minor-arc sums are as hard to control as those of primes, so that does not help either.

**Fix (both parts go through).** Use the actual primes, masked as in A02, as the base. Under GRH they satisfy (I1), (I2), (I4) at X^{3/4+δ}, and masking moves these by at most X^{1/2+α₀/2+o(1)}. (I3) is inherited from A02's unconditional factor-4 sieve, with constant (1+η)².
- **(a)** follows from A02 (3); this is F1's own T3(2) argument.
- **(b)** needs a baseline second moment, which is now available unconditionally: Σ(R − R_z)² ≥ 0 together with Siegel–Walfisz mod P_z gives ΣR² ≥ X·Σ_{a,a'} 𝔖_z(s−s')(1 − o(1)) = (1 + Δ_k − o(1))(ΣR)²/(X/2), with z → ∞ slowly and Var D_z ↑ Δ_k.
- The mask boost then adds c′_k:
  - E[b(m)b(m+h)] = exp(μ_k|B_r ∩ (B_r − h)|/|B_r|) for same-band pairs. This computation is correct: (1 − t_k) = e^{−μ_k/B} and C(m) ∩ C(m+h) = B_r ∩ (B_r − h).
  - |B_r ∩ (B_r − h)| ≥ |B_{r−2k}| ≥ e^{−2Dk}|B_r| by A02 (5) with j = 2k. Correct.
  - At most one band boundary meets [3X/4, 2X], so the band-edge fraction is ≥ 4/5. Correct.
  - All other pairs have E[bb′] ≥ 1 by the Harris–FKG inequality.
- **Still to write:**
  - A concentration bound (martingale) for the quadratic statistic ΣR_b² under the mask randomness. A02 controls only linear statistics.
  - Restricting the baseline lower bound to n away from band edges (Siegel–Walfisz on subintervals). Routine.
- With these, the barrier holds: no unweighted second-moment argument from (I1)–(I5) reaches 1/(1+Δ_k) − o_X(1), and none reaches density 1.

## P4.4: Δ_k equality CONFIRMED
- G2's Δ_K = Σ_{e>1} φ(e)^{−2} Σ_{(ξ,e)=1} |φ_e(ξ)|^{2K}. For squarefree e, supp ξ = e is equivalent to ξ being a unit mod e.
- A02's C_K − 1 has exactly the same terms, with U_∞ = φ_e.
- Both equal E D_∞² − 1 via 𝔖(h)/2 = ∏_{p>2}(1 − ν_p/p)/(1 − 1/p)² (checked). This holds for the Haar exponent law, with D = 0 excluded at finite L (A02 §2).
- Numbers consistent: A02's certified C_3, C_4, C_5 ≤ 1.0278195, 1.0071502, 1.0031313 against G2's lower bounds 0.0125, 0.0030, 0.00075. My own crude sum over q ≤ 1500 gives C_5 − 1 ≈ 0.00077 and C_10 − 1 ≈ 1.0·10^{−6}. This supports "the large-k floor would drop to about 10^{−6}".
- The q = 3 term is 4^{−K}/2. Correct.

## P4.5 residue-inverse barrier: SOUND in substance; two constants and one scope point to fix
**(i) Residue equidistribution: SOUND for the ball part.**
- For n in a band, P(n in some inner ball) = 1 − (1 − t)^{|B_{r−k}|} is constant in n (translation invariance in Z/N). So expected counts are proportional in every residue class.
- The martingale needs only M_c ≤ B, and Σ_c M_c = B·|class|. This also works mod 2^j, where balls do concentrate on residues (N is a power of 2). Variance ≤ μB|class| gives discrepancy ≪ √(BX/q) + B per class, i.e. ≪ X^{3/4+α₀/2} summed over q ≤ X^{1/2}. The relative error ≤ X^{α₀/2 − 1/4} is small for α₀ < 1/2.
- Scope: with masked actual primes as base (needed, see P4.3), E_k also contains the actual primes' own exceptions, whose structure is unknown.
  - If those have density 0, (i) holds.
  - If not, density 1 is false at budget k, and the barrier is moot.
- Either way the stated conclusion holds, but the write-up should split these two cases.

**(ii) η_k ≥ (4/5)e^{−2D}: wrong constant; FIXABLE.**
- A02 (5) compares only to B_r: |B_{r−j}| ≥ e^{−Dj}|B_r|. It gives |B_{r−k−2}|/|B_{r−k}| ≥ e^{−D(k+2)}, not e^{−2D}.
- A02's exceptions are proved only on the top interval I = [N − N/2^{k+2}, N) of each band, not on the whole band. So the 4/5 band-edge factor must be replaced by the fraction of pairs (n, n + 2^b − 2^a) staying inside I. That fraction is ≥ (1 − O(k/L))(1 − 2^{−4}): restrict to b, a ≤ L − k − 6.
- Corrected bound: η_k ≥ c·e^{−D(k+2)} > 0. That still suffices.

**(iii) The inputs hold:** only once P4.3's base is fixed.

**GRH Hamming-ball remark: SOUND at sketch level; one overstatement.**
- The transform ((1 + 2Re U)/(2L+1))^r is correct.
- For r ≥ C log log X with e^{−1/(2C)} ≥ 0.75, i.e. C ≥ 1/(2 ln(4/3)) ≈ 1.74, the level set has measure ≤ 2^{−0.517L}, so ∫|T|²|F|² = o(X) under GRH, provided the low threshold is (log X)^{−1/2}/ω with ω → ∞, not exactly (log X)^{−1/2}.
- It also needs the local main term to be ≫ 1 for almost all n, which follows from the variance of the signed-ball local densities tending to 0. Plausible, and consistent with A02's unconditional O(log log X) budget.
- Overstatement: "the missing input is exactly 'almost all n − S_k contain a prime'; equivalently the coefficient-1 pair-correlation average" is too strong. UHL⁺_avg plus P(D_∞ = 0) = 0 is sufficient for density 1, not equivalent to it (only ⇐ is proved, as in F1 T1).

## Overall
- Thin-sequence (Perelli / Brüdern–Kawada–Wooley / Kawada–Wooley) machinery gives exactly F1 Theorem 4 at fixed k under GRH. Nothing beyond it.
- This is right in substance, and the barrier is valid once the base model is replaced (masked actual primes plus the unconditional local lower bound) and the quadratic concentration is written.
- Own code: |U(j/2^m)| counterexample, Theorem 4 value table, cross-check of Δ_k against A02/G2 numerics.
