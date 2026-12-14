# Referee verdict: X3 upper bound (an internal note) and the k = 2..30 addendum ([internal]), 14 Dec 2026

**Overall.** SOUND under Dirichlet GRH. The main inequality limsup_X (B_k − A_k) ≤ 8.14·0.716344^{2k−2} is Pintz–Ruzsa I (Acta Arith. 109, 2003), Lemma 13, transposed to the distinct shift set and to both windows. X3 says so. I checked every step and recomputed both constants. The 1.102% vs 0.9948% discrepancy is not an error: the two numbers use different certified caps on Δ_10. Both are valid; 0.9948% holds provided the new cap is right. All requested table rows and thresholds reproduce.

## (1) Pintz–Ruzsa adaptation: SOUND
Pintz–Ruzsa I inputs, read in the source PDF:
- **§7, Corollary 1:** |G_L(x)| ≤ 0.7163435444776661·L outside a set E with μ(E) = O(N^{−1/2}L^{−100}). Corollary 2 is the unconditional analogue: 0.7894008449792309, μ(E) = O(N^{−3/5}L^{−100}). Their §7 bounds μ{|G| > dL} by e^{(Φ(λ) − λd)L}, using Theorem 2(c): ∫e^{λ|G_L|} has the growth rate of the direction-0 sum S_L = Re G_L.
- **Hardy–Littlewood GRH minor-arc bound** (their §2, Lemma 2). X3 re-derives it in the form P_I(a/q+β) = μ(q)v_I(β)/φ(q) + O(√(qX)(1+X|β|)^{1/2} log²X).
- **The major / minor / exceptional split of Lemma 13.** X3 uses the same split but replaces PR's Chen-type Lemmas 10–11 (C′₂ = 3.9095) with "total minus major", using the uniform factor-4 sieve.

**My numerical check of the PR thresholds** (transfer operator on 2^16 digit windows, direction 0 is the worst direction, as PR's Theorem 2(c) asserts; I checked other directions):
- Rate at d = 0.7163435444776661: 0.50000 bits (optimal t ≈ 0.9).
- Rate at d = 0.7894008449792309: 0.59999 bits.
- At t = 0.9 the operator pressure is Φ = 0.2981388. PR's rigorous bound (4.2) at L = 22 gives 0.30213, consistent (that bound converges like O(1/L)).
- X3's ρ = 0.716344 exceeds PR's constant, and the set {Z > ρ} shrinks as ρ grows, so Corollary 1 applies.

**Steps checked:**
- **Distinct versus ordered shifts.** V_k/M = (U/L)^k + O_k(1/L) uniformly: repeated positions, top-bit cutoff and lower popcounts each cost O(L^{k−1}). The transfer costs o(X) via ‖P(V/M − (U/L)^k)‖₂ ≪ L^{−1}(X log X)^{1/2} and ‖P(U/L)^k‖₂ = O(√X).
  - The diagonal is the M terms s = t, normalized log X/M → d_k (0 for k ≥ 2). There are no k!-type multiplicities.
  - Collisions: P_X(d) = c_k(d) + O(1/L) (first note, refereed), so the limit is the same A_k = 2(1 + Δ_k).
  - Both windows work: v_I is an interval transform, the completed correlation is (X − |h|)₊, and (X, 2X] is the difference of two prefix GRH estimates.
- **(2) Major arcs, Q = X^{1/3}/log⁴X.**
  - The L² error is Σ_q q²X log⁴X·(Q/q)³/X ≪ Q³ log⁵X = X/log⁷X.
  - Against ‖H‖²_M ≍ X log Q, Cauchy–Schwarz gives o(X).
  - The Ramanujan tails are O(X^ε/Q) uniformly in 0 < |h| < X. The h = 0 term is X·log Q (μ²/φ = 1/n convolved with u, Σu = 1), which gives d_k/3.
- **Minor arcs.**
  - sup_m |P| ≪ X^{3/4}log²X: the main term is ≤ X log log X/Q = X^{2/3+o(1)}, and the GRH error with q ≤ √X is ≤ X^{3/4}.
  - Exceptional band: X^{3/2}log⁴X · X^{−1/2}L^{−100} = o(X).
  - Low band: Z^{2k} ≤ ρ^{2k−2}Z², and seed = total − major ≤ (4A₁ + log 2) − (A₁ + log2/3).
  - The integrand |P|²Z² is nonnegative on disjoint sets, so there is no cross term.

## (2) Constants: SOUND, recomputed
- **8.14.** A₁ = 2C₂Σg(d)/t_d < 2·1.2784421041 = 2.5568842. This is Pintz's Σ < 1.93656, via Tomar; it matches Johnston–Trudgian's R₀C₀ = 1.2784421041 and the project's partial sum 2.5376 for orders ≤ 60.
  - Seed = 3A₁ + (2/3)log 2 = 8.132751 < 8.14.
  - In Johnston–Trudgian's notation, 2C′₂ = (C₁ − 2)R₀C₀ + (1 − θ)log 2 with C₁ = 8 (factor 4) and θ = 1/3 gives the same value.
- **0.716344.** PR Corollary 1, rounded up. Confirmed above.
- **Possible small gains (not errors):**
  - Major arcs to √X·L^{−8} as in PR, so θ = 1/2 and the seed is 7.977.
  - On the prefix, Johnston–Trudgian's C₁ = 6.7814 gives 6.46.

## (3) Density via Cauchy–Schwarz: SOUND
- Over the X/2 odd targets: ΣR = (1+o(1))XM and ΣR² = XM²(B_k + o(1)) for k ≥ 2.
- So covered ≥ 2/B_k ≥ 1/(1 + Δ_k + 4.07ρ^{2k−2}), which is formula (4). Even targets and prime-power-only representations are negligible.

| quantity | value |
|---|---|
| k = 10, A02 cap Δ ≤ 0.0010979 | 1.1016% (report: 1.1017%, rounded up) |
| k = 10, F1 Theorem 4 | 27.99% |
| k = 10, Pintz–Ruzsa's own C′₂ = 3.9095 | 1.063% |
| floor as k → ∞ | Δ_k/(1+Δ_k), same as F1 Theorem 4 |

- Both bounds tend to the same floor. X3's analytic error decays like 4.07·0.5131^{k−1}, against F1's √v_k ≍ 0.75^{k} (first order), because X3 uses an exact Parseval split where F1 used Minkowski.
- **Budget 15, q ≤ 616 (A02 cap):** (B₁₅ + B₁₄)/2 = 0.0016220 (0.0016215 with the exact seed) < 1/616 = 0.0016234. True, with a thin margin.

## Addendum discrepancy: refined cap, not an error
- **The 1.102%** (main report) uses A02's crude cap 1 + Δ_k ≤ 1.0010979 for k ≥ 10.
- **The 0.994845%** (addendum) uses new certified caps: head through q ≤ 32768 plus a large-sieve dyadic tail, e.g. Δ₁₀ ≤ 7.25225·10^{−6}.
- Same analytic term: 4.07ρ^{18} = 0.010041. Both values are valid; the sharper one holds if the new caps hold.

**Tail method, checked in form:**
- Jensen over orbit blocks of length b.
- Doubling permutes the primitive numerators.
- Farey points of order 2u are separated by ≥ 1/(4u²).
- Large sieve: (degree + δ^{−1})‖V_b^k‖², with ‖·‖² = D_k(b)/b^{2k}.
- Representation bound D_r(b) ≤ r!·Cat_{r−1}·b^r: the planar binary carry-forest count dominates the number of multisets.

**Not re-run:** the archive's floating-point head enclosure and the rational tail evaluation. Consistency checks:
- Head lower bound for Δ₁₀ is 1.074·10^{−6}. My own sum over q ≤ 1500 gives 1.0·10^{−6}.
- G2's certified lower bounds sit below every new cap: Δ₃ ≥ 0.0125 ≤ 0.013598; Δ₄ ≥ 0.0030 ≤ 0.003992; Δ₅ ≥ 0.00075 ≤ 0.00197; Δ₆ ≥ 0.00019 ≤ 0.000479; Δ₈ ≥ 1.2·10^{−5} ≤ 4.5·10^{−5}.
- k = 2 is tight: G2's lower bound 0.0538 against the cap 0.05549, which comes from the Khalfalah–Pintz literature value.

**Rows recomputed (own code, addendum caps):**

| k | odd failure | all-integer failure |
|---|---|---|
| 10 | 0.994844% | 1.457904% |
| 15 | 0.035761% | 0.052702% |
| 20 | 0.001288% | 0.001892% |

All match.

**Thresholds, all reproduced:**
- Odd: f₉ = 1.920964% > 1% > f₁₀ = 0.994844%; f₁₃ = 0.135599% > 0.1% > f₁₄ = 0.069642%; f₁₆ = 0.018365% > 0.01% > f₁₇ = 0.009434%.
- All integers: 1.457904% (k = 10) > 1% > 0.753898% (11); 0.102621% (14) > 0.1% > 0.052702% (15); 0.013899% (17) > 0.01% > 0.007142% (18).
- **Dependence on the new caps.** The odd crossings at 10, 14 and 17 need Δ₁₀ < 6.0·10^{−5}, Δ₁₄ < 3.0·10^{−4} and Δ₁₇ < 6.0·10^{−6}. A02's cap meets none of these; the new caps meet all of them by wide margins. So these thresholds are exactly as rigorous as the new tail certificate, and only the tail needs independent re-execution to make them fully refereed.

## (4) One k ⇒ all k: SOUND (under GRH, through (2))
- Take ν_X = X^{−1}|P|²Z²·1_m dα. Its total mass is bounded by the seed, and B_k − A_k = ∫Z^{2k−2}dν_X + o(1) for k ≥ 2.
- If this is o(1) at some k₀ ≥ 2: larger k follow by monotonicity, and 2 ≤ j < k₀ follow by Hölder, E_j ≤ E_{k₀}^{(j−1)/(k₀−1)}ν(T)^{1−(j−1)/(k₀−1)}.
- The supergeometric remark is also correct: limsup E_k ≤ c_k with c_k^{1/k} → 0 gives ν(Z ≥ η) → 0 for every η.

## Notes for the coordinator
- **F1 phase 4.** This supersedes F1's statement that the thin-sequence machinery gives "exactly Theorem 4", at the level of constants. F1's barriers (no density 1, no o_X(1)-sharp bound at fixed k) still stand: X3's bound exceeds A_k by 8.14ρ^{2k−2}.
- **Unconditional corollary, not verified here.** X3 cites Johnston–Trudgian's Lemma 2 (= Pintz–Ruzsa II, Lemma 9) as unconditional with c₁ = 0.7894008; I confirmed numerically that c₁ has rate 0.6. Cauchy–Schwarz applied directly to the ordered-tuple r′_k (no transfer needed) would then give unconditional odd failure ≤ (Δ_k + 3.25·0.7894^{2k−2})/(1 + ...): about 4.4% at k = 10 with the new cap (4.5% with A02's), against the project's unconditional 75% (A02).
  - That rests on the unconditional major-arc asymptotic with P = N^{4/9−ε} (Pintz) and on Pintz–Ruzsa II, neither checked here. It deserves a dedicated referee pass, because it would remove the GRH dependence of the 1–5% figures.
- **Novelty.** The main inequality and its density corollary are essentially Pintz–Ruzsa (2003) applied to this problem. New in the project: the distinct-set, two-window form; the k-equivalence; and the sharper Δ_k caps.
