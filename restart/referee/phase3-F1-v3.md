# Referee verdicts: F1 report v3 (supersedes v2), 13 Dec 2026

**Summary**
- (1) Milestone-1 fixes: T1, T3(1) and T3(2) applied; the T2 fix opens a new GAP (fixable).
- (2) Theorem 4: SOUND. Inputs: GRH, the cited Hardy–Littlewood GRH estimate, A02's factor-4 sieve, and A02's C_h certificate, which I re-ran. All constants reproduced independently.
- (3) Corollary 4a: SOUND, with one numeric slip.

## (1) Milestone-1 fixes
- **T1: applied.** Only "P(D_inf^(k) = 0) = 0 ⇒ density 1" is claimed, and the remark explains why the converse does not follow.
- **T2: GAP (fixable).**
  - Applied correctly: the bound is now "Var ≤". The z < q ≤ Q proof (Ramanujan-sum orthogonality over odd n; error O(N^2 Q^4); |c_q(h)| ≤ Σ_{d|(q,h)} d; split by P+(d) > z or P+(m) > z; Lemma 1) is correct for Q ≤ X^(1/4−δ).
    - Small omission: the pairs s = s' contribute O(N X log Q) = o(X N^2) and should be separated before using Lemma 1.
  - New gap: v3 fixes a single model for T2, T3 and T4, namely Λ_Q with Q = X^(1/4−δ). For that model, hypothesis (i) of Theorem 2(a), sup|S − S_Q| ≤ √X·exp(c L^(1−1/k)), can never hold.
    - At α = a/q0 with odd squarefree q0 in (X^(1/4), X^(1/2−ε)), S has the main term μ(q0)X/φ(q0) ≥ X^(1/2+ε). Under GRH its error is much smaller, and S_Q contributes only O(Q√X).
    - So 2(a) is vacuous for this model, and 2(b) ("sup|S − S_Q| ≥ √X·exp(c (log X)^(1−1/k))") is trivially true. The critical-scale statement loses its content.
  - Fix: in T2 use Q up to about √X·exp(−c L^(1−1/k)) and prove (iii) by the large sieve instead of orthogonality.
    - Σ_n |Σ_{q,b} c_{q,b} e(nb/q)|^2 ≤ (X + Q^2) Σ|c_{q,b}|^2, with c_{q,b} = 2μ(q)φ(q)^(−1) Σ_a e(−s(a)b/q).
    - This gives ‖R_Q − R_z‖^2 ≤ 2X N^2 · 4Σ_{z<q≤Q} φ(q)^(−2) Σ*_b |U(b/q)/L|^(2k) → 0 for Q^2 ≤ X.
    - T3 and T4 can keep Q = X^(1/4−δ). T4 does not use T2(a).
- **T3(1): applied (non-localized, but valid).**
  - S_Q is the all-arcs sum at Q = X^(1/4−δ). The other arcs' tails are ≪ Σ_q (q/φ(q))(q0 + log q) ≪ Q√X, because ‖α − a/q‖ ≥ 1/(2 q q0) for q ≤ Q.
  - For q0 ≤ Q the GRH error is X^(3/4) log^2 X; for q0 > Q the main term is ≤ X/φ(q0) ≤ X^(3/4+δ+o(1)).
  - So sup|S − S_Q| ≪ X^(3/4+δ+o(1)) is correct.
- **T3(2): applied.** The density is now 2^(−k) μ_k c0^(O(k)), and "keeps GRH" is restricted to zero locations. Remaining caveat: the scale-dependent construction is still not written out; the status line cites the referee check instead.

## (2) Theorem 4: SOUND
Claim: for k ≥ 10, the odd-exception density is ≤ 1 − (√C_k + √(v_k/2))^(−2), with v_k = 0.75^(2k−2)·κ, κ ≤ 11.22.

- **Cauchy–Schwarz:** correct.
  - #{odd n : R > 0} ≥ (ΣR)^2/(‖R_Q‖ + ‖R − R_Q‖)^2 (Minkowski).
  - ΣR = N X (1 + o(1)).
  - ‖R_Q‖^2 = X Σ_{a,a'} S_Q(s − s') + O(N^2 Q^4) = 2 C_k X N^2 (1 + o(1)). This uses A02's definition C_h = Σ_q φ(q)^(−2) Σ*_a |U_inf(a/q)|^(2h) and E S(D) → 2 C_h. The diagonal term P(s = s')·log Q → 0.
  - Representations only by prime powers are O(√X L^(k+1)).
  - Algebra: 2/(√(2C_k) + √v_k)^2 = (√C_k + √(v_k/2))^(−2).
- **High part:** correct.
  - ∫_{|U| ≥ 0.75L} |T|^2 |U|^(2k) ≤ N^2 · meas · sup|T|^2.
  - Chernoff (digit-window transfer operator; union over m directions using cos(π/m); Collatz–Wielandt and row-sum norms are rigorous upper bounds on the spectral radius) gives 2^(−0.517 L + O(1)).
  - With sup|T|^2 ≪ X^(3/2+2δ+o(1)) this is o(X N^2) iff δ < (I − 1/2)/2. That holds for δ < 0.0085 (I ≥ 0.517) or δ < 0.017 (I ≥ 0.534).
- **Low part:** correct.
  - ∫_{|U| < 0.75L} ≤ (0.75L)^(2k−2) ∫ |T|^2 |U|^2.
  - ∫ |T|^2 |U|^2 = Σ_{a,b} Σ_m t(m) t(m + 2^a − 2^b).
  - Off-diagonal ≤ |J|(4S − 2S_Q + S_Q) + o(X) ≤ 1.25X (3S(h) + |S − S_Q|(h)) + o(X). Inputs: the factor-4 sieve, GRH cross terms (Q^(3/2)√X log^2 X), and orthogonality (O(Q^4)).
  - Σ_{a≠b} |S − S_Q| = o(L^2), since #{a ≠ b in [1,L] : o | a − b} ≤ L^2/o, so the tail over q > Q → 0.
  - c_R bound: E_{a≠b} 1[q | 2^a − 2^b] ≤ 1/ord_q(2) for every L, so c_R ≤ 2C_2 Σ g(q)/ord_q(2).
  - Diagonal: Σ t^2 = |I'|(log X − log Q + O(1)); I checked ΣΛΛ_Q ≈ ΣΛ_Q^2 ≈ |I'| log Q.
  - κ = 3.75 c_R + 0.65 ≤ 11.22.
- **Minor points (no effect on the result):**
  - The diagonal constant 0.65 needs δ ≤ 0.0002: 1.25(0.75 + δ) ln 2 ≤ 0.65. That is compatible with the high part. With 0.66 instead, κ is still 11.23.
  - A02's sieve (3) is stated for intervals of length Y inside [3Y/4, 2Y]. Here |J| is in [X, 1.25X]; the same linear-sieve proof applies to any interval of length ≍ X in [X/2, 2X], so cite it that way.
  - Unchanged inputs: the cited Hardy–Littlewood GRH estimate with factor (1 + |β|X)^(1/2), and GRH itself.
- **Independent computations (own code):**
  - I(0.75): Chernoff with cellwise maximum of cos (no midpoint slack), Collatz–Wielandt bound: ≥ 0.5217 bits (10-digit window, 16 directions) and ≥ 0.5337 (12-digit, 24 directions). Matches F1's 0.517 / 0.528.
  - c_R (exact rational Möbius over orders): partial sum 1.9219629885 for ord ≤ 60, so c_R ≤ 2.817643. Also 2.7832 for ord ≤ 72 and 2.7574 for ord ≤ 84.
  - Tail bound B(x) ≤ 1.37(2 ln x − 0.9): checked exactly for 60 ≤ x ≤ 3000 (worst margin −0.265, at x = 60). Beyond 3000 it follows from Rosser–Schoenfeld: θ(y) > y(1 − 1/log y), Π p/(p−1) < e^γ log y (1 + 1/(2 log^2 y)). That gives coefficient 1.352 and log y_x ≤ 2 ln x − 0.99.
  - C_h: re-ran A02 check_density.py (exact, q ≤ 16384, 11.8 min): C_5 ≤ 1.0031313 and C_10 ≤ 1.0010979 reproduced. Monotonicity C_k ≤ C_10 holds since |U_inf| ≤ 1. A crude non-certified sum over q ≤ 1500 gives C_10 ≈ 1.000001, so the true values are far smaller.
  - Table recomputed:

| k | 6 | 8 | 10 | 12 | 15 | 20 | 25 | 30 | 31 | 40 |
|---|---|---|---|---|---|---|---|---|---|---|
| bound | 0.5910 | 0.4241 | 0.2799 | 0.1744 | 0.0803 | 0.0208 | 0.0058 | 0.00222 | 0.00194 | 0.00116 |

All match F1's table.

## (3) Corollary 4a: SOUND, one numeric slip
- The logic is correct. Failure density among all n at total budget 31 is ≤ ½(B_31 + B_30), since even n reduce to n − 1 at odd budget 30. So each class mod M has lower density ≥ 1/M − ½(B_31 + B_30), with dyadic blocks summed.
- Slip: "B_30, B_31 ≤ 0.0022" is false for B_30 = 0.0022218. The quantity actually needed is ½(B_31 + B_30) = 0.0020813 ≤ 0.0022, so the conclusion stands. It holds for every M ≤ 480, since 1/480 > 0.0020813.
