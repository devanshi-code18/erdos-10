# Referee verdicts: X3, "sparse prime correlations and the missing upper bound" (an internal note), 14 Dec 2026

Summary: all four items are SOUND. The new mathematical content is modest. Item 1 is a careful, explicit-rate version of the known Romanoff-type average. Item 2 is the standard positivity-of-variance lower bound, the same baseline F1 now uses in P4.3. Items 3 and 4 are correct normalizations and correct negative quantifications. The coordinator's reading of item 2 is correct, with one refinement below.

## (1) Singular-series average with explicit rate: SOUND
- **Identity with G2.** X3's A_k = 2C_2 Σ_{d odd sf} g(d) c_k(d), with c_k(d) the Haar collision probability mod d, equals 2(1 + Δ_k), where Δ_k is G2 Theorem V's. Derivation:
  - c_k(d) = (1/d) Σ_{e|d} Σ_{supp ξ = e} |φ_e(ξ)|^{2k}.
  - Σ_{d: e|d} g(d)/d = (g(e)/e) C_2^{−1} Π_{p|e} (1 + 1/(p(p−2)))^{−1}.
  - Hence A_k = 2 Σ_e Π_{p|e} (p−1)^{−2} Σ_{supp=e} |φ_e|^{2k} = 2(1 + Δ_k) = 2C_k (A02's normalization).
- **Steps checked:**
  - Order sum: Σ_{t_d ≤ T} g(d) ≪ log 2T (standard Romanoff/Lemma R), and Σ_{t_d > T} g(d)/t_d ≪ log(2T)/T.
  - c_k(d) ≤ 1/t_d.
  - Uniform collision estimate P_X(d) = c_k(d) + O_k(1/L), with absolute error and no t_d factor. The hybrid argument is valid: given the other exponents, the event fixes a_j mod t_d to at most one class, since 2^a mod d is injective on a mod t_d, and |⌈L/t⌉/L − 1/t| ≤ 1/L. This is uniform in d, including t_d > L.
  - Distinct-values S versus ordered tuples: total-variation distance O(1/L).
  - Truncation at Y = (log X)^2 costs O(1/log X) pointwise. The split at t_d = L gives O(log L/L) + O(log Y/L) = O(log log X/log X).
  - A_k ↓ 2, with c_k(d) − 1/d ≤ t_d^{−1} e^{−(k−1)/(2t_d)}. The orbit-doubling argument (some 2^j a/d at distance ≥ 1/4 gives Σ|z_{j+1} − z_j|^2 ≥ 2 ≤ 4t_d(1 − |μ̂|^2)) is correct.
  - The bound A_k − 2 ≪ log(2k)/k is valid but weak. Numerically Δ_k is about the q = 3 term 4^{−k}/2 (G2/A02 data); no exponential bound is proved.
- **Own check.** Exact rational computation at W = 210 by two independent methods (divisor/collision formula, and a direct CRT average of the local product over Haar exponents mod 12):
  - A_{1,210} = 175/72 = 2.4305555556
  - A_{2,210} = 2.0971981096
  - A_{3,210} = 2.0233472450
  - A_{4,210} = 2.0057053138
  - All match X3. They are consistent with A02's certified C_3 ≤ 1.0278 and C_4 ≤ 1.0072 (A_{k,W} increases to A_k).
- **Novelty.** The explicit rate is new in this project. The limit itself is the known C_k.

## (2) Lower bound liminf B_k ≥ A_k for k ≥ 2: SOUND. What it gives and does not give.
- **Proof.**
  - Identity (2): B_k + d_k = A_{k,W} + E_X |R_X − β_{X,W}|^2 + o(1). It holds via PNT in progressions mod the fixed W, uniformly in the endpoint, together with the collision estimate.
  - So liminf B_k ≥ A_{k,W} − d_k for every W, and A_{k,W} ↑ A_k.
  - This is exactly positivity of the variance E|R − R_z|^2 ≥ 0, the unconditional baseline F1 uses in phase-4 P4.3. It is standard (Gallagher-type), not a new prime-pair input.
  - The upper bound limsup B_k ≤ 4A_k (uniform factor-4 sieve) is also standard (A02).
- **Coordinator's reading: CONFIRMED.** A density argument needs an upper bound on the second moment:
  - Cauchy–Schwarz: #{R > 0} ≥ (ΣR)^2/ΣR^2.
  - Chebyshev: #{R = 0} ≤ #{β < ε} + E|R − β|^2/ε^2.
  - A lower bound on ΣR^2 gives no information about #{R > 0}.
- **What the lower bound adds:** the two-sided asymptotic B_k → A_k is equivalent to the one-sided upper bound limsup B_k ≤ A_k, i.e. to lim_z limsup_X E|R − β_W|^2 = 0. F1 Theorem 1 already uses only the one-sided UHL⁺, so this was implicit there. It does confirm that UHL⁺_avg is the whole analytic content.
- **Refinement:** even the sharp upper bound does not give density 1 by itself. It gives upper density of exceptions ≤ P(D_∞^{(k)} = 0) (F1 T1(b)) ≤ Δ_k/(1 + Δ_k) (G2 Cantelli). Density 1 also needs local positivity P(D_∞^{(k)} = 0) = 0, which contains the open covering questions for small k.

## (3) k = 1: SOUND
- The diagonal normalizes to log X/M → log 2, since M ≈ L = log_2 X. Hence d_1 = log 2, and d_k = 0 for k ≥ 2.
- For k = 1, E|R − β_W|^2 → B_1 + log 2 − A_{1,W} cannot vanish if B_1 ~ A_1: it tends to log 2. So variance zero is not the right target, consistent with the covering obstruction at one power.
- The gaps are 2^a − 2^b = 2^b(2^{a−b} − 1), a pure power of 2 iff a = b + 1. Adjacent pairs contribute O(XL) against scale XL^2, so averaging over pure-power gaps 2^a is a different, negligible statistic.
- Uniqueness of the differences 2^a − 2^b (so ||K||_2^2 = M(M−1)) is correct.
- The unconditional bound liminf B_1 ≥ 175/72 − log 2 = 1.7374 is correct. A_1 = 2C_2 Σ g(d)/t_d ≈ 2.55, matching the earlier c_R partial sum 1.92196 for ord ≤ 60 and Pintz's bound < 1.93656.

## (4) GRH dyadic arcs and Li–Liu: SOUND
- **Dyadic arcs.** For q = 2^j (j ≥ 2), a odd, |β| ≤ J/X:
  - GRH gives residue sums c_r(β) = 1_{r odd} φ(q)^{−1} ∫ e(tβ) dt + O_J(√X log^2 X).
  - The main term's twist is the Ramanujan sum c_q(a) = μ(2^j) = 0.
  - Parseval over a gives Σ_a |P_X(a/q + β)|^2 ≪ q^2 X log^4 X. Integrating over |β| ≤ J/X with |K| ≤ M^2 + M and summing q ≤ Q = √X/(log X)^3 gives ≪ J X M^2/(log X)^2.
  - The Li–Liu minor-arc membership at j = ⌊0.46L⌋ checks: X^κ ≪ q ≪ X^{1−κ}, and 1/(qr) exceeds X^κ/(rX) + J/X.
  - |U| ≥ L − 2j + 2 there, about 0.08L, below F1's 0.75L threshold. So this is a genuinely different but measure-tiny family; it says nothing about generic points of the level sets. Correctly scoped by X3.
- **Li–Liu.** Statement checked on arXiv 2610.26756 (abstract): quasi-RH with Θ < 11/12 gives E_±(N) ≪ N^{1/2}(log N)^{100} via a minor-arc fourth-moment bound for a smoothed prime sum. The exact X^{5/2}(log X)^{100} constant is from their Theorem 1; I checked the abstract, not the theorem text.
  - Cauchy–Schwarz gives |∫_m |P_w|^2 K| ≤ (∫_m|P_w|^4)^{1/2} ||K||_2 ≪ X^{5/4}(log X)^{50} M, against the target o(XM^2): a loss of X^{1/4}(log X)^{50}/M.
  - ||K||_2^2 ≍ M^2 is correct. The block argument works: at a gap ≥ log_2(4k) + 1 the lower partial sum is divisible by 2^{u} and smaller than 2^{u−1}, so it is 0.
  - The required ∫_m |P|^4 = o(X^2 M^2) is at the square-root-cancellation level (under |P| ≪ √X on m one gets X^2 log X), consistent with F1 T2's critical scale.
  - The U^2 restatement ||f||_{U^2} = o(M^{1/2} X^{−1/4}) is correct arithmetic for that black-box argument.

## Own computations
- Exact A_{k,210}, k = 1..4, by two methods (above).
- Li–Liu abstract fetched from arXiv.
