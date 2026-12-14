# Referee verdicts: F3 milestone 2 and G2 milestone 4 (Dec 13, private)

Code and run outputs: an internal note.

| Item | Verdict |
|---|---|
| A1 Theorem B_K | GAP: sound only for orders Z0 ≤ d < H; the d ≥ H part is missing (false without a bit budget) |
| A2 sieve-margin table | SOUND in sign and conclusion; the λ > 2 entries are grid-limited (true values +0.578, +0.295) |
| A3 K > 2 + 1/δ | Arithmetic consistent (SOUND); scope note on the hypothesis |
| B1 Mellin-curvature reduction | Linear-regime range SOUND; "so at most (1−θ)L/2 bits can use digit structure" is not proved (GAP, heuristic) |
| B2 R(u) and hybrid optimum | Numbers confirmed. Correct both to exactly 0.2368378: no gain, conclusion SOUND |

## (A1) Theorem B_K: GAP
- **The d < H part is SOUND.**
  - With the atom lemma M_K(q) ≤ 1/q + C_A d^{−A} (K ≥ K_A, A > 2), the prime count per order (< d, since such q are 1 mod d and divide 2^d − 1), and N_q ≤ (H+d)^K M_K(q) ≤ 2^K H^K M_K(q):
  - the structured part of primes with Z0 ≤ d < H totals ≤ 2^K C_A (Z0^{1−A} + Z0^{2−A}/(A−2)) H^K.
  - Trivial fixes: add the boundary term Z0^{1−A}, and absorb 2^K C_A/(A−2) into Z0 = (C′ log H)^{2/(A−2)} to get ≤ (log H)^{−2} H^K.
- **The d ≥ H part is missing.** The proof notes N_q ≤ H^{K−1} for d ≥ H but never sums it; the displayed Σ_{d≥Z0} d^{1−A} does not cover these primes. For d ≥ H the exponent law is uniform on [0, H), an incomplete set mod d and not a subgroup coset, so the atom lemma does not apply.
  - **"(a) with no bit budget at all" is FALSE.** Take one prime q_t > K·2^H for each of the H^K tuples t, with r_{q_t} = s(t). Every order exceeds H ≥ Z0, and together they cover all of [0,H)^K.
  - **With the bit budget log2 W ≤ CH:** at most CH/log2 H primes have d ≥ H, each covering ≤ H^{K−1}. That gives ≤ C·H^K/log2 H. It is not ≤ (log H)^{−2} H^K, and it exceeds the survivor level (log log H)^{−C0}/log H that step 4 of §4 must beat.
  - Step 4 counts only the generic mass Σ 1/q of primes q > AH, which undercounts primes of order ≥ H, since their actual coverage can be ≫ H^K/q.
- **(b)** therefore holds only for the band H^θ ≤ d < H.
- **Fix:** restrict B_K to d < H. Treat d ≥ H with G3's C2 (N_q ≤ H^{K−2}·R_2^{(H)}): unconditionally for q > 2^{H+1}, and otherwise under C4-inc. This is exactly G3's open range.
- **(c) explicit exponents: fine.**
  - A(3) = 4/3: Shkredov–Vyugin, with the size condition, else the Gauss bound.
  - A(4) ≥ 3/2: max μ^{*4} ≤ ‖μ^{*2}‖² = E(G)/d⁴, with Heath-Brown–Konyagin requiring d < q^{2/3}.

## (A2) Sieve-margin table: SOUND in sign and conclusion; the λ > 2 entries are grid-limited
- I wrote my own Jurkat–Richert F and f, integrating the delay ODE on [0,14] with step 1e−5. Checks against closed forms: f(3.5) = 0.932560, F(4.5) = 1.006477, both exact.
- margin(λ) = sup over s ≥ max(λ, 2) of [ f(s) − ∫_{λ/s}^{1} F((λ−u)s/λ) du/u ], with a continuous optimiser.

| λ | mine | F3 |
|---|---|---|
| 2.5 | +0.5777 (s → 2.5) | +0.566 (s = 2.55) |
| 2.2 | +0.2952 (s → 2.2) | +0.289 |
| 2.0 | 0.0000 | 0.000 |
| 1.9 | −0.0885 (s = 4.37) | −0.089 |
| 1.8 | −0.1821 (s = 4.58) | −0.182 |
| 1.6 | −0.3957 (s = 5.00) | −0.396 |

- **For λ > 2** the supremum is the plain lower sieve, f(λ), reached as s ↓ λ (z → H, empty tail). F3's grid starts above s = λ, so its entries are lower bounds: true values 0.5777 = f(2.5) and 0.2952 = f(2.2).
- **At λ = 2** the margin is identically 0 for every s ∈ [2, 4]. On that range F((2−u)s/2) = 4e^γ/((2−u)s), and the integral equals 2e^γ ln(s−1)/s = f(s) exactly. This is Selberg's square-root sharpness. Numerically it is 0 to 6 digits at s = 2.2–4.0, then −0.006 (s = 4.5), −0.032 (s = 5) and −0.133 (s = 6).
- **For λ < 2** the margin is negative for every s.
- "The skeleton closes iff λ > 2" is SOUND.

## (A3) K > 2 + 1/δ: arithmetic consistent
- Parseval over a conductor m′ gives Σ_{ξ: cond m′} |S|² ≈ m′H(1 + H/T). Then (1/m)Σ|S|^K ≤ (m′/m)H^{(1−δ)(K−2)+1+ε}.
- After normalising by H^K, the summed remainders are ≲ D·H^{−1−δ(K−2)+ε}. So the level is D < H^{1+δ(K−2)−ε}.
- D > (AH)^{2+η} ⟺ K > 2 + 1/δ (A ≤ H^{o(1)}).
- Smallest integer: 3 + ⌊1/δ⌋. δ = 1/2 gives K = 5; δ = 1/3 gives K = 6. Correct.
- Step 4's arithmetic (C/(A log H) below the survivors iff A ≥ C (log log H)^{C0}) is correct.
- **Scope notes:**
  - The level computation needs the Q2-type bound for every conductor m′ ≤ H^{2+η}, including products of three or more primes, not only the two-prime core.
  - Step 4 inherits A1's d ≥ H gap.

## (B1) Mellin-curvature reduction: linear range SOUND; "only ... so at most (1−θ)L/2 bits" not proved (GAP)
- **SOUND:**
  - γ log(1 − d/n) = −γd/n − γd²/(2n²) + …
  - With T ≈ n log³n/y (truncation error n log²n/T ≤ y/log n), the quadratic term is o(1) for all |γ| ≤ T iff d ≲ n/√(T log n). That holds for d ≤ √(ny)/log²n, and d ≤ y·2^M gives M ≤ (1−θ)L/2 − O(log log n).
  - In that regime K(ρ) factors as 1̂_{S′}(γy/2πn)·1̂_{[0,y)}(γ/2πn).
  - Using |n^{ρ−1}| = n^{−1/2} and the triangle inequality over zeros, the condition M·R(S′) > (1/2 − θ)L follows.
- **GAP:**
  - "Only for d ≤ √(ny)" is true only in the sense that the phase is genuinely nonlinear beyond that range.
  - That digit structure cannot help there is not proved. It rests on A04's mellin_l1 numerics ("L¹ tracks Cauchy–Schwarz").
  - The hybrid's additivity (m1·H2(u1)/2 + m2·R(u2) ≥ 1/2 − θ) is a modelling assumption, and the triangle inequality over zeros ignores cancellation between zeros.
  - The DEAD-END conclusion is therefore HEURISTIC beyond the linear regime. Label the "so at most (1−θ)L/2 top bits" step HEURISTIC.

## (B2) Numerics: confirmed; the hybrid figures are grid artifacts (true optimum = c_RH exactly)
- **R(u)** is my own FFT over all 2^M points. Five values per weight threshold were re-checked exactly through the elementary symmetric sums of e(−a2^i/2^M).

| M | u | R(u) | H2(u)/2 |
|---|---|---|---|
| 20 | 0.05 | 0.1189 | 0.1432 |
| 20 | 0.10 | 0.2188 | 0.2345 |
| 20 | 0.15 | 0.3045 | 0.3049 |
| 20 | 0.20 | 0.3783 | 0.3610 |
| 20 | 0.25 | 0.4417 | 0.4056 |
| 22 | 0.045 | 0.1110 | 0.1334 |
| 22 | 0.091 | 0.2049 | 0.2197 |
| 22 | 0.136 | 0.2861 | 0.2873 |
| 22 | 0.182 | 0.3567 | 0.3420 |
| 22 | 0.227 | 0.4180 | 0.3866 |

- G2's own diff_digitset.py gives the same values. Its output labels nominal u (0.1, 0.2, …), but the actual thresholds at M = 22 are k/22 (0.091, 0.182, …).
- The crossover R = H2/2 sits at u ≈ 0.14–0.15 for M = 20, 22 (G2: "≲ 0.13" at M = 24). R(u) ≤ H2(u) holds throughout.
- **Hybrid** (my own optimiser: θ step 1e−4, linear-bit fraction ≤ 1/2, u on a 2001-point grid, exact inversion of H2):
  - The control (R = H2/2) returns 0.2368378.
  - My R at M = 20, my R at M = 22 and G2's M = 24 table each return the same 0.2368378, with no linear bits used (θ = 0.3922, u = 0.067).
  - G2's 0.23696 vs 0.23685 is a grid difference. The correct statement is that the optimum equals c_RH exactly.
- **Marginal test:** max R(u) − 1.90u is 0.0288 (M = 20) and 0.0322 (M = 22), against the threshold H2(0.067)/2 − 1.90·0.067 = 0.0500 (G2: 0.035 at M = 24).
- "No gain" is SOUND for this model.
