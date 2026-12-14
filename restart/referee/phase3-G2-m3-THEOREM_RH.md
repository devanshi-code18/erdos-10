# Referee verdicts: G2 milestone 3 (Erdős #10 phase 3)

**Input:** an internal note (g2_bundle_m3.tgz: THEOREM_RH.md, BUDGETS.md, code/).

**How I checked:**
- Every deduction was re-derived by hand.
- All numbers were recomputed with my own code. For the rates I used an independent Fourier/Bessel matrix form of the transfer operator, cross-checked against a brute-force cumulant generating function.
- RH (Dirichlet) is taken as available, as instructed.

| item | verdict |
|---|---|
| 1. THEOREM_RH: f(n) ≤ (c*+ε)log2 n, witness in (7n/8, n], closed form, corollary | **SOUND** |
| 2. Sharpness for second-moment inputs | **GAP**: the single-scale claim cites A04 R6 (not in the bundle). The multi-scale/digit-weighted extension is a sketch with a missing consistency step. The (Σw)²/Σw² ≤ y step is SOUND. |
| 3. BUDGETS §F: level-set rates, λ½, the GRH sup-bound deduction | **SOUND**, with one table entry corrected (0.253 → 0.260 at λ = 0.5, in the conservative direction) |

## 1. THEOREM_RH. SOUND

**Closed form** (rechecked by hand and numerically):
- u* = (2−√3)/4 gives u*(1−u*) = 1/16 exactly, so log2 u* + log2(1−u*) = −4.
- H(u*) = 4(1−u*) + (1−2u*)log2 u*.
- Both sides of (1/2−u)·log2((1−u)/u) = 2 − H(u) equal (√3/4)(−4 − 2 log2 u*).
- 2 − H(u*) = (√3/2)·log2(2+√3) = 1.645421097335.

**Values:**
- c* = 1/2 − 1/(2·log2(2+√3)) = 0.236837759894, equal to g(u*);
- θ* = 1 − 2/(√3·log2(2+√3)) = 0.3922528393, equal to θ_{u*};
- ones fraction 0.7631622401.

**Global minimum: an analytic proof can replace the grid check.**
- g(u) = 1/2 − F(u) with F(u) = (1/2−u)/(2−H(u)).
- F′ has the sign of Φ(u) = (1/2−u)H′(u) − (2−H(u)).
- Φ′(u) = (1/2−u)·H″(u) < 0 on (0, 1/2), and Φ(0+) = +∞, Φ(1/2) = −1.
- So Φ has exactly one zero, u*, which is the unique minimiser of g. A grid with step 10⁻⁵ confirms one sign change, at 0.06699.

**Proof details:**
- **Alignment:**
  - B_s = (n − y(s+1), n − ys] are aligned relative to n, so n − p = ys + r with 0 ≤ r < y = 2^l, and (B1) applies.
  - y·2^M = 2^{L−3} ≤ n/8, since 2^L ≤ n, so B_s ⊂ (7n/8, n].
  - The windows J_s are disjoint and lie in [n/2, n] = [X, 2X].
- **Selberg:**
  - With h = y/2 ≤ X, (S) holds for every 1 ≤ h ≤ X; θ < 1/2 is not needed for (S) itself.
  - A poor window gives a deficit ≥ y/5 on a set of measure y/2, so N_poor ≤ 25C₀X log²X/y² ≤ 2^{(1−2θ)L+O(log L)}, using n < 2^{L+1} and y ≥ 2^{θL−1}.
- **Prime powers:** θ < 1/2 is used here. There are at most 1 + y/(2√(n/2)) = 1 + o(1) squares and 1 + o(1) k-th powers per k ≤ L, so Π(B_s) = O(L) and ψ(x+h) − ψ(x) − h ≤ −y/4 + O(L log n).
- **θ range:** θ_u = (1−H)/(2−H) < 1/2 ⟺ H > 0, so θ* + δ < 1/2 for small δ.
- **Counting and Step 1:** (B2) and (B3) are standard. The Hoeffding count of heavy r, 2^{H(1/2+η)l}, is o(y/log n).
- **Exactly L bits (corollary):** at n = 2^L − 1 the theorem's L is L − 1, and 7(2^L−1)/8 ≥ 2^{L−1} for all L ≥ 2 (checked to L = 200 and by algebra: 3·2^L ≥ 7). So p ∈ [2^{L−1}, 2^L), and n − p is the L-bit complement of p. Hence s_2(p) ≥ L − (c*+ε)log2 n ≥ (1/2 + 1/(2·log2(2+√3)) − ε)L.

## 2. Sharpness for second-moment inputs. GAP

**(a) Single-scale optimality (Remark 2, first bullet).** This rests on A04 R6's fake prime sets, which are not in the bundle, so I cannot verify the construction.

**(b) Multi-scale and digit-weighted families. GAP.** The argument treats the input as a poor-window budget X^{1−2θ′} at the finest scale. But RH supplies a mean-square bound ∫(ψ(x+h)−ψ(x)−h)² ≪ hX log²X for **every** h simultaneously, and the adversary's fake set must satisfy all of them.

Spoiling the X^{1−2θ} cheapest windows (the ones with the smallest s_2(s)) violates this at coarser scales unless the deficit is compensated. My check at θ = 0.3922, prefix weight w₀ = 0.041L:
- Near n, the cheap windows with s < 2^{0.4L} (scale h = X^{0.79}) carry a deficit ≈ X^{0.583}, against an allowed ≈ X^{1/2}.
- Over the whole dyadic range the deficit is X^{0.61}, against an allowed X^{1/2}.

The fix looks feasible, but it is not written:
- Compensate inside each block of s-values by adding fake primes at expensive positions (s_2(n−m) > cL, which is abundant).
- Blocks consisting entirely of cheap windows stay within budget: their exponent 2(θ+κ) + (M−κ)·H((w₀−κ)/(M−κ)) equals 1 at κ = 0 and decreases in κ (derivative 2 − H(ρ) − (1−ρ)H′(ρ) ≈ −1.9 at ρ = 0.067).
- "Make rich windows expensive" means removing the primes with s_2(n−p) ≤ cL inside non-spoiled windows. This keeps the finer-scale mean squares only because the removed set is an exponentially small, locally compensable fraction; this also needs saying.

**Exact gap:** the remark must exhibit a fake prime set (one target n per dyadic range suffices) that satisfies (S) for all 1 ≤ h ≤ X, together with any other input the method class allows (e.g. the PNT). The current text verifies only the finest-scale poor-window count. The class "block methods with RH second moments" should also be defined, so that "optimal" has a precise meaning.

**(c) (Σw)²/Σw² ≤ y for pointwise weights. SOUND.**
- It is Cauchy–Schwarz on a support of length ≤ y.
- The conclusion "the poor-position bound is never below X^{1−θ}" follows once the RH mean-square bound for weighted sums is stated in the form ≪ X log²X·Σw². That form follows from the same explicit-formula argument and should be written as the input.
- The full no-gain argument also needs the shift-stability point. For a weight w supported on light positions (support X^{θH(β)}), poor measure no longer divides by y, so the count of poor configurations is ≈ X^{1−θH(β)}. The method would then need (1−θ)H(ρ) + θH(β) > 1, which is impossible because the left side is ≤ H(cost) ≤ 1 by concavity. The remark states the conclusion; this one line makes it a proof.

## 3. BUDGETS §F. SOUND, one entry corrected

**Method.** I represented the transfer operator in the Fourier basis: (L_t f)^_k = Σ_m a_m c_{2k−m}, with a_m = I_m(t)e^{−imφ}. I truncated at |k| ≤ 60, took the spectral radius from the eigenvalues, optimised I_φ(λ) = sup_t(tλ − P_φ(t)) with a bounded scalar search, and took the minimum over 73 phases φ ∈ [0, π] with local refinement. (φ ↦ −φ is the symmetry α ↦ −α.)

**Validation:** at (t, φ) = (1, 0), (3, 0), (3, 1) and (6, 0.5), brute-force (1/L)·log ∫exp(t·Re(e^{−iφ}U_L)) at L = 15–17 reproduces P_φ(t) to about 10⁻⁴. G2's grid operator gives the same P_φ(t) to 6 digits (t = 1, 1.5, 2, 2.5).

| λ | 0.5 | 0.6 | 0.7 | 0.72 | 0.8 | 0.9 |
|---|---|---|---|---|---|---|
| G2 I/ln2 | 0.253 | 0.362 | 0.479 | 0.504 | 0.615 | 0.777 |
| mine | **0.2601** | 0.3615 | 0.4791 | 0.5047 | 0.6155 | 0.7774 |
| optimal t | 0.650 | | 0.876 | | | |

- The minimiser is φ = 0 at every λ.
- The λ = 0.5 entry is too low because of G2's t-grid (step 0.25). The optimum t* = 0.650 falls between grid points, and G2's grid maximum reproduces their 0.2533 exactly.
- The error is conservative: the true rate is larger, so the measure bound only improves. **Fix:** 0.253 → 0.260, and refine the t-grid (or optimise in t).

**Threshold:** λ½ = 0.71634 (G2: 0.717, consistent).

**Deduction:**
- sup_α|S − S_Q| ≪ X^{3/4}log²X with Q = √X under GRH. I rechecked the major-arc error: (qX)^{1/2}(1 + |β|X)^{1/2} ≤ (2X^{3/2})^{1/2}.
- So μ_T(H) ≤ meas(H)·X^{3/2}log⁴X ≤ X^{1−δ′} ⟺ meas(H) ≤ X^{−1/2−δ′}.
- The large-deviation upper bound (Chernoff on a finite phase net plus continuity) gives meas(H) ≤ X^{−I(λ)/ln2 + o(1)}.
- Near λ½ the slope of I/ln2 is ≈ 1.28 per unit λ, and I is convex. So λ ≥ 0.717 + δ gives μ_T(H(η)) ≤ X^{1 − 1.28δ + o(1)} ≤ X^{1−δ}, as claimed.
- McDiarmid's rate 1/(4π² ln 2) ≈ 0.0365 bits per digit at λ = 1 indeed never reaches 1/2.
