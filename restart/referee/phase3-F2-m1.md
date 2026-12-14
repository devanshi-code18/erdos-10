# Referee verdicts: F2 milestone 1 (Erdős #10 phase 3)

**Inputs:**
- report: an internal note;
- bundle: an internal note (F2_milestone1.tgz).

**How I checked:**
- Every deduction was re-derived independently.
- Every number was recomputed with my own code (numpy, transfer operator plus brute force). F2's scripts were not reused.
- RH, and GRH for Dirichlet L-functions, are treated as available, as instructed. The bundle contains the Lean FRO statement and Sutherland's verification page; I did not verify Alpöge's proof myself, so every verdict below is conditional on RH or GRH.
- A05's ENTROPY.md is not in the bundle. I re-derived the entropy deduction as it is used here (see item 1).

| item | verdict |
|---|---|
| 1. RH ⇒ 76.316% ones, E_{cL}(X) ≪ X^{1−2c+ε} | **SOUND** (given RH) |
| 2. GRH neutrality, optimum at depth 0 | **SOUND** within the stated method (second moments with Cauchy–Schwarz over characters) |
| 3. GRH cylinder theorem | **SOUND**, after one cosmetic correction to the error term |
| 4. Bourgain/Swaenepoel transfer, f ≤ 0.49895L | **SOUND** (from the two black boxes) |
| 5a. GRH dead end | **SOUND** (dead end for that method) |
| 5b. diagonal-hypothesis dead end | **SOUND** (numerics reproduced) |
| 5c. "no circle method gives large-deviation DMR" | **GAP**: the numbers are right, but this is a barrier for one class of bounds, not for all circle methods |

## 1. RH: (0.763162 − ε)L ones at every length, and E_{cL}(X) ≪ X^{1−2c+ε}. SOUND

**Step 1: the deficiency bound from RH.**
- Under RH, ∫_X^{2X}|ψ(x+h)−ψ(x)−h|² dx ≪ hX log²X; equivalently μ(θ) ≤ 1−θ for θ ≤ 1/2. Gafni–Tao (2505.24017, in the bundle) quote this as Bazzanella–Perelli Thm 2(ii).
- Chebyshev then shows that the x ∈ [X, 2X] with a deficient window of length h form a set of measure ≪ X log⁴X/h.
- Take a disjoint family of N deficient windows of length a^θ. Every half-length subwindow that starts in the first half of a deficient window is deficient at threshold 2/3, so these give measure ≥ N·a^θ/2. Hence N ≪ X^{1−2θ+ε}.
- For θ < 1/2 there is at most one prime square in such a window, so passing between ψ and prime counts costs nothing.

**Step 2: the entropy step, re-derived.**
- Windows: a_u = n − B(u+1) with B ≍ n^θ, where u runs over the integers below 2^{(1−θ)L−2} with s_2(u) ≤ ρ(1−θ)L.
- There are 2^{(1−θ)L·H(ρ) − O(log L)} such u, and the windows are pairwise disjoint and lie in [3n/4, n].
- Once this count exceeds X^{γ+ε}, some window is non-deficient. That window holds ≫ B/L primes p, and n − p = Bu + r with 0 < r ≤ B.
- By Hoeffding, at most a fraction L^{−2} of the r have s_2(r) > θL/2 + O(√(L log L)), so some prime gives s_2(n−p) ≤ s_2(u) + θL/2 + O(√(L log L)).
- Coefficient: θ/2 + (1−θ)·h((1−2θ)/(1−θ)).

**My numbers:**
- θ* = 0.392253;
- c* = 0.23683776;
- prefix weight 0.040711;
- 1 − c* = 0.76316224.

These match the report.

**At n = 2^L − 1:** p = n − m is the L-bit complement of m, and windows in [3n/4, n] force p ≥ 2^{L−1}. So every large L has an L-bit prime with ≥ (0.763162 − ε)L ones.

**The few-ones version** (a_u = 2^{L−1} + Bu) is the same argument applied to a disjoint family in [2^{L−1}, 2^L).

**Exceptional sets.** Take θ < 2c. For n outside the RH exceptional set of the single window (n − n^θ, n], f(n) ≤ θL/2 + O(√(L log L)) < cL. Converting measure to an integer count costs only a change of threshold. Hence E_{cL}(X) ≪ X^{1−θ+ε} for every θ < 2c, which gives X^{1−2c+ε}. For c > 0.23684 the main theorem gives E = 0 eventually.

## 2. GRH neutrality (classes mod 2^m are RH with a shorter window). SOUND, as a statement about this method

**Bound.** I re-derived it with Cauchy–Schwarz over χ mod q and Parseval for the class set C: the deficient measure is ≪ X^{1+ε}·φ(q)²/(|C|y). With y = X^θ, q = X^δ and |C| = X^{δH(κ)}, the disjoint deficient pieces number ≪ X^{1+2δ−2θ−δH(κ)}.

**Coefficient:** c_G(θ, δ, κ) = (θ−δ)/2 + κδ + (1−θ)·h((1+2δ−2θ−δH(κ))/(1−θ)).

**Analytic proof that depth 0 is optimal (stronger than F2's grid).**
- Put θ' = θ − δ. The selectors then carry entropy (1−θ)H(ρ) + δH(κ) and weight (1−θ)ρ + δκ on (1−θ') bits.
- By concavity of H, for any fixed total weight this entropy is at most (1−θ')·H(weight/(1−θ')), which is the RH selector at window θ'.
- So c_G(θ, δ, κ) ≥ c_RH(θ − δ) ≥ c*, with equality only when κ equals the prefix density.

**My grid** (θ ∈ [0.30, 0.50], δ ∈ [0, 0.2], κ ∈ [0, 0.5]): the best point is δ = 0, θ = 0.3925, value 0.2368378.

**Caveat:** "GRH adds nothing" is proved only for this second-moment, Cauchy–Schwarz-over-χ route. The report says so; any headline should keep the qualifier.

## 3. GRH cylinder theorem (free contiguous block of length ≥ L/2 + 4·log2 L). SOUND, one correction

**The proof is correct:**
- Fixing the bits outside the block gives an arithmetic progression mod 2^K of length 2^h.
- GRH gives ψ(x; q, a) = x/φ(q) + O(x^{1/2} log² x) uniformly in q ≤ x.
- The main term is 2^{h+1} ≥ 2·2^{L/2}·L⁴, against an error of 2^{L/2}·L².
- Prime powers number ≪ 2^{L/2}, negligible even if they all fall in one piece.

**Correction (cosmetic).** The stated count (1 + O(L^{−2}))·2|C|/(L log 2) is too precise. log m varies by a factor (L−1)/L across [2^{L−1}, 2^L), so passing from ψ to π gives relative error O(1/L), not O(L^{−2}).
- Fix: "(1 + O(1/L))·2|C|/(L log 2)", or keep O(L^{−2}) with the main term Σ_{m∈C} 2/log m.
- No consequence changes.

**Consequences:**
- (i) Ones fraction 3/4 − O(log L / L): correct.
- (ii) f(n) ≤ L/4 + O(√(L log L)): correct. It uses the transfer lemma with two runs. The helper bit of the second run lies inside the block, so budget h − 1 for the free block.
- The Parseval bound (normalised ℓ¹ ≥ 2^r, so r ≥ L/2 is beyond square-root minor-arc bounds): correct.

## 4. Bourgain/Swaenepoel transfer to n − p, one extra bit per run, f ≤ 0.49895L. SOUND

**Borrow rule.** b_{i+1} = b_i if n_i = p_i, else p_i; I checked all four cases.

**Prescription.** Prescribe p_{s−1} = 1 − n_{s−1} before each run, then p_k = n_k ⊕ v_k ⊕ b_k inside it. This forces r_k = v_k at |T| + ρ + 2 prescribed bits.
- The helper positions are outside T (by maximality of the runs), distinct, and ≤ L−4.
- A run starting at position 1 needs no helper, since b_1 = 1 − n_0.

**Projection lemma.** The map from p's free bits to r's free bits is triangular in the bit order, hence a bijection. Hoeffding then gives some prime with s_2(n−p) ≤ (L − t)/2 + O(√(L log L)).

**Input checked.** Swaenepoel's slides in the bundle give the table entry c(2)·10² = 0.21 and the hypotheses {0, n−1} ⊂ A, (d_0, g) = 1, d_{n−1} ≥ 1, which match the lemma. (1 − 0.0021)/2 = 0.49895.

## 5. Dead ends

**(a) GRH second moments per frequency. SOUND as a dead end for that method.**
- With Gauss sums, the rms error at frequency a/2^k is √(2^k·y)·L.
- The tilt's ℓ¹ mass at the top level is y^{r(q)}, so the error is y^{r+1}L against a main term y.
- The deficient measure is ≥ X^{1+2r(q)θ} ≥ X: no information for any q ≠ 1/2.
- Using all characters mod 2^h at once is no better: the error-to-main ratio is ≥ L·√E[w²] ≥ L.

**(b) Hypothetical diagonal bound per frequency. SOUND.** In the model c(θ, q) = θq + (1−θ)·h((1−2θ+2r(q)θ)/(1−θ)), I took r(q) from my own transfer-operator computation and scanned 76 values of q × 500 values of θ ∈ (0, 1). The minimum is at q = 1/2, θ = 0.3925, value 0.2368378.

Best value for fixed q:

| q (ones fraction) | best c |
|---|---|
| 0.499 | 0.2469 |
| 0.49 | 0.2575 |
| 0.45 | 0.2784 |
| 0.40 | 0.2931 |
| ≤ 0.30 | no information |

My tilt rates r(q) (transfer operator; brute force at L = 22 agrees):

| q | r(q), mine | F2 |
|---|---|---|
| 0.51 | 0.112 | 0.108 (slow convergence near 1/2) |
| 0.52 | 0.156 | 0.155 |
| 0.55 | 0.245 | 0.245 |
| 0.60 | 0.355 | 0.355 |
| 0.65 | 0.448 | 0.448 |
| 0.68 | 0.501 | 0.501 |
| 0.70 | 0.535 | 0.535 |
| 0.742 | 0.604 | 0.604 |
| 0.76 | 0.633 | 0.633 |
| 0.80 | 0.697 | 0.697 |

**(c) "No circle method gives the large-deviation DMR law". Numerics SOUND; the claim is a GAP.**

The numbers check out:
- r(q*) = 1/2 at q* = 0.67966, i.e. 32.03% minority digits;
- the needed λ ≈ 0.237 is below that threshold;
- H(0.237) − 1 = −0.21.

**Exact gap.** The argument rules out one kind of bound only: the minor-arc contribution bounded by sup_minor|S(α)| × ‖μ̂_q‖_1, with sup|S| ≥ N^{1/2}. It is not an obstruction to circle methods in general.
- Mauduit–Rivat and Drmota–Mauduit–Rivat type arguments never use the global ℓ¹ of the full digit weight. They truncate carries to short digit blocks, use Type I/II sums, and take L¹ bounds only on blocks of λ ≪ L digits, exploiting phase cancellation between Fourier coefficients and exponential sums.
- Sieve inputs (Maynard type) do not pass through a Fourier ℓ¹ at all.
- What is shown is: "the sup-norm × Fourier-ℓ¹ minor-arc bound cannot give the large-deviation law below 32.03% minority digits". The report's own explanation ("needs Type I/II information for digit-tilted sets") already points to the escape route.

**Fix:** relabel (c) as a barrier for sup × ℓ¹ minor-arc arguments, not "circle methods cannot reach it". The word "exactly" in "the digit-side frontier is exactly a large-deviation DMR theorem" should also be softened. It is the natural sufficient statement found by the ℓ² optimiser; it was not shown to be necessary.
