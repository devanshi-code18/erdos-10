# The barrier for GRH-character methods: reduction, floor, and what is actually known (revision 2)

Research memo, 2026-12-15 (revision 2). The reduction (§1) was refereed SOUND by an independent referee (R3 in the paper), who also found five errors in revision 1; all five are corrected here and each correction was verified independently. This is part (i) of Proposition 6.16 of the paper (v83). Context: X1's carry construction (0.2346744) and its Markov strengthening (0.23460702), both refereed SOUND, against c* = 0.2368378 for RH-type inputs.

**Headline:** the carry method is not proved sharp, and

  **c_class ∈ [0.111295, 0.234607020].**

The lower end is X1's floor memo (notes/character-wiener-floor-0.111295.md), refereed SOUND with no gaps by the same referee: it proves γ(β) ≥ 1 − H₂(β) + ε_δ(β) with an explicit positive ε, and it closes the stability gap of §3 below, discrete-log intervals included. The elementary Parseval floor H₂^{−1}(1/2) = 0.110027864 is kept below as the baseline that ε improves on. Consistency check: a constant ε ≈ 0.0038 added to 1 − H₂ reproduces 0.111295 through (R), so the two numbers sit together as expected.

**What changed:** the floor's digits; the coset analysis (my §3 enumeration was buggy, and its conclusion was wrong in an instructive way); the k-fold numbers; and the extrapolation claim, which is withdrawn.

## 1. The reduction (unchanged; refereed SOUND)

A method of this class picks q = 2^K = x^κ and a probability measure w on residues mod q, with the bulk of its mass on residues a with wt(n − a mod q) ≤ βK, and applies GRH character by character. The error beats the main term iff κγ < 1/2, where Σ_χ |ŵ(χ)| = q^{γ+o(1)}. Hence

  **c(β, γ) = 1/2 − (1/2 − β)/(2·max(γ, 1/2)), κ = min(1, 1/(2γ)).** (R)

Checkpoints:

| Measure | (β, γ) | cost from (R) |
|---|---|---|
| Indicator ball + Cauchy–Schwarz | (β, 1 − H₂(β)/2) | 0.2368378 = c*, at β = 0.06699 |
| X1 sphere self-convolution | (v(u)/2, 1 − h/2) | 1/2 − (1−v)/(2(2−h)), X1's formula identically |
| Parseval bound | γ ≥ 1 − H₂(β) | — |

So c* is the Cauchy–Schwarz point of (R): it was never an RH artifact. X1's gain is a drop of 0.0083 in γ at fixed β.

**Two different classes: soft support (achievability) and mean-only (barrier).** My revision-1 claim that Markov lets one replace soft support by the mean constraint E_w[wt(n − a)] ≤ βK is WRONG for the achievability direction, as X1 points out. Markov at threshold (β+η)K gives bad mass ≤ β/(β+η), which is close to 1, not small; and the bad residues can carry all the prime mass, so nothing survives. Getting bad mass below a constant δ₀ from a mean bound alone needs threshold β/δ₀, a constant multiple of β, which destroys the exponent.

The correct achievability hypothesis is soft support: **w(wt(n − a) > βK) ≤ δ₀** for a sufficiently small constant δ₀. A constant trim does suffice there, which is slightly weaker than the exponentially small tails X1's constructions actually produce: the bad mass is Σ_{a bad} w(a)·ψ(I; q, a), and Brun–Titchmarsh bounds ψ(I; q, a) ≪ (1−κ)^{−1}·|I|/φ(q) uniformly in a (measured: the worst class reaches 1.6–3.3 times the average at n = 2^22–2^24, κ = 0.5–0.64, against the Brun–Titchmarsh prediction 4–5.6). So δ₀ below that constants reciprocal is enough, and no o(1/log n) tail is needed.

For the **barrier** direction the mean-only class is larger, so a lower bound on γ proved there is stronger; X1's lower-bound work is on that larger class. The LP below is reported in both forms, and the two must not be conflated.

## 2. The floor (digits corrected)

Σ_χ|ŵ| ≥ Σ_χ|ŵ|² = φ(q)·‖w‖₂² ≥ φ(q)/|B| gives γ(β) ≥ 1 − H₂(β). Feeding that into (R):
- for β < β*, cost = 1/2 − (1/2 − β)/(2(1 − H₂(β)));
- for β ≥ β*, κ = 1 and cost = β;

where β* solves H₂(β*) = 1/2. The infimum is attained at β* and equals β* itself:

  **c_GRH ≥ H₂^{−1}(1/2) = 0.110027864438…** (verified to 12 digits; my earlier 0.1100297 was a sloppy root)

This is a theorem about the method class. It is far below 0.2347, so the carry method is nowhere near the information-theoretic limit of its own framework.

## 3. Cosets: my previous §3 was wrong; the corrected picture is sharper

**Retraction.** My claim "the best coset over all subgroups has mean weight 0.4643·K, essentially random" was an artifact of a buggy enumeration: 0.4643·K = 6.5/14·K is exactly the global mean over all odd residues, i.e. the minimization never happened. The referee is right, and the subgroup list was also incomplete (⟨5^{2^j}⟩ and ⟨−5^{2^j}⟩ were missing).

**Verified correction.** For U_s = 1 + 2^{K−s}ℤ (size 2^s), the best coset has mean weight **exactly s/2**: at K = 14 I measured s/2 for s = 2, 4, 7, 10, 12. For such a coset measure,
- β = (s/2)/K = σ/2 with σ = s/K,
- γ = log₂(φ(q)/2^s)/K = 1 − σ − 1/K,
- so (R) gives **cost = 1/4 exactly, for every σ ≤ 1/2** (and σ/2 > 1/4 beyond).

**This reframes the whole construction.** Subgroup cosets are perfectly flat (Σ|ŵ| = φ/|H|), but too heavy per element; they give exactly 1/4. X1's construction takes the σ = 1/2 coset (the subgroup 1 + 2^rℤ, which is where the exact Parseval identity comes from) and **sub-samples inside it**, trading entropy h for a lower output density v. That is the entire 1/4 → 0.2347 gain, in one sentence.

**What survives of the old conclusion, and what does not.** Equality in Parseval forces |ŵ(χ)| ∈ {0, 1}, i.e. w uniform on a coset. By the referee's argument a coset inside a ball of radius βK has size at most q^{β+o(1)}, while the floor needs q^{H₂(β)}; since H₂(β) > β, the floor is **unattainable by coset measures**, and all of them give cost ≥ 1/4. But "γ(β) > 1 − H₂(β)" is a **GAP**: at the exponent level one only needs Σ|ŵ| = q^{o(1)}·φ/|B|, and near-flat non-coset measures (discrete-log intervals, Bohr-type sets) are not excluded by the equality analysis. Closing it needs a **stability theorem**: a measure on a Hamming ball of (ℤ/2^K)^* whose Wiener norm is within q^{o(1)} of Parseval must be close to a coset.

## 4. k-fold convolutions do not help (numbers corrected)

For w = μ^{*2m}, Parseval gives Σ_χ|ŵ| = Σ|μ̂|^{2m} = φ(q)·‖μ^{*m}‖₂², so γ = 1 − h₂^{(m)}/2 with h₂^{(m)} the Rényi-2 rate of the m-fold sum, and β = v_{2m}/2.

**My earlier table was wrong**: I computed h₂ for the *unconditioned* Bernoulli source. X1's μ is conditioned to its typical set, which is exactly what replaces Rényi-2 by Shannon at m = 1; the m-fold analogue is a tilted large-deviation quantity. The referee's exact tilted transfer matrix gives

| m | 1 (X1) | 2 | 3 | 4 |
|---|---|---|---|---|
| best cost | 0.2346070 | 0.236039 | 0.236340 | 0.236475 |

**Conclusion unchanged: m = 1 is best**, and the extension is closed. (My own check confirms the transfer-matrix machinery itself: for the unconditioned source, the Rényi-2 rates from the transfer matrix match brute-force FFT values at r = 16, 20 to 3 decimals.)

Hidden-Markov sources (μ = sum of m iid Bernoulli words, exact entropy rates) give 0.234687 and 0.234692, also worse than X1's 0.23460702.

## 5. LP numerics for γ(β) (extrapolation withdrawn)

γ_hard(β) = min Σ_χ|ŵ| over probability measures on the ball, solved by PDHG on the character side with matching primal/dual certificates. Raw data, as data:

| β | K = 8 | 12 | 16 | 18 | indicator 1 − H₂/2 | floor 1 − H₂ |
|---|---|---|---|---|---|---|
| 1/4 | 0.5257 | 0.5461 | 0.5564 | — | 0.5944 | 0.1887 |
| 1/6 | — | 0.6369 | — | 0.6503 | 0.6750 | 0.3500 |
| 1/8 | 0.6643 | — | 0.7020 | — | 0.7282 | 0.4564 |

**The 1/K extrapolation, and the ε ≈ 0.0073 gap I derived from it, are withdrawn.** The referee's test is decisive: applied to the exact ball indicator the same fit returns 0.608 at β = 1/4, above that indicator's provable ceiling of 0.5944. The corrections are not clean in 1/K (log K/K terms, parity of t and K), so these K are too small to extrapolate. What the data do show, and all they show: the hard-support LP rates sit below the Cauchy–Schwarz value at every K measured, and far above the Parseval floor.

Larger-K and parity-separated runs are in progress, together with the mean-constrained form of §1, which is the formulation the method actually needs.

## 6. Status of the three questions

1. **Is the carry method sharp?** No. It is already beaten inside its own framework by X1's Markov source; the class floor is 0.111295 (the floor memo), above the Parseval floor 0.1100279.
2. **Room below?** Unknown. Every construction tried lands in 0.2346–0.2365, and nothing rules out much lower.
3. **What must an improvement exploit?** A measure on the weight-≤βK ball that is **flatter than Cauchy–Schwarz at fixed support weight**: Σ_χ|ŵ| ≤ q^{1−H₂(β)/2−ε}. By §3 the extreme case is a coset, which is too heavy (cost 1/4); by §4 self-convolution of a sub-sampled coset is where X1 sits. So the target is a genuinely new object: a **near-flat non-coset measure inside a Hamming ball** of (ℤ/2^K)^*.

## 7. θ-restricted version
With characters only up to q ≤ x^θ, (R) holds with κ ≤ θ: c(θ) = 1/2 − θ(1/2 − β) subject to γ(β) ≤ 1/(2θ). Using the floor γ ≥ 1 − H₂(β) gives the class bound c(θ) ≥ 1/2 − θ(1/2 − H₂^{−1}(1 − 1/(2θ))), which is 1/4 at θ = 1/2 and 0.1100279 at θ = 1.

## 8. Not done
- [Superseded: the floor memo proves the class floor 0.111295, closing the stability gap of §3 at the exponent level.]
- The LP evidence is finite-K only, with no credible extrapolation yet.
