# Referee verdicts: G1 phase 4, milestones 1 and 2 (an internal note and [internal])

Independent hostile referee, 2026-12-14. I reran every number in exact arithmetic: big integers for the sums S, rationals or sympy for the moment problems and the laws.

**Summary**

| Item | Verdict |
|---|---|
| (1) C1, structured inverse theorem refuted | SOUND; "any reading" step has a fixable GAP |
| (2) I1 and counting bound | SOUND |
| (3) Proposition O1 | SOUND |
| (4) Hankel barrier | GAP at the boundary for even k (fixable) |
| (a) Positive correlation false | SOUND (reproduced exactly) |
| (b) Integer certificates | SOUND; "exceeds (k+1)/2" needs one sentence |

Nothing is FALSE.

## (1) Proposition C1 and "the structured inverse theorem is FALSE"

**The bounds are SOUND.**
- A constant window w_{a+1..a+4} puts x_a within 2^{−4} of 0 mod 1, so Re e(x_a) ≥ cos(π/8) = 0.92388.
- (i) Weight ≤ T/20: at most T/5 windows contain a 1. Re S ≥ (4/5)·0.92388·T − T/5 = 0.5391·T.
- (ii) All cyclic runs ≥ 30: at most 3·#runs ≤ T/10 windows are non-constant. Re S ≥ 0.9·0.92388·T − 0.1·T = 0.7315·T.

**Recheck at prime e = 2^T − 1, T = 61 and 89** (primality confirmed; 200 random words per family).

| Family | T = 61 | T = 89 |
|---|---|---|
| Uniform words (theory √(π/4T): 0.113, 0.094) | 0.110 | 0.095 |
| Bernoulli(0.1) | 0.717 | 0.695 |
| Bernoulli(0.25) | 0.374 | 0.384 |
| Markov, stay probability 0.9 | 0.696 | 0.692 |

- G1's figures (0.113 / 0.098 uniform; 0.69–0.71 for the biased families) agree within sampling error.
- Analytic values: |Φ(0.1)| = 0.6986 and |Φ(0.25)| = 0.3658, where Φ(p) = Π_j (1 − p + p·e(2^{−j})).

**Both families checked exhaustively, up to rotation:**
- Family (i), weight ≤ 3 at T = 61 (1,831 classes) and weight ≤ 4 at T = 89 (113,653 classes): min |S|/T = 0.834 and 0.847, both ≥ 0.53.
- Family (ii), runs ≥ 30 (2 and 30 classes): min |S|/T = 0.889 and 0.924, both ≥ 0.73.

**Refutation of alternative (a): SOUND.** For prime T, gcd(2^t − 1, 2^T − 1) = 1 for every t < T.

**"FALSE in any non-tautological reading": GAP, fixable.**
- Family (i) is within Hamming distance T/20 of the period-1 word 0^T, so it satisfies (b) in the Hamming reading.
- Family (ii) satisfies a local reading of (b): most windows are constant, i.e. locally of period 1.
- **Fix:** use words with i.i.d. Bernoulli(1/2 − ε) bits, ε = T^{−η}, η < 1/2.
  - |Φ(1/2 − ε)| = (4/π)·ε + O(ε²). Numerically, |Φ(0.49)|/0.01 = 1.2736 against 4/π = 1.2732.
  - So |S| ≈ (4/π)·T^{1−η}.
  - There are 2^{T − O(T^{1−2η})} such words, and they are essentially random. That defeats every combinatorial reading of (b) at the claim's threshold T^{1−η}.
  - Checked at ε = 0.15: mean |S|/T = 0.215 (T = 61) and 0.209 (T = 89).
- Minor: family (ii) has 2^{T/31 − O(log T)} members, not 2^{T/31 − O(1)}. The entropy count needs H₂(c) < 1/31, i.e. c ≈ 0.0036.

## (2) Theorem I1 and the counting bound: SOUND

- **The inequality.** x_a differs from 0.u_a by at most 2^{−m}, and |e(x) − e(y)| ≤ 2π|x − y|. Average over a. Since Σ_u e(0.u) = 0, |S| ≥ T^{1−η} forces ‖ν_m − U‖₁ ≥ T^{−η}/2 once m ≥ η·log₂T + 4. The converse holds as stated.
- **Numerical check:** 1,032 (word, m) cases with T ∈ {31, 61, 89} and m ≤ 12. Max deviation/(2π·2^{−m}) = 0.178.
- **Counting bound, re-derived.**
  - Split the T cyclic blocks into m classes by a mod m, and drop the one wrapping block per class (O(m/T) in ℓ¹).
  - Each class is n = ⌊T/m⌋ i.i.d. uniform blocks. Bretagnolle–Huber–Carol gives P(‖ν̂ − U‖₁ ≥ τ) ≤ 2^{2^m}·e^{−nτ²/2}.
  - Union over the m classes gives 2^T·exp(−T^{1−2η−o(1)}) for η < 1/3.
  - **Essentially sharp:** the Bernoulli(1/2 − T^{−η}) family above has 2^T·exp(−Θ(T^{1−2η})) members.
  - The bound does not transfer to proper divisors e, as G1 says.
- **Large-subgroup regime: SOUND.** It uses Bourgain–Chang Theorem 4.7 with the strict Σν < C0.
- **The "many prime factors" HYPOTHESIS can be upgraded.** Bourgain–Chang preprint, Remark 4.8 (I checked the text): Bourgain [B3] (J. Anal. Math. 97) proves Theorem 4.7 for arbitrary q, H < Z_q^* with |H| > q^δ, ε depending only on δ, max over units. So T = ord_e(2) ≥ e^δ gives |S| ≤ T·e^{−ε} for every e, with no divisor condition. I did not access the primary paper.

## (3) Proposition O1: SOUND

- Σ_v |Ĝ(v)|^{2r} = f·E_r(G)/T^{2r}. E_r ≥ r!·(T)_r by permutation solutions. The v = 0 term is 1.
- Numerical check, f = 2047 (T = 11) and f = 8191 (T = 13), r = 1..3: the bound holds, with equality at r = 1 (E₁ = T).
- **Conclusion: SOUND for the absolute-value route.** That route gives |Pr(f | m) − 1/f| ≤ (1/f)·Σ_{v≠0} Π|Ĝ(c_i·v)| ≤ (1/f)·Σ_{v≠0} |Ĝ(v)|^R, by Hölder with units permuting v. It cannot give C/f once f > C·T^r/(r!·(1 − r²/T)).
- The signed sum is not bounded by this. But the support fact Pr ∈ {0} ∪ [T^{−R}, 1] is unconditional, and it is the genuine obstruction, as G1 says.
- Heavy-clique arithmetic: f ≈ T^{s/θ} > T^{R/2} for s > θR/2. Correct.

## (4) Hankel barrier, real-valued: GAP at the boundary for even k

I checked Curto–Fialkow's truncated Stieltjes conditions exactly for Y = X − 1 with Poisson factorial moments, k = 1..14: all leading-minor roots, and sample points below, at and above ⌈k/2⌉.

- **Odd k:** feasible iff μ ≥ (k+1)/2, including the boundary.
  - Example: k = 3, μ = 2 gives X = 1 with probability 2/3 and X = 4 with probability 1/3. That is even integer-valued.
- **Even k:** feasible iff μ > k/2. It is INFEASIBLE at μ = k/2 = ⌈k/2⌉.
  - Example: k = 2, μ = 1 forces X ≡ 1, so the variance is 0 instead of μ = 1.
  - For k = 4..14 the range condition fails at μ = k/2.
- All critical roots are integers ≤ ⌈k/2⌉. No feasible point lies below the threshold and no infeasible point above it.
- So "Pr(none) = 0 feasible iff μ ≥ ⌈k/2⌉" holds for odd k only. The infimum is ⌈k/2⌉ in every case.
- **Fix:** state "μ ≥ (k+1)/2 for odd k, μ > k/2 for even k". This agrees with milestone 2's "infeasible at μ = k/2".

## Addendum (a): positive correlation is FALSE: SOUND, reproduced exactly

- Setup: q = 23, q′ = 89, both of 2-order 11; R = 2, with a_i uniform mod 11; n = 53.
- Results: Pr(A23) = 6/121, Pr(A89) = 4/121, Pr(both) = 0.
- So Pr(none) = 111/121 = 0.91736 < 13455/14641 = 0.91899 = Π(1 − Pr).
- Of the 2047 targets, 1,210 have both events possible, and in 1,144 of them the events are disjoint. Both counts match G1.
- I did not recheck the R = 3 and t = 12 counts.

## Addendum (b): exact integer certificates: SOUND

- All four laws (k = 2, 4, 6, 8; N = 60; μ = (k+1)/2) verified in exact rationals:
  - total mass 1, all probabilities positive, support ⊂ [1, 60], so Pr(none) = 0;
  - E[(X)_j] = (60)_j·(μ/60)^j for every j ≤ k. At j = k+1 it fails, as expected.
- k = 2 law (X = 1, 4, 5 with probabilities 817/960, 23/240, 17/320):
  - Pr(A_i) = 1/40 = μ/N with μ = 3/2;
  - Pr(A_i ∩ A_j) = 1/1600 = Pr(A_i)², so pairwise independent;
  - Pr(none) = 0.
- **New rigorous point.** At N = 60, μ = k/2, the real relaxation (Hankel and range conditions) is infeasible for k = 2, 4, 6, 8. So integer infeasibility at μ = k/2 is proved, not just reported by the simplex.
- **GAP (one sentence):** "once total mass exceeds (k+1)/2". The certificates are only at μ = (k+1)/2.
  - Larger mass follows by adjoining genuinely independent events with the same marginals. k-wise independence and Pr(none) = 0 survive; exchangeability is lost but not needed.
  - State this explicitly. The barrier stays a model barrier for class B: it holds for these model events, and the actual class-B events have heterogeneous marginals.

## Reproduction
One script on the referee node covers all items. The exact parts use sympy and fractions; the sums use big-integer residues.
