# F3 red-team: X1's fixed-gap MS♮ (an internal note)

Private. I acted as independent adversary to referee [agent].

## Verdict
**I found no flaw that breaks the argument.** The freezing device avoids the milestone-5 failure; it does not quietly reintroduce it. Six minor points are listed below. None changes the conclusion. I did not re-read the cited theorems' sources this round.

## Why the M5 failure does not recur
M5's failure came from performing local deletion IN THE BOX. There, Cov(1_F, 1_{B_q}) becomes the box-transfer discrepancy of a prefix event F whose period is ≫ E.

X1 never does that. The box enters in only two ways.
1. **Nonmixed means, termwise.**
   - Every weight monomial x_{S′} has period lcm(d_q) ≤ Π q ≤ H^a with a < 1/2. This holds for unbounded degree, by (3).
   - Head events enter only through the S′ sandwich, whose monomials have periods M_j ≤ H^{o(1)} (c′ < 1/3).
   - Box versus U total variation is ≤ K·H^{a+o(1)}/E per term. Over ≤ H^a supports and coefficient mass H^{o(1)} the total is H^{2a−1+o(1)} = o(1/log H).
   - All deletion (the G → G_S step and (4), (5), (7)) is done in U, where outside-block conditioning is exact CRT.
   - This is exactly the "small-period brackets" direction of my M5 reduction. X1 builds the brackets directly instead of deleting in the box.
2. **Mixed tail counts by short-sum Fourier, (6).**
   - The error is ≤ max over ξ with ξ_J ≠ 0 of Π_j|φ_j(ξ)|. I checked the normalization: (N_J·Πq)^{−1} times at most N_J·Πq terms. So the bound is uniform in the number of middle factors.
   - The frozen modulus M collects only the active small primes (product ≤ H^{η/4}, by the second cutoff) and at most B_1 = ⌈a/ω⌉ large primes, each of relative order < H^χ. So M < H^{η/2}, never the full middle period.
   - The remaining conductor has at most r + B_1 prime factors (a fixed number, so Bourgain–Chang's ε is fixed). Each local order of 2^M is ≥ H^{min(χ, η/2)}, and the progression length is ≥ H^{1−η/2}.
   - Tail primes are never frozen. So even tail orders dividing the middle lcm keep a relative order ≥ H^{η/2}. That is why the near-middle-tail (HS) issue from my S‴ is not needed here.
   - The head enters through the sandwich applied cell by cell, and through restoring G using cells mod d_p ≤ Z.

## Steps checked line by line (all OK)
- **Bracket identity (2):** least-hit identity with neighbour removal; 0 ≤ R(V) ≤ Σ over edges of x_{pq}; the sign bookkeeping for lower/upper and the corrections at odd/even prefixes; the subtraction of bad singletons.
- **Level (3):**
  - total product ≤ D_0·X² < H^a;
  - small product ≤ D_s·x² < H^{η/4}, which needs ω < η/32;
  - untested leaves are bounded via β ≥ 1;
  - an untested small prime after a tested large prime has d_small = 1.
- **Monomial uniqueness:** the correction pair is the two smallest primes. So coefficients are ±1 and there are ≤ H^a monomials.
- **Reference:**
  - The graph tree's retained prefixes are the independent retained prefixes of the standard tree, so the dropped mass is ≤ Π(1+1/q)·Σ_{edges} 1/(pq).
  - Global-gate omissions are a subset of the ordinary β-sieve omissions.
  - Small-gate omissions, with S_h fixed, are a subset of a pure small-gate tree's omissions, which gives the factor (bη/ω)².
- **(5):**
  - U(x_S) = p_S(1 + O(1/Z)) via BGK, using R_q ≥ √d_q > q^{1/(2b)}.
  - G_S is outside-measurable.
  - (4) holds: the strong tests satisfy Π gcd | d_p, so at most 3 are strong and Π q < d_p^{4b}; weak cosets have order ≥ d_q^{1/4}; the dense case uses the ≤ 4-prime Fourier rule; the sparse case uses atom exponent D_h > 4b + 4.
  - Σ|S|p_S·Δ = o(1/log H) needs B > 3. B > 10 was stated.
- **(7):** Θ is outside-measurable and nonnegative after averaging the lift, so U(Θx_S) ≪ p_S·U(Θ).
- **K-ordering:**
  - The head constants are uniform in K ≥ K_0, because conditioning on the extra exponents only shifts the targets and (2) is uniform in the targets.
  - c, C′, then η, ω, χ, B_1, then the Bourgain–Chang ε, then K.
- **Final Bonferroni:** for even j use 1_G·1_Mid·C(X,j) ≥ 1_G·w^−·C(X,j); for odd j use w^+. This gives ≥ cΠ·(7/8)η − κΠ·S_o with S_o ≤ 1/(2η), positive for the chosen κ = cη²/[4(C′+1)].

## Minor points (no effect on the conclusion)
1. "At most four strong tests" should read "at most three". The product bound Π_{C_p} q < d_p^{4b} is correct as stated.
2. The fundamental-lemma citation points to a readpipe mirror of Tao's Notes 4. Cite Friedlander–Iwaniec, Opera de Cribro Lemma 6.3 (or Iwaniec–Kowalski Lemma 6.3). Also state the dimension condition for g = 1/p on a subset, which follows from Mertens.
3. (6) should state explicitly that the absorption procedure is done per exponent j with its own cell modulus M_j, and that the bound is the maximum over sub-progressions mod M.
4. Bourgain–Chang CRAS Thm 2.5 hypotheses (1)–(2): the large-prime condition holds because every conductor prime is ≥ H^{min(η,ω)} against conductor ≤ H^{a+r+o(1)}. Worth stating, and worth citing GAFA Cor 4.5 (C0 = r + B_1 + 1) as the version that needs no large-prime condition.
5. Head sandwich uniformity: P_± is rebuilt for each G_S (the set of deleted head tests depends on S). The text says the construction is uniform in the deleted subset. A one-line justification would help: the CNF size Z^{O(1)} and ε = (log H)^{−8} do not depend on the subset, so k and the M_j bounds are uniform.
6. Not checked by me: the exact statements of the cited theorems. That applies to BGK as used for two-sided coset atoms 1/q + O(q^{−3}), and to [B3] via Kim's Thm 2.3.

## Consequence if the referee concurs
With S′/S″ (refereed), this gives unconditional modular NC_K at some fixed (ineffective) K. That is a non-covering result only: no covering construction with ∏P ≤ 2^{AH} blocks budget K. It says nothing about primes.
