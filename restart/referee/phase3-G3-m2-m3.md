# Referee verdicts: G3 milestones 2–3 (Dec 13, private)

Code and run outputs: an internal note.

| Item | Verdict |
|---|---|
| C1 | SOUND |
| C2 | SOUND |
| C3 | SOUND (numbers); source list was incomplete, completed here, maxima unchanged |
| K1 | SOUND |
| K2 | SOUND as a lower bound on provable level; not an upper bound on the true level |
| S2 | SOUND |
| S3 | SOUND conclusion; proof GAP for non-primitive edges, fixable |
| FGKMT range q > 2^{H+1} | SOUND |
| FGKMT range 2H ≤ d ≤ (cH/8)^{3/2} | FALSE as stated (counterexample below); SOUND once q ≥ 4t(t^{1/3}+1) is added |
| Lemma P (a), (b) inequalities | SOUND |
| Lemma P consequence from (b) | SOUND |
| Lemma P consequence from (a), and the √H-window claim | GAP |
| Q2 numerics | Confirmed |

## C1: SOUND
- r_3(β) = Σ_{z∈G} r_2(β − z).
- At most one z has β − z = 0; that term is r_2(0) ≤ d.
- If β ∉ G, all d terms are ≤ R_2; if β ∈ G, the other d − 1 terms are ≤ R_2.
- So r_3 ≤ max(dR_2, d + (d−1)R_2) ≤ d(1 + R_2), using R_2 ≤ d.
- Hence M_3 ≤ (1 + R_2)/d².

## C2: SOUND
- With d ≥ 2H, 2^a + 2^b ≡ 0 would need b − a ≡ d/2 (mod d), impossible since |b − a| < H ≤ d/2.
- a ↦ 2^a is injective on [0, H).
- Fix the last K − 2 exponents. The first two then count pairs in G_H² summing to γ ≠ 0, or give 0 solutions when γ = 0.
- So the count is ≤ H^{K−2}·R_2^{(H)}, and R_2^{(H)} ≤ min(H, R_2).

## C3: numbers SOUND; the stated range "all primitive factors with d ≤ 400" was not fully covered
I recomputed with my own code. Prime lists are checked by probable-prime test, exact ord_q 2 = d, and completeness (Φ_d(2) divided by the primitive part is 1 or the largest prime factor of d). R_2 is counted exactly with big integers.
- **Their 968 primes:** every value agrees with G3's r2.out. Range maxima: 387 (q < d^{4/3}), 56 (d^{4/3} ≤ q < d²), 17 (d² ≤ q < d⁴), 11 (q ≥ d⁴). The histogram matches.
- **Incompleteness of the source data:**
  - A01's factor file has no factorization for 20 values of d: 253, 257, 263, 277, 293, 301, 311, 313, 339, 341, 349, 353, 357, 359, 361, 367, 383, 387, 391, 397 (sympy timeouts).
  - G3's 256-bit code also dropped 6 primitive factors above 2^256 (d = 347–389).
- **Completed set:** I took complete factorizations for the 20 missing d from FactorDB (status FF) and re-verified them myself. Over all 1049 primitive factors with 8 ≤ d ≤ 400:
  - max R_2 = 17 for d² ≤ q < d⁴ (298 primes);
  - max R_2 = 11 for q ≥ d⁴ (492 primes).
  - So the claim now holds for all d ≤ 400.

## K1: SOUND
- |S_h(t2^z)| = |S_h(t)| on the orbit of size T, and Σ_b |S_h(b)|² = mT, so |S_h| ≤ √m.
- Completing the incomplete sum costs ⌊N/T⌋ + 1 + log T. Valid for every odd m.
- Random sanity check over 300 cases: the largest ratio of |Σ| to the bound was 0.32.

## K2: SOUND, with a scope note
- The Fourier identity, Parseval (Σ|φ|² = m/H when ord_m 2 ≥ H) and the error bound max|φ|^{K−2}/H are correct.
- With K1 applied at the reduced denominator, the error is ≪ 1/(m·polylog) for m ≤ H^{2−2/K−ε}.
- This proves Korobov gives level ≥ H^{2−2/K−ε}. It does not prove the true level is at most that.
- §6's phrase "E_K(H) has no level beyond H^{2−} unconditionally" should read "no level beyond H^{2−} is known".

## S2: SOUND
- Reducible over C ⟺ the symmetric 3×3 matrix is singular ⟺ −n(2^{α+γ} − 2^{2β−2}) = 0 ⟺ α + γ = 2β − 2.
- In that case P = n − 2^α(X + 2^{β−1−α}Y)².
- For odd n, P factors over Q ⟺ α is even and n is a square.
- A sympy check of 8 cases matches every prediction, over Q and over Q(√2, √n, i).

## S3: conclusion SOUND; proof GAP, fixable
- The step "any factorization is (aX^{m1} + b)(cX^{m2} + e)" is right only when m1 and m2 are primitive lattice vectors.
- If an edge vector is non-primitive, Ostrowski also allows the smaller summands [0, λm1] + [0, μm2].
- **Fix (S1's Kummer argument):**
  - With A = Y^{m1}, B = Y^{m2}, the polynomial n − c1A − c2B − c3AB is irreducible, since c3n + c1c2 ≠ 0. The curve is rational in A.
  - A has divisor [0] − [∞] and B has divisor [n/c1] − [−c2/c3]; these four points are distinct.
  - So A^{e1}B^{e2} is an N-th power only if N divides both e1 and e2. The Kummer cover is therefore irreducible, and P never factors.
- sympy confirms irreducibility over Q(√2, i) for 5 cases, 3 of them with non-primitive edges.

## FGKMT exclusion ranges
- **q > 2^{H+1}: SOUND.** The sums 2^a + 2^b are distinct positive integers below q, so R_2^{(H)} ≤ 2. C2 applies without needing d ≥ 2H.
- **2H ≤ d ≤ (cH/8)^{3/2}: FALSE as stated.**
  - The Shkredov–Vyugin bound needs q ≥ 4t(t^{1/3}+1), and the fallback "otherwise use the Gauss bound" cannot give ≤ cH when q ≈ d.
  - Counterexample: c = 0.45, H = 22481, q = 2H + 1 = 44963 (2 is a primitive root, d = 2H).
    - The range condition holds: d = 44962 ≤ (cH/8)^{3/2} = 44968.
    - Exact R_2^{(H)}(q) = 11350 > cH = 10116.
    - The pigeonhole bound alone gives ≥ H/2 for every such prime: there are H² ordered pairs, all with nonzero sum, spread over 2H residues.
  - **Correct statement:** add q ≥ 4t(t^{1/3}+1), with t = d for even d and t = 2d for odd d, and use 8(t^{1/3}+1)² ≤ cH. With that, the claim is SOUND.
- **Remark:** F1's aggregate conclusion survives anyway. Each prime with d ≥ 2H costs ≥ log2(2H) bits and covers ≤ H^{K−1}, so together they cover ≤ AH^K/log2 H = o(H^K).

## Lemma P (milestone 3, §4b)
- **(a) SOUND.** Splitting a mod d gives Σ = Σ_r e(t2^r/q)·S_r. K1 applied to S_r with ratio g of order d'' gives the bound.
- **(b) SOUND.**
  - Cauchy–Schwarz gives |Σ|² ≤ d·Σ_r|S_r|².
  - The diagonal contributes H.
  - Coincident pairs (g^j = g^{j'}) number ≤ J²/d'' + J, each contributing ≤ d.
  - For the rest, J_r is non-increasing in r, so each is an initial-segment GP sum mod q' bounded by K1.
- **Consequence of (b): SOUND.** Each term ≤ H^{2−2η}/4 needs:
  - d ≤ H^{1−2η};
  - d'' ≥ H^{2η};
  - d' ≥ √q'·H^{2η};
  - d ≥ √(AH)·H^{2η}·log H.

  These match the stated range.
- **Consequence of (a): GAP.**
  - The first term of (a) is d·J·√q'/d'' ≈ H√q'/d''.
  - The hypotheses only give d'' ≥ H^{2η}, and d'' ≥ d'/d ≥ √q'H^{2η}/d. In the worst case gcd(d, d') ≈ d, so the term is ≈ d·H^{1−2η}.
  - That is ≤ H^{1−η} only for d ≤ H^η, not up to H^{1/2−2η}/(√A log H).
  - The conclusion needs the extra hypothesis d'' ≥ 2√q'·H^η, for example gcd(d, d') ≤ d'/(2√q'H^η).
  - Without it, the uncovered range is H^η ≲ d ≲ √(AH)·H^{2η}·log H, not a window of width H^{O(η)} around √H.

## Q2 numerics: confirmed (Q2 itself stays a HYPOTHESIS)
My own script used 400 random pairs of distinct primes in [H/2, 4H), a 2D FFT over all (t, t') with t, t' ≠ 0, and a direct-summation re-check of every maximiser.

| H | median max\|Σ\|/√H | max | G3's figures |
|---|---|---|---|
| 128 | 2.91 | 4.46 (orders 7, 16) | median 2.95, max 4.4 |
| 256 | 3.06 | 5.30 | median 3.06, max 4.38 |

- At H = 256 the largest value, 5.30, comes from (q, q') = (313, 157) with orders 156 and 52. lcm(156, 52) = 156 < H, so the sum contains a complete joint period (complete-model territory, like G3's outliers).
- Excluding that pair, my H = 256 maximum is 4.11.
- Square-root-scale cancellation (about 3√H) is confirmed.
