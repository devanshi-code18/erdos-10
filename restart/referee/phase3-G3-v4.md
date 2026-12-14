# Referee verdicts: G3 v4 follow-up (Dec 13, private)

Code and run outputs: an internal note.

| Item | Verdict |
|---|---|
| (1) S3, any edge vectors | SOUND |
| (2) FGKMT range with q ≥ 4t(t^{1/3}+1) | Size condition now carried. Small GAP at the top of the range (constant factor, trivial fix) |
| (3) Lemma P consequence (a), uncovered range, complete-period split | Corrected (a) and the split are SOUND. GAP: the uncovered set as stated omits two pieces |
| (4) SQ(i) top-prime mass, c_A | SOUND, as a necessary level |
| (5) C5 re-run | Confirmed at H = 30 and 60 |

## (1) S3: SOUND
- P̃ = (n − c2Y2) − Y1(c1 + c3Y2) is linear in Y1. It is irreducible because n − c2Y2 and c1 + c3Y2 have no common root: n/c2 > 0 > −c1/c3, and all coefficients are positive powers of 2.
- In C[Y2] the roots 0, n/c2 and −c1/c3 are distinct. So in C(V) = C(Y2), the element Y1^{e1}Y2^{e2} has valuations e1, −e1 and e2 at these three primes.
- It is therefore an N-th power only if N divides both e1 and e2. So Z² maps onto (Z/N)² in C(V)^*/C(V)^{*N} for every N.
- Hence the Kummer cover X ↦ (X^{m1}, X^{m2}) has full degree |det(m1, m2)|. The preimage is irreducible and reduced (étale in characteristic 0), so P is irreducible up to monomial units.
- My earlier sympy run (5 cases, 3 with non-primitive edges) agrees.

## (2) FGKMT range: size condition now carried; small GAP at the top of the range
- The Shkredov–Vyugin hypothesis q ≥ 4t(t^{1/3}+1), with t = d (even d) or 2d (odd d), now matches Shparlinski's Lemma 3 with m = 2. The counterexample is cited correctly.
- **Gap:** the chain "R_2 ≤ 8(t^{1/3}+1)² ≤ cH" does not follow from d ≤ (cH/8)^{3/2}.
  - Example: H = 10^6, c = 0.45, even d = 13340858 at the top of the range gives 8(d^{1/3}+1)² = 453803 > cH = 450000.
  - For odd d (t = 2d) the same d gives 719120.
- **Fix:** state the range as 8(t^{1/3}+1)² ≤ cH, i.e. d ≤ (√(cH/8) − 1)³ for even d, and half that for odd d. This loses a constant factor and changes no conclusion.
- **Nits (outside the five items):**
  - The F1 table row repeats "and for q > 2^{H+1}".
  - The bottom line and §5.2 say "primes q ≥ H² cover O(A·H^{K−1})" without F1's hypothesis d ≥ 2H. Small-order primes with q ≥ H² (Mersenne-type factors) can cover a fraction ≫ 1/H. They belong to the head, i.e. the complete model, and that should be said.

## (3) Lemma P consequence (a): restatement and split SOUND; GAP in the uncovered set
- **Corrected (a): SOUND.** With J ≤ H/d + 1 and d'' ≥ 2√q'H^η:
  - The first term is ≤ (H + d)√q'/d'' ≈ H^{1−η}/2.
  - The second term is ≤ d(1 + log q')√q' ≤ H^{1−η}/2 for d ≤ H^{1/2−2η}/(√A log H).
  - "Automatic for d ≤ H^η" holds for d ≤ H^η/2, since d'' ≥ d'/d ≥ √q'H^{2η}/d (trivial factor 2).
- **Gap: the uncovered set is incomplete.** The stated "H^η ≲ d ≲ √(AH)H^{2η} log H with large gcd" omits:
  - (i) the window H^{1/2−2η}/(√A log H) < d < √(AH)H^{2η} log H for every gcd. Consequence (a) stops at the lower end because of its second term; consequence (b) starts at the upper end because of its third term (H²/d)·√q' log q'. The width is about A·H^{4η}·log² H around √H.
  - (ii) pairs in (b)'s range with d'' < H^{2η}. These have lcm = d·d'' < H.
- The table row "or when gcd(d,d') is small" overstates in the same way: it needs d ≤ H^{1/2−2η}/(√A log H).
- **Q2's formal statement is still correctly scoped:** "outside the ranges where Lemma P applies" includes (i) and (ii). Only the "genuinely open pairs" list and the table row need these added.
- **Complete-period split: SOUND.**
  - a ↦ (2^a mod q, 2^a mod q') has period lcm(d, d'). For lcm ≤ H^{1−ε}, the H terms are uniform on the cyclic subgroup <(2,2)> up to relative error lcm/H.
  - Such frequencies are structured: they go into the complete-model main term, not the error. The sum itself is not small there, which is why they are excluded from Q2.
  - The large-gcd bound lcm = d·d'' < 2A·H^{1+3η} log H is correct.

## (4) SQ(i): SOUND, as a necessary level
- **Mass:**
  - Primes in W above Y0 = 2(A+1)H number at most AH/log2 Y0, so their reciprocal mass is ≤ AH/(Y0 log2 Y0) = A ln2/(2(A+1) ln Y0) ≍ 1/log H.
  - A block of AH bits above Y0 spans AH·ln2 (θ counts in nats), so the top is c_A·H with c_A = 2(A+1) + A ln2. Both correct.
- **"Cannot be union-bounded" is right in the relevant regime:**
  - The union-bound loss is ≤ 0.347·A/(A+1)/ln Y0.
  - A level-z^{2+η} lower-bound sieve outputs ≈ V(z)f(2+η) ≈ η/ln z.
  - So these primes must be sieved whenever η < A ln2/(2(A+1)).
- **Caveat: c_A is not canonical.** The same argument applies to a block at any C·H with C ≲ A ln2/η. So the true cutoff is O_{A,η}(H), and c_A·H is a lower bound for it. All versions equal H^{2+η+o(1)}; no conclusion changes.

## (5) C5: confirmed (own code at H = 30 and H = 60)
My adversary is written independently: greedy initialisation plus coordinate ascent, 8 restarts and then 96 restarts, with every final assignment re-verified by a pure-Python recount.

| H | primes ≤ | optimized, 96 restarts | optimized, 8 restarts | random | Π(1−1/q) | random/opt | G3 optimized |
|---|---|---|---|---|---|---|---|
| 30 | 30 | 0.1963 | 0.1963 | 0.30–0.31 | 0.3159 | 1.54–1.59 | 0.199 |
| 30 | 60 | 0.1448 | 0.1453 | 0.26–0.27 | 0.2676 | 1.82–1.89 | 0.148 |
| 60 | 60 | 0.1724 | 0.1728 | 0.27 | 0.2676 | 1.56–1.57 | 0.173 |
| 60 | 120 | 0.1361 | 0.1368 | 0.23 | 0.2295 | 1.70–1.71 | 0.138 |

- My adversary finds marginally better covers (by about 1–2%), stable under 12× more restarts. All values are inside G3's 0.13–0.20, and the gain over random is about 1.6–1.9.
- **Scope:** C5 is a local-search upper bound on the minimum uncovered fraction over residue choices. It is not a certificate that every assignment leaves ≥ 0.13. The label should read "CHECKED (local search)".
