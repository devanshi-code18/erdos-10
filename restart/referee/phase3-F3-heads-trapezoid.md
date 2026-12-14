# Referee verdicts: F3 final bundle (Dec 13, private)

Code and runs: an internal note.

| Item | Verdict |
|---|---|
| (1) Exact head minima, Λ = 72 and 96 | SOUND. Reproduced exactly by an independent program, so both can be labelled CHECKED (two codes) |
| (2) Trapezoid case: rank-2 trapezoid families factor only if n = 2^e | Statement SOUND. Proof sketch has a GAP: two of its intermediate claims are FALSE (counterexamples below). Corrected proof given |
| (3) Rank-2 identity-family scan | SOUND. Fully re-run, not just sampled, with an independent factoring engine; every count matches |

## (1) Head minima: SOUND (independent exact solver)
My solver is written from scratch in Python/numba.
- **Setup:**
  - Head primes are the prime factors of 2^Λ − 1, factored, multiplied back and checked.
  - The universe is sorted triples with multiplicity weights; the weights sum to Λ³.
  - Primes are split into E (product ≤ ELIM) and X. My splits differ from F3's except at Λ = 60.
- **E-survival:** computed for every r_E by applying the transform (J − I) along each axis of the joint histogram. Spot-checked against direct counts.
- **Candidates and pruning:**
  - Candidates are r_E with Esurv − Σ_X maxkill < incumbent.
  - These are reduced by the doubling symmetry (r → 2r, from shifting every exponent by 1).
  - Each remaining orbit gets a conditional bound from the exact conditional max kills, then an exact branch and bound over X.
  - Every optimum is re-verified by a brute-force recount over all Λ³ ordered triples.

| Λ | head primes | split E (grid) | exact minimum | F3 / A10 | time |
|---|---|---|---|---|---|
| 48 | 9 | {3,5,7,13,17,97} (2.25M), also {3,…,17} | 30946/110592 = 0.279821 | same | 2 s |
| 60 | 11 | {3,…,41} (19.1M), also {3,…,31} | 56428/216000 = 0.261241 | same | 4 s |
| 72 | 12 | {3,5,7,13,17,19,37} (16.3M), also {3,…,19} | 94946/373248 = 0.254378 | same | 4 s |
| 96 | 12 | {3,5,7,13,17,97} (2.25M) | 244270/884736 = 0.276094 | same | 109 s |

- **Minimising set:** exactly one doubling orbit at each Λ. F3's reported argmin residues lie in that same orbit at all four Λ (F3's = 2^j × mine on F3's E primes, for j = 12 (48), 34 (60), 49 (72), 84 (96)).
- **Argmin found (Λ = 96):** 1 mod 3, 1 mod 5, 0 mod 7, 4 mod 13, 1 mod 17, 4 mod 97, 43 mod 193, 240 mod 241, 1 mod 257, 418 mod 673, 1 mod 65537, 65536 mod 22253377. Brute-force recount 244270.
- **Not done:** a second split at Λ = 96 (E = {3,…,17}, 7 X primes) was stopped after about 6 minutes. The first split is complete and brute-force verified. At Λ = 48, 60 and 72 two different splits gave identical results.

## (2) Trapezoid case: conclusion SOUND; proof sketch GAP
- **F3's sketch** (F3_M3, side results):
  - (a) the factor is the full short-edge binomial;
  - (b) this forces b | a with a/b odd, i.e. long/short is an even integer;
  - (c) if n is on the short edge, the signs are incompatible.
- **Counterexamples to (a)–(c), inside F3's own box:**
  - 2 − y2 − 2y1² − y1³y2 = −(y1 + 1)(y1²y2 − y1y2 + 2y1 + y2 − 2). The parallel edges have lattice lengths 2 and 3, and n sits on the short one.
    - The two edge binomials, 2 − 2y1² and −(1 + y1³), share only the root −1.
    - So the factor is not the whole short binomial, the ratio is 3/2, and the signs are compatible.
  - Of the 990 reducible trapezoids in the box, 102 have n on the short edge, and all 102 have long/short = 3/2.
  - A hand-built example outside the box: 4 − 8y1 − y1²y2² − y1⁴y2³ = −(y1y2 + 2)(…).
- **Correct criterion (my proof):**
  - In coordinates (X, W) of the support lattice L, with X along the parallel direction, P = A(X) + W^h X^k B(X). A and B are the two edge binomials, and every vertex lies on one of them.
  - Over (X, W), P is linear in V = W^h X^k, so P̃ is reducible iff gcd(A, B) ≠ 1.
  - If gcd = 1, the cover W^h = −A/(B X^k) is irreducible: A has simple roots, so −A/(BX^k) is not a d-th power for any d > 1. The S1/S3 Kummer step from L to Z² is also full, because the valuations at the roots of A and at 0 are independent.
  - So P is reducible (over C, equivalently over Q, since gcd over Q is nontrivial iff the binomials share a complex root) **iff the two edge binomials share a root ζ**.
  - One edge carries n and −2^α, so |ζ|^{ℓ} = n·2^{−α}. The other carries −2^{β}, −2^{γ}, so |ζ|^{ℓ′} = 2^{β−γ}.
  - Hence n = 2^{rational}, and since n is an integer, n = 2^e. This holds whichever edge carries n.
- **Computational check of the corrected criterion:** all 88 trapezoid families in the box × 64 offsets × 69 values of n = 388,608 polynomials.
  - (FLINT factorisation) reducible ⟺ (FLINT gcd of the edge binomials nontrivial): 0 mismatches.
  - Shared root with n not a power of 2: 0 cases.
- **Fix for F3:** replace the sketch by the linear-in-W argument above. The statement "trapezoid families factor only if n = 2^e" stands.

## (3) Rank-2 identity-family scan: SOUND (full independent re-run)
- **Re-run:**
  - Independent factoring engine: FLINT via python-flint 0.9 (fmpz_mpoly.factor), not sympy.
  - Own family enumeration: 452 rank-2 triples of rows in {0..3}² \ {0}, 64 offsets, the same 69 values of n, i.e. 1,996,032 polynomials.
  - Reducible means more than one irreducible factor, or a repeated factor (content excluded), as in F3's script.
- **Result:**
  - 1179 reducible cases, per-n counts identical to F3's: 2:207, 4:210, 8:207, 9:12, 16:138, 18:9, 25:12, 32:135, 49:12, 64:84, 81:12, 121:12, 128:81, 169:12, 225:12, 289:12, 361:12.
  - 0 reducible cases with n outside {2^e, odd squares, 18}.
- **Cross-check against sympy** (F3's method) on 1800 cases, 1500 random plus 300 random reducible: 0 disagreements.
- **By Newton polygon:**
  - 990 reducible cases are trapezoids, all with n a power of 2.
  - 189 have one point inside the triangle hull or on its boundary; these are the conic cases with odd squares and 18.
  - No parallelogram or general quadrilateral is reducible. That is consistent with G3 S3.
