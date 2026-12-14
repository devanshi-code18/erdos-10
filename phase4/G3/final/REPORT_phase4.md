# G3 phase 4 report: heavy-clique NO constructions (Erdős #10)

[agent], 14 Dec. Labels: CHECKED (two independent codes agree), HYPOTHESIS, DEAD END.

## Setup

- Codes:
  - Code 1, cov.c (C): lexicographic K-subset enumeration and incremental coverage counts. Coordinate ascent over the residues (each prime in turn picks the class hitting the most currently uncovered elements; ties go to the smallest residue), then iterated local search (perturb 25% of residues, re-ascend 2 sweeps, keep the best).
  - Code 2, cov.py (numpy, written separately): itertools enumeration, its own random initialization, plain coordinate ascent.
  - Both evaluate a fixed residue vector exactly. Every C result vector was re-evaluated by the Python code, with exact agreement on all runs (exp: evalcheck_*.txt).
- Element set: K-subsets of [0,H) (distinct exponents), the K-power shifts of an n with H bits; uncovered = no prime class hits it.
- Prime sets ("cliques"):
  - M_T: all prime factors of 2^T − 1, with T = H highly composite (24…120). All orders divide T, so exponents in [0,H) see the complete period. Cost ≈ T bits = H bits.
  - F(Y, θ), Friedlander scale: all primes q ≤ Y with ord_q 2 | lcm(1..⌊Y^θ⌋), θ ∈ {0.35, 0.5} (both > 1/(2√e) ≈ 0.303), Y = c·H, c ∈ {4, 8, 16, 32}. These are 17–27% (θ = 0.35) or 53–64% (θ = 0.5) of the primes ≤ Y.
  - Baselines: B = all primes ≤ Y_b with the same bit cost as the clique (the C5/C6 family), and A2 = all primes ≤ 2H.
- Adversary: the best of 2–3 seeds; ILS with 10–20 perturbation rounds (K = 3, 4), 4–6 rounds (K = 5).

## Verdict

No NO construction comes out of heavy cliques. At every budget K = 3, 4, 5, every bit level (0.6H–23H) and every H tested (36–180 at K = 3, up to 108 at K = 4, up to 90 at K = 5):
- a clique covers no better than ordinary small primes of the same bit cost, and usually 2–34% worse;
- its uncovered fraction is flat in H;
- the adversary's gain over random residues falls or stays flat as H grows.
Nothing grows with H.

## Results (CHECKED: C and Python agree)

1. Clique / baseline ratio of best uncovered fractions, at equal bit cost:

| K | configs (both codes) | H range | ratio, C code | ratio, Python code | \|py − C\|/C (median, max) |
|---|---|---|---|---|---|
| 3 | 112 | 36–180 | 1.002–1.341 (median 1.152) | 0.998–1.329 (median 1.150) | 0.012, 0.090 |
| 4 | 48 | 36–108 | 1.019–1.279 (median 1.105) | 1.014–1.262 (median 1.103) | 0.003, 0.022 |
| 5 | 24 | 36–72 | 1.024–1.180 (median 1.087) | 1.028–1.179 (median 1.086) | 0.001, 0.006 |

Exact re-evaluation of every C residue vector by the Python code: 160 + 108 + 254 = 522 runs, all exact matches.

2. Flat in H. K = 3, c = 16, θ = 0.5 (≈ 11H bits), clique uncovered:
   0.0824, 0.0879, 0.0908, 0.0920, 0.0928, 0.0931, 0.0930, 0.0922, 0.0903 for H = 36, 48, 60, 72, 90, 108, 120, 150, 180.
   Same-bit baseline: 0.0726 → 0.0819. At K = 4 the same row is 0.150 → 0.143 (baseline 0.138 → 0.130); at K = 5 it is 0.183, 0.179, 0.168 (H = 36, 48, 90).

3. Adversarial gain over random residues inside the clique:
   - K = 3, c = 32, θ = 0.5: 4.1×, 3.0×, 2.7×, 2.6×, 2.5× (H = 36 → 90);
   - K = 3, c = 4, θ = 0.5: 1.8–1.9×, flat;
   - K = 4: 1.1–1.3×; K = 5: 1.05–1.15×.

4. Complete-period Mersenne cliques (all primes dividing 2^T − 1, T = H): see the table below.
   - Alone they leave 22–36% uncovered at K = 3, with no trend toward 0.
   - Added to all primes ≤ 2H they improve the uncovered fraction by only 0.3–1 point.

| K | T = H | M_T alone (≈H bits) | all primes ≤ 2H | M_T ∪ primes ≤ 2H |
|---|---|---|---|---|
| 3 | 24 | 0.2584 | 0.1477 | 0.1438 |
| 3 | 36 | 0.2674 | 0.1500 | 0.1424 |
| 3 | 48 | 0.2635 | 0.1450 | 0.1343 |
| 3 | 60 | 0.2487 | 0.1376 | 0.1332 |
| 3 | 72 | 0.2440 | 0.1339 | 0.1298 |
| 3 | 84 | 0.2854 | 0.1301 | 0.1277 |
| 3 | 90 | 0.3597 | 0.1269 | 0.1246 |
| 3 | 96 | 0.2681 | 0.1282 | 0.1194 |
| 3 | 120 | 0.2241 | 0.1241 | 0.1195 |
| 4 | 36 | 0.3206 | 0.2026 | 0.1959 |
| 4 | 48 | 0.3270 | 0.1945 | 0.1880 |
| 4 | 60 | 0.2995 | 0.1857 | 0.1832 |
| 4 | 72 | 0.3031 | 0.1808 | 0.1784 |
| 5 | 36 | 0.3550 | 0.2294 | 0.2234 |
| 5 | 48 | 0.3648 | 0.2212 | 0.2158 |
| 5 | 60 | 0.3284 | 0.2104 | 0.2077 |

5. The local search is (near-)optimal:
   - Exhaustive search over all 5.6M residue choices for M_24 (primes 3, 5, 7, 13, 17, 241) gives minimum uncovered 0.25840 (K = 3), 0.31941 (K = 4), 0.35867 (K = 5).
   - Coordinate ascent + local search reaches exactly 0.25840 and 0.31941, and 0.35874 at K = 5 (3 elements off).
   - The exhaustive code was itself checked against an independent Python brute force on a small instance (K = 3, H = 12, primes 3, 5, 7, 13: both give 56).
   - 40 random restarts per configuration (K = 3, H = 60) spread by only 1–2% between best and median; cliques stay worse than baselines (0.0897 vs 0.0801; 0.1406 vs 0.1362).
   - Exhaustive search over all 1.5·10⁹ residue choices for M_36 (primes 3, 5, 7, 13, 19, 37, 73, 109), K = 3: minimum uncovered 1909/7140 = 0.26737, exactly the local-search value.

6. Theorem-S-shaped sets (F3): head = all primes dividing 2^Q − 1 (Q = 12, 24, 60), tail = primes ≤ 4H with d_q ≥ H^{0.8}, K = 3, 4, H = 60, 90, 120.
   - Survival(head+tail)/survival(head) = 0.645–0.751, against the per-cell union-bound prediction 1 − Σ_tail 1/q = 0.664–0.708.
   - The adversary exceeds the prediction only at H = 60, K = 3 (0.648 vs 0.664), within the finite-H error terms.
   - Head survival decays slowly in Q: 0.318 → 0.276 → 0.249 (K = 3).

## Why cliques do not help (reading)

- Complete period (T ≤ H): the K-fold sums mix over the subgroups. The report's uniform avoidance gives a positive uncovered fraction for every prime set at budget K_univ, and the data show ≥ 0.22 at K = 3 with no decay in T.
- Friedlander scale (common period T = lcm(1..x^θ) ≫ H): most clique pairs still have lcm(d,d') > H. They therefore fall in G1's Q2-mixed/core cases, where short geometric progressions equidistribute (square-root behaviour in the phase-3 data), and the clique acts like ordinary primes.
- Per bit, clique primes are worse than ordinary small primes: requiring a smooth order thins out the small primes, which carry the most coverage per bit (1/(q·log q)).
- So the heavy-clique route to NO is a DEAD END: no gain at any scale tested, and a structural reason why none should appear asymptotically.

## Red-team reviews this phase

- F3 Theorem S: no gap found ([E](5) is a uniform-measure statement; tail step needs only Korobov). Consistent with item 6. Caveat: class (i) is Q ≤ exp((log H)^c) with c < 1/C0, tiny at realistic H; my clique families lie in the excluded middle.
- G2 OC_DENSITY Theorem 1: proof checked line by line, no gap. Numerics from all 11.08M primes ≤ 2·10⁸: S(Y) ≥ 0.0880, 0.0495, 0.0423, 0.0318, 0.0303, 0.0288, 0.0201, 0.0155 for Y = 8, 10, 12, 16, 20, 24, 30, 40 (Y·S ≈ 0.5–0.7; matches G2's values). Partial A_Y(τ) in range (ii) is 0.06–1.3, against the bound 3·log(log τ/log Y + 4 log Y) ≈ 7–9. Cosmetic: Lemma 2(i) needs (log Y)², not (log Y)³.

## Files

cov.c, cov.py (two codes), exhaust.c, primesets.py, mkfried*.py, job.sh, pyjob.sh, evalcheck.sh, analyze.py; logs exp*.txt, py_*.txt, evalcheck_*.txt; sets/; tables_all.md (full tables); rt_review.tgz (G2 numerics code: ords.c, s_of_y.py).
