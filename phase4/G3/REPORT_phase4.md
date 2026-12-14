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
