# A06 referee checklist (what to attack)

| item | label | depends on | attack points |
|---|---|---|---|
| Lemma A2 (2-avoidance, primes <= 37) | CHECKED: python3 verify_avoid37_pairs.py | — | certificate logic: S1 primes forbid <= 1 member each because bundle sums are distinct mod q |
| Lemma A3, A3_S (3-avoidance; S_16 = primes <= 37 or ord <= 16) | CHECKED: verify_avoid37.py, verify_avoidS.py avoid_k3_D16.json | — | same |
| Rule certificate (3-avoidance, primes <= 101 or ord <= 16; larger sets if run) | CHECKED: python3 avoid_rule.py 101 16 4 60 1600 1 | — | sum of max class sizes < bundle size |
| Lemma R | PROVED | A2 | injectivity of (a1,a2,a3) -> m (distinct residue classes mod M, a3 excluded); parity; n - m > 37 |
| Theorem A* (H_odd, T_0 = o(log^2) => YES(4); OD3) | PROVED | Lemma R | quantifiers: hypothesis is an implication for all large odd n; constants kappa, M independent of n; threshold 2^{4M+10} |
| Theorem A (all n, four powers) | PROVED | A3 | as above |
| Theorem A' (polylog exceptional set => budget 5 + B) | PROVED | block amplification | distinctness and size of n - sum 2^{e_j} |
| Theorem B (two distinct exponents false; Crocker numbers) | PROVED, CHECKED m <= 7 | — | F_j | n - 2^b - 2^c via v_2(c-b) = j < m; proper multiple; rough count via b = c mod M |
| Theorem C (37-sieved random model) | PROVED | Borel-Cantelli | independence over distinct integers |
| Theorem D, D' (relativization; polylog threshold) | PROVED | construction | sparsity count; each of (a)-(g); (g) block argument |
| Prop E (Cramer-in-APs gives c log log n) | PROVED | — | window inside [n/2, n] |
| Prop F, Theorem A*_hyb (large structured primes in the sieve) | PROVED modulo CITED Heath-Brown-Konyagin | HBK (R o R)(y) << |R|^{2/3}, |R|^4 << p^3 | coset reduction to <-1,2>; periodicity counts; sum over orders d <= L |
| Numerics (ratios ~ 1) | CHECKED counts, HEURISTIC reading | family_stats.py etc. | weights (ordered tuples vs sets) do not change ratios |
| Structured local lemma at level L | OPEN | — | — |
