# A07 final report: exact budgets beyond 2^35

b(n) = min_{p <= n prime} s_2(n-p); b°(n) = same over odd primes; E_j = {odd n : b°(n) > j}.

## Lemma 0 (PROVED, NOTES.md)
odd n: b(n) = min(b°(n), s_2(n-2)); even n >= 4: b(n) = min(1 + b°(n-1), s_2(n-2)).
So the n needing >= 4 are {n+1 : n in E_2, s_2(n-1) >= 4} ∪ {odd n in E_3 : s_2(n-2) >= 4}; needing >= 5 comes from E_3, E_4.

## CHECKED (two independent implementations + certificates; REPRO.md)
- A (C, forward: sieve + shifted OR + 7-base MR) and B (numba, backward scan + MR{2..17}, own sieve) give identical
  E_2 lists on every dyadic block up to 2^47.
- E_2 ∩ [3, 2^47) has 8,898 members, all with b°(n) = 3 (exact b° recomputed with GMP BPSW; certificates: least prime
  factor of n - m for every even m <= n-3 with s_2(m) <= 2, plus a weight-3 witness prime proved by trial division;
  verified by a 100-line pure-Python checker, both by deterministic MR and by trial division).
- Hence exactly 8,898 integers N <= 2^47 need 4 powers (all even, N = n+1; min s_2(n-1) = 11), and no N <= 2^47
  needs 5. First: 1,117,175,146 (confirms the earlier run). Lists: results/need4_2p46.txt, results/need4_2p47.txt.
- Counts of E_2 (= counts of N needing 4) per block [2^k, 2^(k+1)):
  k = 30..46: 1, 6, 6, 4, 6, 10, 17, 43, 47, 83, 148, 258, 414, 691, 1206, 2127, 3831.
- Structure (STRUCTURE.md): all members are 255 mod 510 (3·5·17 | n); 90.1% have 257 | n; 641 | n in 45 (6x random),
  65537 | n in 3 (40x), q | n strongly disfavoured for q with odd ord_q(2) (7: 1.3% vs 14.3%); residues mod 2^j and
  binary shape indistinguishable from random (chi-square). Covering pattern: the Fermat covering
  n = 0 mod 2^{2^j} - 1 kills every pair 2^b(1 + 2^h) with 2^j ∤ h (PROVED divisibility fact); the remaining
  ~k + k^2/2^{j+1} candidates are composite "by chance".
- Fermat classes far beyond (FERMAT_CLASS.md; two independent class codes, identical output, each validated against
  the full search): all odd n < 2^63 with (2^32-1) | n: 224,856 members of E_2, all b° = 3 (min s_2(n-1) = 31, so
  each n+1 needs exactly 4); all odd n < 2^52 with 65535 | n: per block k = 46..51: 3563, 6522, 11678, 18947, 30379, 50309
  (121,398 in [2^46, 2^52)), all b° = 3. No member of either class needs 5.
- Weight-3 margin: every member has >= 414 representations with s_2(m) = 3 (min ~800 at k = 44, 45).
- Dense check: E_1 ∩ [2^36, 2^36 + 2^30) = 44,038,051 (density 0.0820 among odd n).
- Mersenne targets: z(L) = min zeros of an L-bit prime; z(L) <= 2 PROVED for 2 <= L <= 3000 (z = 0: 17 L, 1: 2611, 2: 371;
  exact except 369 L with a BPSW-only one-zero witness); f(2^L-1) = z(L). z(L) = 2 for 156/187 L = 15 mod 16 (PROVED
  mechanism: Fermat covering of the one-zero candidates). MERSENNE.md.

## HEURISTIC (MODEL.md)
- Bernoulli sieve model (independent survivors, sieve level Q >= 1000) reproduces every block k = 36..45 within ~10%,
  blind predictions committed before the runs: k = 44: 1199 vs 1206; k = 45: 2089 vs 2127; k = 46: 4042 vs 3831;
  class (2^32-1) | n, k = 49..62 and class 65535 | n, k = 46..51: within ~10% of every block.
  Poisson variant fails (Q-dependent). Dense regime: E_1 density 0.087 predicted vs 0.082 observed.
- #E_2 ∩ [x, 2x] = x exp(-(c + o(1)) sqrt(log x)), fitted ln density = -6.65 - 2.94 sqrt(ln x) for k = 48..200; local
  exponent 0.71 at 2^50 rising to 0.91 at 2^200. So infinitely many n need 4 (known), density -> 0 (answers Erdős's
  positive-density question negatively in the model), count far above the proven x^{1 - O(logloglog x / loglog x)}.
- Budget 4 (E_3): best congruence class (greedy and simulated annealing over residues mod all primes <= 1000 and all
  q < 2^40 with ord_q(2) <= 90) keeps >= 2,800 of 14,192 weight-3 candidates at k = 44; model count of that class
  2^-974 per block (2^-1050 at k = 46, 2^-1740 at k = 60). Prediction: E_3 empty, no n >= 2 ever needs 5;
  the minimal eventual k in Erdős #10 is 4 (k >= 4 is proved via Crocker / Ding-Sun-Zhao).

## Not done
- Full search of the block [2^47, 2^48): both codes were half way when the node was reclaimed; not rerun.
- z(L) for 3000 < L <= 4096: lost with the node; not rerun.

## DEAD END / limits
- The model is not a proof: E_3 emptiness beyond the range is a probabilistic prediction. The certificates prove each
  listed N needs exactly 4; completeness of the list rests on the two exhaustive searches.
