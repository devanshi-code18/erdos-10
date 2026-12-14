# F4 (phase 3): exact budgets to 2^50, model tests, Lean certificates — milestone 3 (2^50 complete)

Owner: Devanshi Jain. Agent F4, coordinator [agent]. PRIVATE. Status 2026-12-14 01:15Z: [2^47, 2^50) done by both codes.
Extension [2^50, 2^51) running (G1 on both GPUs, then G2; ETA ~08:00Z).

Notation (as A07): b(n) = min_{p <= n prime} s_2(n - p) (repeats allowed, so s_2 is the minimal number of powers);
b°(n) = the same over odd primes; E_j = {odd n >= 3 : b°(n) > j}. Lemma 0 (A07, PROVED): odd n: b(n) = min(b°(n),
s_2(n-2)); even n: b(n) = min(1 + b°(n-1), s_2(n-2)). So N needs >= 4 iff N = n+1, n in E_2, s_2(n-1) >= 4, or N odd in
E_3 with s_2(N-2) >= 4; N needs >= 5 only through E_3 (or E_4).

## 1. Exhaustive counts (CHECKED = two independent codes G1, G2 identical on every 2^44 chunk; positives certified)

| block [2^k, 2^(k+1)) | #E_2 = #N in (2^k, 2^(k+1)] needing exactly 4 | status | primes counted (= pi(2^(k+1)) - pi(2^k)) | sha256 of list |
|---|---|---|---|---|
| 47 | 6,938 | CHECKED | 4,269,555,883,753 OK | 350240d0… |
| 48 | 12,346 | CHECKED | 8,363,243,713,308 OK | aab31467… |
| 49 | 19,904 | CHECKED (+ A07's code A agrees on [2^49 + 3·2^44, +2^40), 31 members) | 16,388,947,026,629 OK | 57a4308e… |

- Every member in blocks 47-49 has b°(n) = 3 exactly (post.c; 39,188 certificates pass the pure-Python checker:
  a factor of n - m for every even m with s_2(m) <= 2 and a weight-3 witness prime). min s_2(n-1) = 12 (block 47), 14 (49).
- Hence (CHECKED): exactly 8,898 + 6,938 + 12,346 + 19,904 = 48,086 integers N <= 2^50 need 4 powers of 2 (all even,
  N = n+1, n in E_2); no N <= 2^50 needs 5 (E_3 ∩ [3, 2^50) = ∅). Full lists: results/E2_lt_2p50.txt (sha256 of the
  newline-joined list 63609434…), results/need4_le_2p50.txt; growth table results/growth.md (local exponent of the
  block counts 0.69-0.86 for blocks 40..49).
- Consistency with A07's Fermat-class codes (CHECKED there): 65535 | n: 6,522 / 11,678 / 18,947 (A07: same three);
  (2^32-1) | n: 13 / 10 / 28 (A07: same).

## 2. New structure: members not divisible by 255 (CHECKED)
Below 2^47 every member is an odd multiple of 255 (A07). Between 2^47 and 2^50 there are exactly three exceptions,
all with 3·5·241·257 | n and 17 ∤ n:
| n | factorization | N = n+1 needs exactly 4 |
|---|---|---|
| 275,984,581,255,575 | 3·5^2·241·257·59,411,893 | LEAN |
| 892,797,182,086,365 | 3^4·5·61·241·257·583,469 | LEAN |
| 949,806,618,679,575 | 3^2·5^2·241·257·68,155,751 | LEAN |
Mechanism (elementary): 3, 5, 257 | n kill every pair 2^a + 2^b with v_2(b - a) in {0, 1, 3} (Fermat collapse); the
level-2 pairs (v_2(b - a) = 2, killed by 17 in the main class) are one third killed by 241 (ord_241(2) = 24,
2^12 ≡ -1 mod 241: kills b - a ≡ 12 mod 24); the other level-2 pairs are composite by chance. The cofactors have
ord_q(2) of size q, so no further structure. A10 had predicted the first non-255 member near 2^(58..62).

## 3. Model tests (HEURISTIC; model/)
Block counts:
| k | observed | A10 model4 (zero-parameter, committed before) | M(Q) on actual n, sum of classes | fits on k <= 46 (power / sqrt / loglog^2) |
|---|---|---|---|---|
| 47 | 6,938 | 7,067 (z = -1.5) | 6,851 ± 245 | 6,439 / 6,493 / 6,516 |
| 48 | 12,346 | 12,300 (z = +0.4) | 11,958 ± 690 | 11,100 / 11,274 / 11,347 |
| 49 | 19,904 | 19,660 (z = +1.7) | 20,527 ± 1,100 | 19,134 / 19,604 / 19,801 |
- Pearson chi^2, blocks 47-49 out of sample: model4 5.6; fitted forms 116-209. Over 34..49 (16 blocks): model4 17.3.
- By class (M(Q) on actual random n of the class, model_class.c; observed in blocks 47 / 48 / 49):
  | class | model 47 / 48 / 49 | observed |
  |---|---|---|
  | 65535 \| n, 65537 ∤ n | 6,453 / 11,330 / 19,500 (± 4-6%) | 6,509 / 11,668 / 18,919 |
  | (2^32-1) \| n | 8.3 / 15.0 / 25.9 | 13 / 10 / 28 |
  | 255 \| n, 257 ∤ n | 389-420 / 613 / 1,001 | 416 / 668 / 955 |
  | inside it: 97 \| n (97 replaces 257 on one third of level 3) | 88 / 146 / 229 | 476 total (model 463) |
  | 3·5·241·257 \| n, 17 ∤ n | 0.070 / 0.108 / 0.145 | 1 / 0 / 2 |
  | rest of 15 \| n, 17 ∤ n | ~0.04 per block | 0 |
  | 3 ∤ n | < 1e-12 | 0 |
  The (2^32-1) class against A07's exact counts for L = 47..62 (model_strata_table.md): model 149,912, observed
  147,546 summed over the 10 modelled blocks, every block within ~15%.
- ANOMALY: the 241-class has 3 members against 0.32 expected (Poisson p = 0.004 before look-elsewhere; ~10 classes
  were tested, so p ≈ 0.04 after). The analogous level-3 replacement (97 | n) matches the model (476 vs 463). Open.
  Test: block 50 (model 0.20 in this class).
- A10's model4 assigned 5.6e-6 per block to the stratum 15 | n, 255 ∤ n: its virtual-residue sampling misses the
  sub-classes 257 | n, 241 | n that carry the mass; evaluated on actual n the stratum has 0.10-0.23 per block at L = 47..50.
- Weight-3 calibration, all members of blocks 47 / 48 / 49 (lam3.c; lambda_3 = M(Q) mean, Q = primes <= 1000):
  r_3/lambda_3 mean 0.99994 / 0.99988 / 0.99979, sd 0.0243 / 0.0238 / 0.0236 (Bernoulli prediction ≈ 0.025),
  min 0.9145 / 0.9095 / 0.8913 (the last is -4.6 sd: the left tail is slightly heavier than the Bernoulli model, as A10
  found at L <= 32). min r_3 = 869 / 919 / 920; mean lambda_3 = 1064 / 1111 / 1157.
- Worst three-power class (A10's minimiser n ≡ 241716034 mod 324429105), block 47 complete (216,900 n): mean r_3
  (weights <= 3) 775.5, min 648 (A10 block 46: 735 / 607); control class 1,219.8 / 1,052. Weight-3 ratio at the class
  minimum: r_3 = 560, lambda_3 = 633 (0.88).
- Prediction for budget 5 (HEURISTIC): in M(Q), every odd n in [2^L, 2^(L+1)) has lambda_3(n) >= sigma · C(L-1,3) ·
  2/((L+1) ln 2) with sigma >= 0.6 for every class of modulus <= 2^L found by A10's adversarial search (sigma ≈ 0.64 for
  the worst class measured above: mean r_3 775.5 vs 1,219.8 in the control class). With sigma = 0.6 and the observed calibration floor 0.89 the model's expected number
  of N > 2^50 needing 5 powers is < 10^-220 (block 50 dominates, lambda_3 >= 1042). The data test the weight-3 tail to
  ~4.6 sd; r_3 = 0 is ~40 sd below the mean. So the prediction is: 5 never occurs, i.e. the answer to Erdős #10 is YES
  with K = 4 (eventual minimal budget 4: odd n 3, even n 4), and the count of N <= x needing 4 keeps growing like
  x^(0.69-0.83) at these scales (local exponents of blocks 47->48, 48->49) (model: x·exp(-Θ((log log x)^2)) asymptotically, A10 P2).
- Budget distribution (CHECKED on windows [2^k, 2^k + 2^30), k = 36..49; model/budget_distribution.md): shares of all n
  with b = 0, 1, 2, 3 at k = 49: 0.0295, 0.4544, 0.4706, 0.0456 (b = 4 only on the E_2 successors). Odd n with b° >= 2
  rises 0.0820 -> 0.0912 (A10 model limit 0.1245).

## 4. Lean certificates (lean/, Lean 4.10.0, --trust=0, no Mathlib; axioms: propext, Quot.sound only)
Generic: F4Generic.lean (`missThree`, `three_powers_miss`, `even_exception_of`), F4Prime.lean (odd trial division
`checkPrimeOdd2`, two-level rows, soundness proved; `needs_exactly_four_odd2`), F4Kernel.lean (`kernel_rfl`: adds
`theorem : lhs = rhs := Eq.refl rhs` so that only the kernel evaluates `lhs`; a composite input is rejected by the kernel,
tested). Per exception: `theorem needs_four_N : ¬ PrimeRepresents 3 N ∧ PrimeRepresents 4 N`.
| N | role | witness p (N - p = 4 powers) | kernel time |
|---|---|---|---|
| 140,743,913,439,496 | first N > 2^47 needing 4 | 2,129,985,799 | 17 s |
| 275,984,581,255,576 | first non-255 | 64,869,758,787,991 | 1,071 s |
| 281,445,091,702,096 | last below 2^48 | 68,139,835,913,551 | 1,106 s |
| 281,477,876,110,126 | first N > 2^48 needing 4 | 751,915,309 | 11 s |
| 562,855,812,852,556 | last below 2^49 | 140,643,213,568,843 | 1,516 s |
| 562,990,858,598,866 | first N > 2^49 needing 4 | 6,478,330,321 | 18 s |
| 892,797,182,086,366 | second non-255 | 47,822,496,140,509 | 950 s |
| 949,806,618,679,576 | third non-255 | 105,381,554,329,879 | 1,360 s |
| 1,125,878,963,888,206 | last N <= 2^50 needing 4 | 140,716,545,400,909 | 1,539 s |
All nine audited (lean/axioms_f4.txt): each `needs_four_N` depends on [propext, Quot.sound] only. The first N needing 4
overall (1,117,175,146) is in the repo's FirstFour.lean. Reproduce: `bash lean/check_f4.sh <lean 4.10.0> <repo>/lean`
(an end-to-end re-run with this script is in progress; the first six modules already pass again).

## 5. Codes (src/)
| code | sieve | window stage | large m | primality | arithmetic |
|---|---|---|---|---|---|
| G1 g1.cu (GPU) | odd-only BIT map, contiguous 2^28 segments with a carried 2^19-bit window; 3..31 by two periodic patterns, 37..2^18 in shared-memory tiles, larger by global atomicAnd with persistent offsets | word-parallel AND over the 190 even m < 2^20, s_2(m) <= 2 (funnel shifts) | every m >= 2^20 on the survivors, 24-prime residue filter | strong base 2, then Sinclair 7-base Miller-Rabin (deterministic < 2^64) | 64-bit Montgomery |
| G2 g2.cu (GPU) | BYTE map, each 2^25 segment re-sieved with its window; primes < 2^17 in 64 KB shared chunks (first multiple by 64-bit division per chunk), larger by atomic byte clears, first multiple recomputed per segment (double reciprocal) | per-n BACKWARD scan in increasing m, early exit (4 n per thread, first 56 m from shared memory) | every m >= 2^20, decreasing top bit, 10-prime residue filter | BPSW (strong base 2 + strong Lucas, Selfridge A) | double-precision mulmod (valid < 2^51) |
| post.c (CPU) | — | re-verifies membership with a factor of n - m for every weight <= 2 m (trial division, Pollard-Brent) | exact b°(n) over all weight-3 m; r_3(n) | Sinclair MR, 128-bit | __int128 |
| check_cert.py | pure Python: the factor divides n - m for every weight <= 2 m; weight-3 witness prime by deterministic MR (--td: trial division) | | | | |
| g1d.cu | G1 restricted to m in {0} ∪ {2^a}: exact E_1 counts (budget distribution); reproduces A07's 44,038,051 on [2^36, 2^36+2^30) | | | | |
Validation before production: G1 reproduces A07's complete list below 2^47 (8,898, sha256 f5af43d9… = A07's); G2 matches
on [2^30, 2^37) and [2^42, 2^44); prime counts equal pi(2^36) - pi(2^30), pi(2^37) - pi(2^30), pi(2^44) - pi(2^42) and
every production block. Per chunk the codes agree on the member list, the prime count and the number of n left after the
window. A07's code A (third, independent) agrees on [2^49 + 3·2^44, 2^49 + 3·2^44 + 2^40). Throughput: G1 ~1e11, G2 ~4e10
numbers/s per A100.

## 6. Also running
- 65535 | n in [2^52, 2^53) with A07's class codes: fclass (code A) finished: 83,628 members, all b° = 3 (model 82,350 ±
  3,000); fclass_b (code B) running for CHECKED.

## Not done
- Nothing above 2^50 yet: [2^50, 2^51) is running with both codes (G1 first). The 241-class anomaly is unexplained.
