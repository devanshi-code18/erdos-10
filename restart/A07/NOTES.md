# A07 notes: exact budgets beyond 2^35

Notation. b(n) = min_{p<=n prime} s_2(n-p). For odd n: b°(n) = min over odd primes p <= n.
E_j = {odd n >= 3 : b°(n) > j}. Minimum number of powers of 2 (repeats allowed) summing to x is s_2(x) (carrying).

## Lemma 0 (PROVED)
(a) odd n >= 3: b(n) = min(b°(n), s_2(n-2)).
(b) even n >= 4: b(n) = min(1 + b°(n-1), s_2(n-2)).
Proof. (a) p = 2 contributes s_2(n-2), odd p contribute b°(n). (b) p = 2 contributes s_2(n-2). An odd prime p <= n
satisfies p <= n-1; x = n-p is odd, and s_2(x) = 1 + s_2(x-1) since x-1 clears the units bit; x-1 = (n-1)-p.
So the odd primes contribute 1 + min_{odd p <= n-1} s_2(n-1-p) = 1 + b°(n-1). QED
Corollary. {n : b(n) >= 4} = {odd n in E_3 : s_2(n-2) >= 4} ∪ {n+1 : n in E_2, s_2(n-1) >= 4};
{n : b(n) >= 5} = {odd n in E_4 : s_2(n-2) >= 5} ∪ {n+1 : n in E_3, s_2(n-1) >= 5}.
For odd n: n in E_j iff n - m is composite or < 3 for every even m <= n-3 with s_2(m) <= j.

## Computation (CHECKED; commands in REPRO.md)
- Impl A (src/fwd.c): forward. Segmented odd-only bit sieve on [B-2^18, B+W); OR of the prime bitmap shifted by every
  even m < 2^18 with s_2(m) <= 2 (each prime p marks p+m); uncovered n tested on m >= 2^18 by Miller-Rabin with the
  Sinclair 7-base set (deterministic for n < 2^64), Montgomery arithmetic. Exact b° for survivors.
- Impl B (src/bwd.py, numba): backward. Byte sieve of [B-2^21, B+W); for each odd n scan m in increasing order, stop at
  the first prime n-m; m >= 2^21 by Miller-Rabin bases {2,...,17} (deterministic below 3.4e14 > 2^48), 14-bit-chunk
  modular multiplication. Different sieve code, window, scan direction, primality test and arithmetic.
- Brute force (src/ref.py, full sieve): agrees with A on E_1 below 2^22 (128,767 n, exact b°) and on E_2 in [1.1e9,1.3e9].
- A and B agree on E_2 ∩ [3, 2^35) (23 n, identical lists).
- Exact b° of every E_2 member recomputed with gmpy2 (BPSW) in src/post.py.
- Certificates (src/cert.py -> runs/cert_*.txt, checked by src/check_cert.py, pure Python): for each n in E_2,
  the least prime factor of n - m for EVERY even m <= n-3 with s_2(m) <= 2, and a weight-3 witness prime proved by
  trial division. Each line proves b°(n) = 3 and b(n+1) = 4 independently of the search.

## Results (status at milestone 2)
- CHECKED (A and B produce identical lists on every block; brute force agrees where feasible; per-n certificates
  verified two ways, deterministic MR and trial division, by a pure-Python checker):
  E_2 ∩ [3, 2^46) = 5,067 members, all with b°(n) = 3.
- Hence (Lemma 0): no odd n < 2^46 needs 4; the n <= 2^46 needing 4 are exactly N = n+1, n in E_2 (5,067 numbers,
  results/need4_2p46.txt), each needing exactly 4 (min s_2(n-1) = 11); no n <= 2^46 needs 5.
- Counts per [2^k, 2^(k+1)), k = 30..45: 1, 6, 6, 4, 6, 10, 17, 43, 47, 83, 148, 258, 414, 691, 1206, 2127.
  sha256 of the sorted list (newline-joined): 777822afacbf197c65be5b1b8e64f7bb726bda5bba21e51fbb5ca571acc80509.
- Structure (STRUCTURE.md): every member is 255 mod 510 (3·5·17 | n); 90.1% have 257 | n; 641 | n 6x and 65537 | n
  40x over random; low binary digits uniform (chi-square); q | n strongly disfavoured for q with odd ord_q(2).
- Weight-3 margin (CHECKED): every member has >= 414 primes n - m with s_2(m) = 3; min over the block rises to ~800 at k = 44, 45.
- Mersenne targets (CHECKED; witnesses BPSW, ~1/3 proved by N+1): z(L) = min zeros of an L-bit prime is in {0,1,2} for
  2 <= L <= 3000 (17 / 2611 / 371 values); z(L) = 2 concentrates on L = 15 mod 16 (156/187), the same Fermat covering.
  f(2^L - 1) = z(L) throughout.
- Model (MODEL.md): see there.
