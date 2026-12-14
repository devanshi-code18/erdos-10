# A03 report: sieve and the almost-prime version of Erdős #10

Question (brief): fixed k, r with every large n in P_r + {s : s_2(s) <= k}? Minimize r; map where parity blocks r = 1.
Constants c below multiply log n / log log n. Details and proofs: RESULTS.md.

## 1. Sieve verdict (DEAD END for fixed k, r; PROVED barrier)
- B1-B3: |A| <= (log_2 n + 1)^k; integrality forces level D < 4|A|; any certificate built from divisors <= D has
  r >= log n/log 2D - 1. So every sieve gives r >= (1/k - o(1)) log n/log log n. This is the sieve limit from sparsity,
  reached long before parity.

## 2. What is provable at fixed k (PROVED)
- T1: c = 1 for Omega with k <= 2 (k = 1 for odd n) by plain averaging, no sieve.
- T2: c = 1/2 for omega.  T3: c = 1/C for omega with k >= k_0(C) (Bourgain's short-orbit bound, Kurlberg Thm 5.1).
- Omega with c < 1 is blocked by prime powers p^j | n - s, log n < p <= (log n)^C (stated input: k-fold sums of
  {2^a : a <= log_2 n} equidistributed mod p^2 for such p).

## 3. Lower bounds on the budget (PROVED by machine-verified coverings)
- C1/C1': one power fails for P_2 and for P_3 infinitely often (2-fold and 3-fold coverings by classes mod ord_p(2)).
- C3: two powers fail for P_2 infinitely often (joint covering, 47 primes; exact reduction: n = 0 mod 4 fails iff
  n - 1 and n/2 - 1 are both one-power exceptions). C4: the same reduction for P_R with two powers (copies with demands
  R, ..., 1). HYPOTHESIS: k <= 2 fails for every fixed r; k >= 3 is necessary for any fixed-r statement.
- Data (CHECKED, exhaustive below 2^32, two independent programs): two powers fail for P_2 at 2,172 n (first 9,477,072);
  three powers give P_2 for every n < 2^32; one power gives P_3 for every odd n < 2^32 (132,822 need exactly 3).

| r | k needed infinitely often (proved) | enough below 2^32 (checked) |
|---|---|---|
| 1 | >= 3 (Crocker) | 4 (prior, to 2^35) |
| 2 | >= 3 (C3) | 3 |
| 3 | >= 2 (C6, trivial for even n; C1' for odd n) | 2 |
- C6: k = 1 admits no fixed r at all (n = 0 mod 2^R, 2-adic). For odd n and k = 1, r >= 4 (C1').
- C5: a k = 3 obstruction for P_2 needs a Crocker-type exception m = n/2 - 1 and a two-fold P_2 exception N = n - 1
  at once; the Fermat device serves only one of them, so a genuine two-exponent covering is needed. OPEN; none < 2^32.

## 4. Where parity enters (the r = 1 map)
1. Fixed k: parity is never reached: level 4|A| = (log n)^{O(k)} vs roughness n^{1/2} needed for primes.
2. k = theta log_2 n: |A| = n^{H(theta)}. Conditional on Type I level |A|^{1-eps} for the digit set (HYPOTHESIS;
   unproved past the interval level n^theta), Richert weights give P_3 once H(theta) > 1/2 (theta > 0.11); parity then
   blocks r = 1 (Type I data cannot separate A from {a : lambda(a) = -1}); a Chen-type P_2 needs Type II information,
   i.e. primes in n - S (A04/A05 territory).
3. Any r = 1 argument must be pointwise in n and prime-specific (sum_{s in S_k} Lambda(n - s) > 0). Equidistribution of
   S_k mod p is impossible for p > |S_k|, and D1 (block amplification, valid for any remainder property) shows the
   every-n statement is equivalent to a polylog exceptional set. A02's almost-all P_2 result is consistent with B2/B3
   (it pools over exceptions); variance-over-targets cannot pass X/(log X)^{h-O(1)} at fixed budget h (D3, heuristic).

## Files
RESULTS.md, prk.c, p2seg.c (exhaustive data), cover.py, rcov.c, cert3.py, jointcov.py, jointcrt.py, jcov.c,
certificates cover_M1440_R2*.json, cover_M1441440_R3.json, jointcov_M5040*.json.
