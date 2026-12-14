# Sparse-prime computation: primes with few zeros / few ones at every bit length

Range: L = 3..6000, 5998 lengths, missing: []

z(L) = min number of zeros of an L-bit prime; w(L) = min number of ones.

- z distribution: {0: 19, 1: 5200, 2: 779}; max z = 2
- w distribution: {2: 4, 3: 5173, 4: 821}; max w = 4
- z(L)=0 (Mersenne primes 2^L-1) at L = [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423]
- w(L)=2 (Fermat primes 2^(L-1)+1) at L = [3, 5, 9, 17]
- number of L with z(L) >= 2: 779 (13.0%); with w(L) >= 4: 821 (13.7%)
- f(2^L - 1) = min_m (L-m)+z(m) distribution: {0: 19, 1: 5200, 2: 779}  (so f(2^L) = f(2^L-1)+1 <= 3)
- L mod 4 among z>=2: {0: '11/1500', 1: '76/1499', 2: '32/1499', 3: '660/1500'}
- L mod 3 among w>=4: {0: '312/2000', 1: '211/1999', 2: '298/1999'};  L mod 4 among w>=4: {0: '43/1500', 1: '590/1499', 2: '43/1499', 3: '145/1500'}
- total 1-zero primes found: 23021; total 3-one primes: 17507

## Model comparison (Cramér with local factors at odd primes < 2000, model.py)

```
bin        sumE1  obs#1zero  pred#L(z>=2) obs#L(z>=2) | sumE3 obs#3one pred#L(w>=4) obs#L(w>=4)
    3-  100    332.7      327       23.2         14 |    261.9     276       22.3          9
  101-  500   1553.5     1516       52.3         50 |   1184.1    1149       53.4         49
  501- 1000   1950.7     1918       62.0         67 |   1481.3    1525       66.4         65
 1001- 2000   3920.0     3884      123.1        133 |   2971.8    2867      132.1        140
 2001- 4000   7843.2     7608      244.1        251 |   5945.5    5911      265.1        273
 4001- 6000   7854.4     7768      243.9        264 |   5949.7    5779      264.2        285
```

Predicted totals: 1-zero primes 23,454 vs observed 23,021 (−1.8%); 3-one primes 17,794 vs 17,507 (−1.6%); lengths with z>=2: 748.6 vs 779; with w>=4: 803.5 vs 821. The Mersenne exponents found (z=0) are exactly the known ones up to 6000, and w=2 occurs exactly at the Fermat primes 5, 17, 257, 65537 (L = 3, 5, 9, 17): independent sanity checks of the search.

Cross-check (code B, pure CPython, own BPSW and trial division, no gmpy2): all 5998 witnesses re-verified (exact length, claimed number of zeros/ones, BPSW probable prime); for every L <= 2500 all candidates with fewer zeros (resp. ones) re-scanned and found composite, and the counts c1zero, c3one recomputed: 0 mismatches (crossB_full.out).
