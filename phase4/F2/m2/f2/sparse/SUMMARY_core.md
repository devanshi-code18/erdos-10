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
