# Mersenne targets n = 2^L - 1

z(L) := min number of zero bits of an L-bit prime (2^(L-1) <= p < 2^L). f(2^L - 1) = min_{L' <= L} (L - L') + z(L').

## Table (runs/mersenne_zeros_3000_v2.txt; src/mersenne.py)
2 <= L <= 3000: z(L) = 0 for 17 L (Mersenne exponents), 1 for 2611 L, 2 for 371 L, never >= 3. f(2^L - 1) = z(L) for all.
Rigour:
- lower bounds: every candidate with fewer zeros was shown composite (a failed strong-probable-prime test is a proof);
- upper bounds: witness primes proved for 2630 L: < 2^64 (BPSW, deterministic there), Lucas N+1 with F = 2^b,
  b = lowest zero position > L/2 (p + 1 = 2^b * odd), or a known Mersenne prime (Lucas-Lehmer);
  for the remaining 369 L the z = 1 witness is a BPSW probable prime and a proved z = 2 witness exists.
  So z(L) <= 2 is PROVED for every 2 <= L <= 3000 (CHECKED), and z(L) is exact up to BPSW for 369 values.
First L with z(L) = 2: 15, 23, 27, 37, 39, 43, 55, 58, 63, 71, 79, 82, 91, 95, ...

## Why z(L) = 2 concentrates on L = -1 mod 2^j (PROVED mechanism)
For q_i = 2^{2^i} + 1 (or any prime factor of it), ord(2) = 2^{i+1}. If L = -1 mod 2^{i+1} then
2^L - 1 = 2^{-1} - 1 = -2^{-1} = 2^{2^i - 1} (mod q_i), so q_i | 2^L - 1 - 2^a iff a = 2^i - 1 (mod 2^{i+1}).
For L = -1 mod 2^j the primes 3, 5, 17, ..., q_{j-1} remove every a except a = -1 (mod 2^j): only ~L/2^j one-zero
candidates remain (same Fermat covering as for E_2). Data: z(L) = 2 for 156/187 L = 15 mod 16, 233/374 L = 7 mod 8,
vs 12.4% overall.

## Heuristic
One-zero candidates: ~L, each prime with prob ~ 2 c / (L ln 2) => P(z(L) >= 2) ~ e^{-const}: positive proportion of L.
Two-zero candidates: ~L^2/2 => P(z(L) >= 3) ~ e^{-cL}: z(L) <= 2 for all large L (HEURISTIC), consistent with the
table. So Mersenne targets need at most 2 powers in practice; they are not the hard inputs (those need 4).
