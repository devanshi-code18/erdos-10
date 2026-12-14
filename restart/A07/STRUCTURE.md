# Structure of E_2 ∩ [3, 2^46)  (N = 5067; CHECKED by A, exact)

## Fermat covering level
- n = 255 mod 510 (3·5·17 | n): 5067/5067
- 257 | n (so 65535 | n): 4564/5067 = 0.9007
- 65537 | n: 3 (random-n expectation 0.08)
- 641 | n: 45 (random 7.9);  6700417 | n: 0
- 641·65535 | n: 43

## Other small primes q: share with q | n vs 1/q (q | n kills no weight-2 survivor of the Fermat class)
- q=7: 0.0126 vs 0.1429
- q=11: 0.0270 vs 0.0909
- q=13: 0.0272 vs 0.0769
- q=19: 0.0286 vs 0.0526
- q=23: 0.0259 vs 0.0435
- q=29: 0.0209 vs 0.0345
- q=31: 0.0195 vs 0.0323
- q=37: 0.0180 vs 0.0270
- q=41: 0.0180 vs 0.0244
- q=43: 0.0189 vs 0.0233
- q=47: 0.0140 vs 0.0213
- q=73: 0.0101 vs 0.0137
- q=127: 0.0055 vs 0.0079
- q=241: 0.0047 vs 0.0041
- q=331: 0.0024 vs 0.0030

## Residues mod 2^j (binary low bits): chi-square vs uniform over odd classes
- mod 2^2: chi2 = 0.8 on 1 df
- mod 2^3: chi2 = 1.6 on 3 df
- mod 2^4: chi2 = 10.2 on 7 df
- mod 2^5: chi2 = 18.8 on 15 df
- mod 2^6: chi2 = 35.2 on 31 df
- mod 2^8: chi2 = 125.6 on 127 df

## Binary shape
- mean s_2(n)/bitlength = 0.5244; min s_2(n) = 12; max = 32
- min s_2(n-1) = 11 (>= 4, so b(n+1) = 4 for all), min s_2(n-2) = 12
- longest run of 1s: mean 4.91, max 21

## Fermat-factor divisibility per block [2^k, 2^(k+1)) (exact)
| k | #E_2 | 65537 \| n | 641 \| n | 274177 \| n | 6700417 \| n |
|---|---|---|---|---|---|
| 30-39 | 223 | 0 | 0 | 0 | 0 |
| 40 | 148 | 0 | 1 | 0 | 0 |
| 41 | 258 | 0 | 3 | 0 | 0 |
| 42 | 414 | 1 | 4 | 0 | 0 |
| 43 | 691 | 0 | 7 | 0 | 0 |
| 44 | 1206 | 2 | 12 | 0 | 0 |
| 45 | 2127 | 0 | 18 | 0 | 0 |
65537 | n: 5544802777845, 23489176136355, 29973607459575.
