# Referee guide (A10)

Build: `python3 -m ziglang cc -O3 -march=native -pthread <file>.c -o <name> -lm` (ziglang from pip). Python 3.12 + sympy, numpy.

## PROVED claims and what they use
| Claim | File | Uses |
|---|---|---|
| Lemma 1, Lemma 2, Cor. 2' | barriers.md | counting only |
| Y1 (a)-(f) | barriers.md | Lemma 1, Cor. 2'; (f) entropy bound sum_{i<=cb} C(b,i) <= 2^{H(c) b} |
| Y2 | barriers.md | Bertrand; Rosser–Schoenfeld pi(2x)-pi(x) > 3x/(5 ln x), x >= 20.5 |
| Y2(r) | barriers.md | Bertrand iterated; Chebyshev bounds |
| Y3 | barriers.md | Brun–Titchmarsh (Montgomery–Vaughan form); P/phi(P) << log log |
| N1 | barriers.md | Iwaniec 1978 Jacobsthal bound (cited) |
| N3(i), N3(ii) | barriers.md | elementary; Kummer–Dedekind. N3(iii) is VACUOUS (stated there) |
| N4 | barriers.md | elementary |
| N5 | barriers.md | N3(i)-type counts; #{d : phi(d) <= X} = O(X); CHECKED constants below |
| N6 | barriers.md | finite Fourier on prod Z/q; Kolmogorov–Rogozin |
| N7 | barriers.md | implication; cites prior run's bounded-powers sieve theorem and Gallagher 1975 |
| M0, M1, M2 | MODEL.md | Borel–Cantelli, independence of disjoint candidate sets; M1/M2 use CHECKED local minima |
| f(even n) = 1 + f(n-1) unless p = 2 | MODEL.md | elementary |
| eventual budget >= 4 | MODEL.md | Crocker 1971 / Ding–Sun–Zhao (odd composite n not p+2^a+2^b, equal exponents allowed) + reduction |

## CHECKED numbers and commands (run in code/)
| Number | Command |
|---|---|
| odd n < 2^36 with f = 3: 1,6,6,4,6,10 (L=30..35), none f >= 4 | `./fodd 36 170 3` |
| n ≡ 0 mod 255, L=36..40: 17,43,47,83,148 | `./fclass L 255 170` |
| local minima (e.g. {3,5,17,257}: k=2 0.1250, k=3 0.8203) | `./localmin k q1 q2 ...` (brute-force cross-check for {3,5,17}) |
| prime-power-order bound 0.6816 (T=64), 0.6788 (T=128) | `python3 ppgroups.py 64`, `python3 ppgroups.py 128` |
| N5: s_G = 4107/13824 (k=3), 132552/331776 (k=4) | `KK=3 python3 cyclo_exact_k.py 2 3 4 6 8`, `KK=4 ...` |
| N5: kappa_3(d) upper bounds d <= 243 | `./kappa3 400` (grid with neighbourhood sums; matches exact for d <= 10) |
| N5: U_5 = 0.7694 | `python3 kappa_exact.py 5 30` |
| Mersenne-Fermat one-zero primes | `python3 mersenne_onezero.py 11` |
| model block counts | `./model4 Lmin Lmax step S threads 1000 200 1000000` |
