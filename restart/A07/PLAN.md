# A07 plan: exact minimum budgets beyond 2^35

## Objects
b(n) = min_{p prime, p<=n} s_2(n-p). For odd n: b°(n) = min over ODD primes p<=n of s_2(n-p).

Lemma 0 (reduction, to be PROVED in NOTES.md).
- odd n>=3: b(n) = min(b°(n), s_2(n-2)).
- even n>=4: b(n) = min(1 + b°(n-1), s_2(n-2)).
Proof idea: odd p, n even => n-p odd, s_2(n-p) = 1 + s_2(n-1-p), and p<=n iff p<=n-1.
So everything reduces to E_j := {odd n : b°(n) > j}:
- {n : b(n) >= 4} = {odd n in E_3 : s_2(n-2) >= 4} ∪ {n+1 : n in E_2, s_2(n-1) >= 4}
- {n : b(n) >= 5} = {odd n in E_4 : s_2(n-2) >= 5} ∪ {n+1 : n in E_3, s_2(n-1) >= 5}
For odd n, b°(n) > j iff n-m is composite (or <3) for every even m < n with s_2(m) <= j.

## Target
All of E_2 up to X = 2^40 (stretch 2^41+), exact b° on E_2, hence every n <= X with b(n) >= 4 and the answer to "does any n <= X need 5".

## Implementations (independent code, different algorithms, different primality tests)
- A (C): forward from primes. Segmented odd-only bit sieve on [B-2^K, B+W); covered set = OR over m<2^K (s_2(m)<=2, m even) of the prime bitmap shifted by m (every prime p marks p+m). Survivors: Miller-Rabin, Sinclair 7-base set (deterministic < 2^64) on n - 2^a - 2^b, a >= K.
- B (Python+numba): backward from n. Own byte sieve; per odd n scan m in increasing order with early exit, lookup in window, BPSW (strong base 2 + strong Lucas, Selfridge) beyond the window.
- Cross-check: identical E_2 lists (sha256), identical per-dyadic counts; both against brute force below 10^7.
- Certificates (checker C, gmpy2 + trial division to sqrt): for each n with b(n) >= 4: a witness prime p with s_2(n-p) = b(n), primality proved by trial division; and an explicit nontrivial factor for every n-m, s_2(m) < b(n) (lower bound certificate, independent of the search).

## Structure and model
- Per n in E_2, E_3: residues mod 3,5,7,11,13,17,...,241, mod 2^j, binary shape, which small primes kill which candidates (near-coverings, orders of 2).
- Model: lambda_j(n) = sum over candidates m (s_2(m)<=j) of 2*prod_{q<=Q} [q∤(n-m)]/(1-1/q) / ln(n-m); predict #E_j ∩ [2^k, 2^{k+1}) = sum exp(-lambda_j(n)) (Monte Carlo over n). Validate on E_2 counts, then extrapolate E_3 and E_4 (and check coverings mod small moduli for j=3) to predict finiteness.

## First lemma to check
Lemma 0 plus brute-force agreement below 10^7; then reproduce 2^35 claims (first n needing 4; none needing 5) before going higher.
