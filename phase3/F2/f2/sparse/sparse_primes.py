#!/usr/bin/env python3
"""Primes with few binary zeros / few binary ones, per exact bit length L.  (Code A, gmpy2)

For each L:
  z(L) = min #zeros over L-bit primes (k = 0,1,2,... zeros, stop at the first k with a prime),
  w(L) = min #ones  over L-bit primes (k = 2,3,4,... ones),
  c1zero = number of L-bit primes with exactly one zero (full scan),
  c3one  = number of L-bit primes with exactly three ones (full scan),
  one witness for each minimum.
Compositeness is rigorous (trial division / Miller-Rabin witness). Primality of
reported primes is BPSW probable-prime (gmpy2.is_bpsw_prp) plus 10 MR rounds.
Output: one JSON line per L.
"""
import json, sys
from itertools import combinations
from multiprocessing import Pool
import gmpy2

SMALL = [p for p in range(3, 2000) if gmpy2.is_prime(p)]
SMALLPROD = 1
for p in SMALL:
    SMALLPROD *= p

def isprime(x):
    if x < 2:
        return False
    if x < 4000000:
        return bool(gmpy2.is_prime(x))
    if gmpy2.gcd(x, SMALLPROD) != 1:
        return False
    return bool(gmpy2.is_bpsw_prp(x)) and bool(gmpy2.is_prime(x, 10))

def zeros_search(L):
    full = (1 << L) - 1
    res = {}
    if isprime(full):
        res['z'] = 0; res['wit_z'] = []
    c1 = 0; first1 = None
    for j in range(1, L - 1):          # bit 0 and bit L-1 must stay 1
        if isprime(full - (1 << j)):
            c1 += 1
            if first1 is None:
                first1 = [j]
    res['c1zero'] = c1
    if 'z' not in res and first1 is not None:
        res['z'] = 1; res['wit_z'] = first1
    k = 2
    while 'z' not in res and k <= max(2, L - 2):
        for js in combinations(range(1, L - 1), k):
            if isprime(full - sum(1 << j for j in js)):
                res['z'] = k; res['wit_z'] = list(js); break
        k += 1
    return res

def ones_search(L):
    top = 1 << (L - 1)
    res = {}
    if isprime(top + 1):
        res['w'] = 2; res['wit_w'] = []
    c3 = 0; first3 = None
    for a in range(1, L - 1):
        if isprime(top + (1 << a) + 1):
            c3 += 1
            if first3 is None:
                first3 = [a]
    res['c3one'] = c3
    if 'w' not in res and first3 is not None:
        res['w'] = 3; res['wit_w'] = first3
    k = 2
    while 'w' not in res and k <= max(2, L - 2):
        for js in combinations(range(1, L - 1), k):
            if isprime(top + sum(1 << j for j in js) + 1):
                res['w'] = k + 2; res['wit_w'] = list(js); break
        k += 1
    return res

def work(L):
    r = {'L': L}
    r.update(zeros_search(L))
    r.update(ones_search(L))
    return r

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 64
    Ls = sorted(range(lo, hi + 1), key=lambda L: -L)
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, Ls, chunksize=1):
            print(json.dumps(r), flush=True)
