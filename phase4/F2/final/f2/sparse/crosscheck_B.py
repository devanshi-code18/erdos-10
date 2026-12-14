#!/usr/bin/env python3
"""Code B: independent cross-check of sparse_primes.py output (no gmpy2).

Pure CPython big-int arithmetic, own BPSW (strong base-2 Miller-Rabin + strong Lucas, Selfridge
method A), own trial division. For each record:
  (a) re-verify that the reported witnesses for z(L) and w(L) are probable primes with the claimed
      number of zeros / ones and exact bit length L;
  (b) if L <= FULLMAX, re-scan every candidate with fewer zeros (resp. ones) than reported and check
      that all are composite, and recount c1zero and c3one.
Usage: crosscheck_B.py run.jsonl FULLMAX NPROC
"""
import json, sys
from math import isqrt
from multiprocessing import Pool
from itertools import combinations

def small_primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
SP = small_primes(3000)

def jacobi(a, n):
    a %= n; t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: t = -t
        a %= n
    return t if n == 1 else 0

def mr2(n):
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    x = pow(2, d, n)
    if x == 1 or x == n - 1: return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1: return True
    return False

def strong_lucas(n):
    D = 5
    while True:
        j = jacobi(D, n)
        if j == -1: break
        if j == 0 and abs(D) != n: return False
        D = -D - 2 if D > 0 else -D + 2
    P, Q = 1, (1 - D) // 4
    d = n + 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    # compute U_d, V_d by binary method
    U, V, Qk = 0, 2, 1  # U_0, V_0, Q^0
    inv2 = (n + 1) // 2
    for bit in bin(d)[2:]:
        # double
        U, V, Qk = U * V % n, (V * V - 2 * Qk) % n, Qk * Qk % n
        if bit == '1':
            U, V = (P * U + V) * inv2 % n, (D * U + P * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0: return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n; Qk = Qk * Qk % n
        if V == 0: return True
    return False

def isprime(n):
    if n < 2: return False
    for p in SP:
        if n % p == 0: return n == p
    if n < 3000 * 3000: return True
    return mr2(n) and strong_lucas(n)

def check(rec):
    L = rec['L']; out = {'L': L, 'ok': True, 'notes': []}
    full = (1 << L) - 1; top = 1 << (L - 1)
    x = full - sum(1 << j for j in rec['wit_z'])
    if not (x.bit_length() == L and L - bin(x).count('1') == rec['z'] and isprime(x)):
        out['ok'] = False; out['notes'].append('bad z witness')
    y = top + sum(1 << j for j in rec['wit_w']) + 1
    if not (y.bit_length() == L and bin(y).count('1') == rec['w'] and isprime(y)):
        out['ok'] = False; out['notes'].append('bad w witness')
    if L <= FULLMAX:
        # all candidates with fewer zeros composite
        for k in range(0, rec['z']):
            for js in combinations(range(1, L - 1), k):
                if isprime(full - sum(1 << j for j in js)):
                    out['ok'] = False; out['notes'].append(f'prime with {k} zeros missed'); break
        c1 = sum(1 for j in range(1, L - 1) if isprime(full - (1 << j)))
        if c1 != rec['c1zero']: out['ok'] = False; out['notes'].append(f'c1zero {c1}')
        for k in range(2, rec['w']):
            for js in combinations(range(1, L - 1), k - 2):
                if isprime(top + sum(1 << j for j in js) + 1):
                    out['ok'] = False; out['notes'].append(f'prime with {k} ones missed'); break
        c3 = sum(1 for a in range(1, L - 1) if isprime(top + (1 << a) + 1))
        if c3 != rec['c3one']: out['ok'] = False; out['notes'].append(f'c3one {c3}')
        out['full'] = True
    return out

if __name__ == '__main__':
    recs = [json.loads(l) for l in open(sys.argv[1])]
    FULLMAX = int(sys.argv[2]); nproc = int(sys.argv[3])
    recs.sort(key=lambda r: -r['L'])
    bad = 0; n = 0; nfull = 0
    with Pool(nproc) as pool:
        for o in pool.imap_unordered(check, recs, chunksize=1):
            n += 1; nfull += o.get('full', False)
            if not o['ok']:
                bad += 1; print('MISMATCH', o, flush=True)
    print(json.dumps({'checked': n, 'full_rescans': nfull, 'mismatches': bad}))
