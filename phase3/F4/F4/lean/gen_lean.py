#!/usr/bin/env python3
"""Generate a Lean certificate module for explicit exceptions: for each odd n in E_2 (given on the command line or
stdin), the theorem that N = n + 1 is NOT a prime plus at most 3 powers of two and IS a prime plus 4 powers.
usage: gen_lean.py ModuleName n1 n2 ...   (writes ModuleName.lean)"""
import sys, math, random

def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1, n); f = lambda x: (x * x + c) % n
        x = y = random.randrange(2, n); g = 1
        while g == 1:
            x = f(x); y = f(f(y)); g = math.gcd(abs(x - y), n)
        if g != n: return g

def spf(x):
    for p in range(2, 20000):
        if p * p > x: return x
        if x % p == 0: return p
    if is_prime(x): return x
    f = rho(x)
    return min(spf(f), spf(x // f))

def cert(n):
    assert n % 2 == 1
    E = n.bit_length()
    shifts = [0] + [1 << a for a in range(E)] + [(1 << a) + (1 << b) for a in range(E) for b in range(E)]
    cnt = {}
    for s in shifts:
        x = n - s
        if x < 2: continue
        d = spf(x)
        assert d < x, f'n - {s} = {x} is prime: n not an exception'
        cnt[d] = cnt.get(d, 0) + 1
    divisors = sorted(cnt, key=lambda d: (-cnt[d], d))
    j = 1
    while bin((n - 1) % (1 << j)).count('1') < 4: j += 1
    N = n + 1
    best = None
    L = N.bit_length()
    from itertools import combinations
    for w in range(0, 5):
        for c in combinations(range(L), w):
            m = sum(1 << e for e in c)
            if m <= N - 2:
                p = N - m
                if (best is None or p < best[0]) and is_prime(p):
                    best = (p, list(c))
    p, es = best
    rows = max(1, (math.isqrt(p) - 3) // (512 * 64) + 1)
    while not p < (3 + 512 * 64 * rows) ** 2: rows += 1
    return E, divisors, j, p, es, rows

def main():
    mod = sys.argv[1]
    ns = [int(t) for t in sys.argv[2:]] or [int(l) for l in sys.stdin if l.strip()]
    out = ['import F4Prime', 'import F4Kernel', '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '', '/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/', '',
           f'namespace Erdos10.F4.{mod}', '', 'open ExplicitExceptions (checkTwo checkPrime)', 'open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)', '']
    for n in ns:
        E, divs, j, p, es, rows = cert(n)
        N = n + 1
        out += [f'def divisors_{n} : List Nat :=', '  [' + ', '.join(map(str, divs)) + ']', '',
                f'kernel_rfl two_fails_{n} : checkTwo {n} {E} divisors_{n} = true', '',
                f'kernel_rfl prime_{p} : Erdos10.F4.checkPrimeOdd2 {p} {rows} = true', '',
                f'theorem needs_four_{N} : ¬ PrimeRepresents 3 {N} ∧ PrimeRepresents 4 {N} :=',
                f'  needs_exactly_four_odd2 (n := {n}) (j := {j}) (E := {E}) (blocks := {rows}) (p := {p}) {es}',
                f'    (by decide) (by decide) two_fails_{n} (by decide) (by decide) (by decide) prime_{p} (by decide) (by decide)', '']
        print(f'{n}: E={E} |divisors|={len(divs)} j={j} p={p} (2^{math.log2(p):.1f}) es={es} rows={rows}', file=sys.stderr)
    out.append(f'end Erdos10.F4.{mod}')
    open(f'{mod}.lean', 'w').write('\n'.join(out) + '\n')

main()
