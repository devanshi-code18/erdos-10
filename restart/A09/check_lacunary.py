#!/usr/bin/env python3
"""Finite exact checks of the label map and local congruence counts in LACUNARY.md."""
from itertools import product
from math import gcd


def order(f):
    if f == 1:
        return 1
    x, e = 2 % f, 1
    while x != 1:
        x = 2*x % f
        e += 1
    return e


def labels():
    cases = 0
    for r, k, M, j in product(range(4), range(1,4), range(1,5), range(1,5)):
        U = 1 << j
        seen = set()
        a_blocks = [range(r+i*M+1,r+(i+1)*M+1) for i in range(k)]
        for m, u, *aa in product(range(r+(k+1)*M,r+(k+2)*M), range(U//2,U), *a_blocks):
            t = sum(1 << a for a in aa)
            d = (u << m)+t
            assert d not in seen
            seen.add(d)
            assert d.bit_length() == m+j and d < (1 << (m+j))
            assert divmod(d,1<<m) == (u,t) and t.bit_count() == k
            assert d % (1 << max(r,1)) == 0
            cases += 1
        assert len(seen) == U//2*M**(k+1)
    return cases


def residue_counts():
    cases = 0
    for f, M in product(range(1,61,2),range(1,15)):
        o = order(f)
        assert pow(2,o,f)==1 % f and gcd(2,f)==1
        for m, j in product(range(1,8),range(1,6)):
            U = 1 << j
            geom = [0]*f
            linear = [0]*f
            for a in range(m,m+M):
                geom[pow(2,a,f)] += 1
            for u in range(U//2,U):
                linear[(u << m) % f] += 1
            assert max(geom) <= 1+(M-1)//o
            assert max(linear) <= 1+(U//2-1)//f
            cases += 1
    return cases


if __name__=='__main__':
    for check in (labels,residue_counts):
        print(f'{check.__name__}: {check()} exact cases')
