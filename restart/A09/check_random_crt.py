#!/usr/bin/env python3
"""Exact small checks of greedy pre-sieve plus CRT on adaptive shifts."""
from collections import Counter
from itertools import combinations, product
from math import isqrt, prod


def prime_list(limit):
    return [p for p in range(3,limit,2) if all(p%d for d in range(3,isqrt(p)+1,2))]


def check():
    congruences = 0
    sets = 0
    primes = prime_list(5000)
    for M, j, k, delta in product(range(2,7),range(4),range(3),range(2)):
        D = {(u << m) + delta + sum(1<<a for a in aa)
             for m in range(1,M+1) for u in range(1<<j) for r in range(k+1)
             for aa in combinations(range(1,m),r)}
        remaining = set(D)
        P = {2: 1-delta}
        for p in primes[:5]:
            count = Counter(d%p for d in remaining)
            if not count:
                break
            a,_ = count.most_common(1)[0]
            P[p] = a
            before = len(remaining)
            remaining = {d for d in remaining if d%p != a}
            assert p*len(remaining) <= (p-1)*before
        assert len(primes)-5 >= len(remaining)
        P.update({p:d%p for p,d in zip(primes[5:],sorted(remaining))})
        W = prod(P)
        base = sum(a*(W//p)*pow(W//p,-1,p) for p,a in P.items())%W
        assert base%2 == 1-delta and all(base%p == a for p,a in P.items())
        n = base + W*(1+(max(D)+max(P))//W)
        for d in D:
            assert n-d > max(P) and any((n-d)%p==0 for p in P if p>2)
            congruences += 1
        sets += 1
    return sets, congruences


if __name__ == '__main__':
    n, c = check()
    print(f'{n} exact shift sets, {c} composite remainders')
