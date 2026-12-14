#!/usr/bin/env python3
"""Exact finite checks of the divisor-pair aggregation in EH_STABILITY.md."""
from collections import Counter
from itertools import combinations
from math import isqrt


def divisors(n):
    return sum((1 if d*d==n else 2) for d in range(1,isqrt(n)+1) if n%d==0)


if __name__=='__main__':
    assert 10**10 < (1<<5)*9**9
    xs=range(1,17)
    tests=0
    for r in range(7):
        for E in combinations(xs,r):
            rhs=sum(divisors(abs(p2-p1)) for p1 in E for p2 in E if p1!=p2)
            exceeded=0
            for q in xs:
                M=max(Counter(p%q for p in E).values(),default=0)
                exceeded+=max(0,M-1)**2
                assert exceeded<=rhs
                tests+=1
    print(f'{tests} exact divisor-pair cases; entropy inequality holds')
