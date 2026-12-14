#!/usr/bin/env python3
"""Exact finite checks for MOMENTS.md and the signed energy bound."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, prod
import random


def moments():
    checks=0
    for m in range(3,10):
        q=1<<m
        for n in range(1,q,2):
            C=[n]+[(n-(1<<i))%q for i in range(1,m)]
            assert max(Counter(a*b%q for a in C for b in C).values())<=6
            for r in range(1,8):
                d=r.bit_length()
                for o in range(d):
                    seq=list(range(2+o,m-d+1,d))
                    C=[n]+[(n-(1<<i))%q for i in seq]
                    prods={prod(row)%q for row in combinations_with_replacement(C,r)}
                    assert len(prods)==comb(len(C)+r-1,r)
                    checks+=1
    return checks


def signed():
    checks=0
    rng=random.Random(4501)
    for m in range(2,9):
        q=1<<m
        for n in (4,5,136,259):
            delta=1-n%2
            for k in range(delta,min(m,4)+1):
                for a in range(1,m+1):
                    B=1<<(m-a)
                    V=sum(comb(m-a,j) for j in range(k-delta+1))
                    for r in range(1,1<<a,2):
                        w=[(rng.randint(-4,4) if ((n-b)%q).bit_count()<=k else rng.randint(-4,0))
                            for b in range(r,q,1<<a)]
                        assert B*sum(v*v for v in w)-sum(w)**2 >= (B-V)*sum(v*v for v in w if v>0)
                        checks+=1
    return checks


def upper_half():
    check=0
    for m in range(2,13):
        b=(m+1)//2
        for n in (1,3,5,137):
            q=1<<m
            for k in (1,2,3):
                U=[u for u in range(1<<(m-b)) if u.bit_count()<=k]
                for r in (2,3):
                    keys={}
                    for row in combinations_with_replacement(U,r):
                        a=sum(row)%(1<<(m-b))
                        p=prod(n-(u<<b) for u in row)%q
                        assert p==(n**r-n**(r-1)*(a<<b))%q
                        keys[a]=p
                        check+=1
                    assert len(set(keys.values()))==len(keys)
    return check


if __name__=='__main__':
    print(f'{moments()} exact multiplicative moment cases')
    print(f'{signed()} exact signed projection cases')
    print(f'{upper_half()} exact upper-half product cases')
