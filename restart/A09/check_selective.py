#!/usr/bin/env python3
"""Exact dynamic program and bit-projection checks for SELECTIVE.md."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb


@cache
def V(t,k):
    if not t or not k:
        return F(t)
    a,b=V(t-1,k),V(t-1,k-1)
    return min(1+a, (a+b)/2, 1+b)


def formula(t,k):
    return F(t)-F(2*sum(comb(t,r)*min(k,r) for r in range(t+1)),1<<t)


def stopped(levels,k):
    masses={0:F(1)}
    for bit in levels:
        nxt={}
        for d,w in masses.items():
            if d.bit_count()<k:
                nxt[d]=nxt[d | (1<<bit)]=w/2
            else:
                nxt[d]=w
        masses=nxt
    return masses


def verify():
    for t in range(32):
        for k in range(t+2):
            assert formula(t,k)==V(t,k)
    count=0
    for m in range(2,9):
        positions=list(range(1,m))
        for h in range(m):
            for levels in combinations(positions,h):
                for k in range(h+1):
                    p=stopped(levels,k)
                    assert sum(p.values())==1 and all(d.bit_count()<=k for d in p)
                    for n in (4,5,133,162):
                        delta=1-n%2
                        D=[]
                        for bit in levels:
                            g=1<<(bit+1)
                            mass=[F(0)]*g
                            for d,w in p.items():
                                mass[(n-d-delta)%g]+=w
                            D.append(sum(abs(mass[a]-mass[a+g//2]) for a in range(1,g//2,2)))
                        assert sum(D)==formula(h,k)
                        if h>k:
                            assert sum((1<<i)*x for i,x in enumerate(D))>=1
                        count+=1
    return count


if __name__=='__main__':
    print(f'{verify()} exact bit-projection cases; rational Bellman table agrees')
