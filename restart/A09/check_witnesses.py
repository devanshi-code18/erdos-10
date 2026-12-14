#!/usr/bin/env python3
"""Independent trial-division checks for selected adaptive misses and local witnesses."""
from itertools import combinations
from math import isqrt


def primes(x):
    P=[]
    for p in range(3,x+1,2):
        if all(p%q for q in P if q<=isqrt(p)):
            P.append(p)
    return P


def find(n,ms,j,k,P):
    ds={((1<<m)*u)+sum(1<<a for a in positions)
        for m in ms for u in range(1<<j) for r in range(k+1)
        for positions in combinations(range(1,m),r)}
    for d in sorted(ds):
        p=n-d
        if p>=3 and all(p%q for q in P if q<=isqrt(p)):
            return p,d
    return None


if __name__=='__main__':
    n=17_088_414_497
    hardest=72_156_782_201
    # Eratosthenes for the small trial-divisor table; every tested p then
    # receives exact trial division independently of the segment ranges.
    u=isqrt(hardest)
    A=bytearray(b'\x01')*(u+1)
    A[0]=A[1]=0
    for p in range(2,isqrt(u)+1):
        if A[p]:
            A[p*p::p]=bytes(1+(u-p*p)//p)
    P=[p for p in range(3,u+1,2) if A[p]]
    assert P[:10]==primes(31)
    for witness, cap in ((28_392_660_077,4288),(47_014_836_287,4480),(hardest,5632)):
        assert find(witness,[13],0,3,P)==(witness-cap,cap)
        print(f'n={witness} p={witness-cap} is the closest three-power witness, difference={cap}')
    assert find(n,[12],0,3,P) is None
    p,d=find(n,[13],0,3,P)
    print(f'n={n} p={p} difference={d}; no hit below 4096, hit below 8192')
    for n in (8_705_210_415,12_786_516_991,16_858_748_341,17_077_665_945):
        assert find(n,[16],1,2,P) is None
        p,d=find(n,[17],1,2,P)
        print(f'n={n} p={p} difference={d}; m=16 misses and m=17 hits')
