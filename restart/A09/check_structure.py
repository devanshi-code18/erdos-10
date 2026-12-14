#!/usr/bin/env python3
"""Exact finite projection checks for STRUCTURE.md."""
from itertools import product
from math import comb


def check():
    tests=0
    for L in range(2,9):
        for pattern in product((-1,0,1),repeat=L):
            f=sum(v==-1 for v in pattern)
            keys=[sum(1<<i for i,b in enumerate(bits) if b)
                  for bits in product(*[(0,1) if x==-1 else (x,) for x in pattern])]
            assert len(keys)==1<<f
            for A in (max(1,L-2),L,L+2):
                N=(1<<A)-1
                got=sum(p<=N and (N-p).bit_count()<=A//4 for p in keys)
                if any(pattern[i]==1 for i in range(A,L)):
                    assert got==0
                    continue
                prefix_ones=max(A-L,0)
                prefix_ones+=sum(pattern[i]==0 for i in range(min(A,L)))
                free=sum(pattern[i]==-1 for i in range(min(A,L)))
                expect=sum(comb(free,r) for r in range(A//4-prefix_ones+1))
                assert got==expect
                tests+=1
    return tests


if __name__=='__main__':
    print(f'{check()} exact binomial projection cases')
