#!/usr/bin/env python3
"""Independent check of fixed m=13, j=0, k=3 via literal shifts.

Use all L=27..35 to check the full combined dyadic target range.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from math import isqrt

from crosscheck_sweep import prime_odds

PS=[]
SHIFTS=tuple(sorted(sum(1<<a for a in aa) for r in range(4) for aa in combinations(range(12),r)))


def setup(L):
    global PS
    lim=isqrt((1<<L)-1)
    size=1<<lim.bit_length()
    pvec=prime_odds(size)
    packed=pvec.to_bytes(size//16,'little')
    PS=[p for p in range(3,lim+1,2) if packed[p//16] >> ((p//2)%8) & 1]


def block(lohi):
    lo,hi=lohi
    if lo%2==0: lo+=1
    left=lo-2*max(SHIFTS)
    count=(hi-left+1)//2
    sieve=bytearray(b'1')*count
    for p in PS:
        first=max(p*p,((left+p-1)//p)*p)
        if not first%2: first+=p
        if first>=hi:
            continue
        i=(first-left)//2
        sieve[i::p]=b'0'*(1+(count-1-i)//p)
    packed=int(sieve[::-1],2)
    mask=(1<<count)-(1<<((lo-left)//2))
    missed=mask
    for shift in SHIFTS:
        after=missed & ~(packed << shift)
        if not after:
            witness=left+2*((missed&-missed).bit_length()-1)
            return 0, None, 2*shift, witness
        missed=after
    return missed.bit_count(),left+2*((missed&-missed).bit_length()-1),0,None


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('L',type=int)
    ap.add_argument('--block-index-bits',type=int,default=23)
    ap.add_argument('--workers',type=int,default=4)
    arg=ap.parse_args()
    assert 15<=arg.L<=38 and 16<=arg.block_index_bits<=25 and 1<=arg.workers<=8
    assert len(SHIFTS)==len(set(SHIFTS))==299
    size=2<<arg.block_index_bits
    lo,hi=1<<(arg.L-1),1<<arg.L
    ranges=((x,min(x+size,hi)) for x in range(lo,hi,size))
    total=0
    first=None
    hardest=(0,None)
    with ProcessPoolExecutor(max_workers=arg.workers,initializer=setup,initargs=(arg.L,)) as pool:
        for n,f,d,t in pool.map(block,ranges):
            total+=n
            if n and first is None:
                first=f
            if hardest[1] is None or d>hardest[0]:
                hardest=d,t
    print(f'L={arg.L} m=13 j=0 k=3 failures={total} first={first} '
          f'max_min_difference={hardest[0]} witness={hardest[1]}')
