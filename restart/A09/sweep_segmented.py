#!/usr/bin/env python3
"""Segmented odd-prime sweep for the adaptive A09 predicate.

python3 sweep_segmented.py L [--segment-bits 22] [--workers 4]
Outputs CSV with adaptive m=-1 and each fixed modulus, in the full odd dyadic block.
Odd target n and even successor n+1 have the same result after increasing low k by 1.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from math import isqrt
from itertools import combinations
import csv
import sys

from sweep import low_layers

MODES = [(0,2), (0,3), (1,2), (2,1), (3,1)]
CFG = None


def trial_primes(y):
    A=bytearray(b'\x01')*((y+1)//2)
    A[0]=0
    for p in range(3,isqrt(y)+1,2):
        if A[p//2]:
            s=p*p//2
            A[s::p]=bytes(1+(len(A)-1-s)//p)
    return [2*i+1 for i,b in enumerate(A) if b]


def initialize(L):
    global CFG
    CFG=(L,trial_primes(isqrt((1<<L)-1)))


def prime_bitset(start, stop, Ps):
    """Bit i is primality of 2*(start+i)+1, for start <= index < stop."""
    assert 0<=start<=stop
    A=bytearray(b'1')*(stop-start)
    if start==0 and A:
        A[0]=48
    for p in Ps:
        first=max((p*p-1)//2,start+(p//2-start)%p)
        if first<stop:
            A[first-start::p]=b'0'*(1+(stop-1-first)//p)
    return int(A[::-1],2) if A else 0


def explicit(P, m, j, k, mask):
    found=0
    for u in range(1<<j):
        for r in range(k+1):
            for s in combinations(range(m-1),r):
                d=(u<<(m-1))+sum(1<<b for b in s)
                found|=P<<d
    return found & mask


def segment(bounds, check=False):
    L, Ps = CFG
    start, stop=bounds
    ms=range((L+2)//3,L//2+1)
    halo=1<<(max(ms)+max(j for j,k in MODES)-1)
    origin=max(0,start-halo)
    P=prime_bitset(origin,stop,Ps)
    mask=(1<<(stop-origin))-1
    region=mask ^ ((1<<(start-origin))-1)
    union=defaultdict(int)
    out={}

    def add(m,j,k,mask_covered):
        bad=region & ~mask_covered
        count=bad.bit_count()
        first=[]
        for _ in range(min(count,8)):
            bit=bad & -bad
            first.append(2*(origin+bit.bit_length()-1)+1)
            bad^=bit
        out[m,j,k]=(count,first)

    for m in ms:
        base=P
        for j in range(max(j for j,k in MODES)+1):
            if j:
                base|=base << (1<<(m+j-2)) & mask
            ks=[k for jj,k in MODES if jj==j]
            if not ks:
                continue
            layers=low_layers(base,m-1,max(ks),mask)
            for k in ks:
                hit=layers[k]
                if check:
                    assert hit==explicit(P,m,j,k,mask)
                add(m,j,k,hit)
                union[j,k]|=hit
    for (j,k), hit in union.items():
        add(-1,j,k,hit)
    return out


def main():
    a=argparse.ArgumentParser()
    a.add_argument('L',type=int)
    a.add_argument('--segment-bits',type=int,default=22)
    a.add_argument('--workers',type=int,default=4)
    opts=a.parse_args()
    L=opts.L
    if not 9<=L<=36 or not 10<=opts.segment_bits<=25 or not 1<=opts.workers<=8:
        raise SystemExit('parameters out of range')
    initialize(9)
    p=prime_bitset(0,256,CFG[1]); ref=sum(1<<(n//2) for n in range(3,512,2)
                                           if all(n%d for d in range(3,isqrt(n)+1,2)))
    assert p==ref
    for lo,hi in ((128,173),(172,225),(219,255)):
        assert prime_bitset(lo,hi,CFG[1]) == ((ref>>lo)&((1<<(hi-lo))-1))
        segment((lo,hi),True)
    step=1<<opts.segment_bits
    lo,hi=1<<(L-2),1<<(L-1)
    windows=((x,min(x+step,hi)) for x in range(lo,hi,step))
    totals=defaultdict(int)
    firsts=defaultdict(list)
    with ProcessPoolExecutor(max_workers=opts.workers,initializer=initialize,initargs=(L,)) as pool:
        for partial in pool.map(segment, windows):
            for key, (count, first) in partial.items():
                totals[key]+=count
                if len(firsts[key])<8:
                    firsts[key]=(firsts[key]+first)[:8]
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(('L','m','j','odd_k','misses','first_odd_targets'))
    for m,j,k in sorted(totals):
        w.writerow((L,m,j,k,totals[m,j,k],' '.join(map(str,firsts[m,j,k]))))


if __name__=='__main__':
    main()
