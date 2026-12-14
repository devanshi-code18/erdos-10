#!/usr/bin/env python3
"""Second, prefix-DP segmented verifier for arbitrary even finite distance cap."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

import sweep_segmented as seg
from sweep import low_layers

CAP=None


def fragments(cap,budget):
    prefix=0
    for i in range(cap.bit_length()-1,-1,-1):
        if cap & (1<<i):
            yield prefix,i,min(i,budget)
            prefix |= 1<<i
            budget -= 1
            if budget<0:
                return
    yield prefix,0,0


def init(L,cap):
    global CAP
    CAP=cap
    seg.initialize(L)


def segment(bounds):
    lo,hi=bounds
    origin=lo-CAP
    P=seg.prime_bitset(origin,hi,seg.CFG[1])
    mask=(1<<(hi-origin))-1
    region=mask ^ ((1<<(lo-origin))-1)
    covered=0
    for prefix,free,k in fragments(CAP,3):
        covered |= low_layers(P,free,k,mask)[k] << prefix
    return (region & ~covered).bit_count()


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('L',type=int)
    ap.add_argument('cap',type=int)
    args=ap.parse_args()
    assert args.cap%2==0 and 0<args.cap<(1<<(args.L-2))
    U=args.cap//2
    expected={d for d in range(U+1) if d.bit_count()<=3}
    actual={p+sum(1<<i for i in chosen) for p,m,k in fragments(U,3)
            for t in range(k+1) for chosen in combinations(range(m),t)}
    assert expected==actual
    start,stop=1<<(args.L-2),1<<(args.L-1)
    size=1<<23
    jobs=((a,min(a+size,stop)) for a in range(start,stop,size))
    with ProcessPoolExecutor(max_workers=4,initializer=init,initargs=(args.L,U)) as pool:
        bad=sum(pool.map(segment,jobs))
    assert bad==0
    print(f'L={args.L} cap={args.cap} shifts={len(expected)} failures={bad}')
