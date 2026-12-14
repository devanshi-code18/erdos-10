#!/usr/bin/env python3
"""Verify the 4,288 cap by a prefix decomposition, independently of literal shifts."""
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

import sweep_segmented as seg
from sweep import low_layers


def verify_segment(bounds):
    lo,hi=bounds
    origin=lo-2144
    P=seg.prime_bitset(origin,hi,seg.CFG[1])
    mask=(1<<(hi-origin))-1
    # Index units are half the physical shift, because all tested targets are odd.
    # d<4096; d=4096+[0,128); d=4096+128+[0,64); d=4288.
    covered=(low_layers(P,11,3,mask)[3]
             | low_layers(P,6,2,mask)[2]<<2048
             | low_layers(P,5,1,mask)[1]<<2112
             | P<<2144)
    region=mask ^ ((1<<(lo-origin))-1)
    return (region & ~covered).bit_count()


def verify_shift_identity():
    predicted=set()
    predicted.update(sum(1<<a for a in bits) for k in range(4) for bits in combinations(range(1,12),k))
    predicted.update(4096+sum(1<<a for a in bits) for k in range(3) for bits in combinations(range(1,7),k))
    predicted.update(4224+sum(1<<a for a in bits) for k in range(2) for bits in combinations(range(1,6),k))
    predicted.add(4288)
    exact={d for d in range(0,4289,2) if d.bit_count()<=3}
    assert predicted==exact and len(exact)==261


if __name__=='__main__':
    verify_shift_identity()
    cap=1<<23
    for L in range(27,36):
        lo,hi=1<<(L-2),1<<(L-1)
        spans=((a,min(a+cap,hi)) for a in range(lo,hi,cap))
        with ProcessPoolExecutor(max_workers=4, initializer=seg.initialize, initargs=(L,)) as pool:
            total=sum(pool.map(verify_segment,spans))
        assert total==0
        print(f'L={L} cap=4288 failures={total}',flush=True)
