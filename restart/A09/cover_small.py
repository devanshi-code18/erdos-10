#!/usr/bin/env python3
"""Exact coverage for every odd n<2^26; the large sweep starts at 2^26."""
from itertools import combinations

from crosscheck_sweep import prime_odds


if __name__=='__main__':
    N=1<<26
    P=prime_odds(N)
    shifts=sorted(sum(1<<i for i in c)
                  for k in range(4) for c in combinations(range(1,13),k))
    missed=(1<<(N//2))-2  # all odd indices except index 0 (n=1)
    for d in shifts:
        after=missed & ~(P<<(d//2))
        if not after:
            witness=2*((missed&-missed).bit_length()-1)+1
            assert (d,witness)==(1030,48_409_697)
            print(f'{N//2-1} odd targets; exact worst difference {d}, witness n={witness}')
            break
        missed=after
    else:
        raise AssertionError('Uncovered lower-range targets')
