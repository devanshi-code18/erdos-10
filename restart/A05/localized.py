#!/usr/bin/env python3
"""Exact small checks of the localized digit deletion and its entropy criterion."""
from fractions import Fraction as F
from math import comb
from entropy import ln_interval


def check_cells():
    count = 0
    for L in range(2, 10):
        start = 1 << (L-1)
        end = 1 << L
        for h in range(L):
            for a in range(start, end, 1 << h):
                prefix_zeros = (L-h) - (a >> h).bit_count()
                for m in range(h+1):
                    for b in range(1 << m):
                        k = L // 4 - prefix_zeros - (m - b.bit_count())
                        direct = sum(L - p.bit_count() <= L//4 for p in range(a+b, a+(1 << h), 1 << m))
                        expect = sum(comb(h-m, j) for j in range(min(k,h-m)+1))
                        assert direct == expect
                        count += 1
    return count


def check_constants():
    p_lo = (F('0.2579759')-F('.225'))/F('.55')
    p_hi = (F('0.2579762')-F('.225'))/F('.55')
    ln2_lo, ln2_hi = ln_interval(F(2))
    s_lo = ln_interval((1-p_hi)/p_hi)[0]/(2*ln2_hi)
    s_hi = ln_interval((1-p_lo)/p_lo)[1]/(2*ln2_lo)
    assert F('1.9853') < s_lo < s_hi < F('1.9855')


if __name__ == '__main__':
    check_constants()
    print('certified mixed-exponent slope threshold: 1.9853 < threshold < 1.9855')
    print(f'exhaustive cell/residue checks: {check_cells():,}')
