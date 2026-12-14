#!/usr/bin/env python3
"""Exact finite checks for SHARPNESS.md."""
from math import comb


def entropy():
    assert 550**550 > (1 << 180)*33**33*517**517
    assert 125**500 < (1 << 78)*123**492


def future_anchor():
    cases = 0
    for M in range(2, 14):
        N = (1 << M)-1
        for L in range(1,M+1):
            for p in range(1,1<<L):
                d = N-p
                hi,lo = divmod(d,1<<L)
                assert hi == (1<<(M-L))-1
                assert lo == (1<<L)-1-p
                if 4*d.bit_count() <= M:
                    assert 4*lo.bit_count() <= L
                    assert p >= (1<<(M-M//4))-1
                cases += 1
    return cases


def blocks():
    cases = 0
    L = 8
    for q in range(1,55):
        m = q.bit_length()-1
        for a in range(q):
            for H in (q,2*q,5*q,10*q):
                for bottom in range(0,1<<L,31):
                    top = min(bottom+H,1<<L)
                    shifts=[d for d in range(bottom,top) if (d-a)%q==0 and d.bit_count()<=L//4]
                    words={d>>m for d in shifts}
                    assert len(words)==len(shifts)
                    J=(H//q+1).bit_length()+2
                    if words:
                        assert (max(words)>>J)-(min(words)>>J) <= 2
                    assert len(words)<=3*sum(comb(J,r) for r in range(L//4+1))
                    cases += 1
    return cases


if __name__ == '__main__':
    entropy()
    print('entropy: both exact inequalities hold')
    for check in (future_anchor,blocks):
        print(f'{check.__name__}: {check()} exact cases')
