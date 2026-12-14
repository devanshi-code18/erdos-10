#!/usr/bin/env python3
"""Exact arithmetic checks for the Fourier and counting extension."""
from fractions import Fraction as Q
from itertools import product
from entropy import H_interval


def transitions():
    z = Q(2, 5)
    matrix = ((1+4*z*z+z**4, 2*z*z), (2*z+2*z**3, 2*z+2*z**3))
    for carry in (-1, 0, 1):
        groups = [Q(0), Q(0)]
        for a, b, c, d in product((0, 1), repeat=4):
            val = carry+a+b-c-d
            if val % 2 == 0:
                groups[int(val != 0)] += z**(a+b+c+d)
        assert tuple(groups) == matrix[int(carry != 0)]
    w = (Q(1), Q(9,10))
    t = Q(49,25)
    assert all(sum(mij * wj for mij,wj in zip(row,w)) <= t*wi for wi,row in zip(w,matrix))
    assert t**25 * Q(5,2)**27 < 2**60                    # e_0.27 < 12/5
    assert t**250 * Q(5,2)**258 < 2**585                 # e_0.258 < 117/50
    assert H_interval(Q('0.2579762'))[1] < Q('0.824')    # H_2(alpha) < 0.824
    return z, matrix


def check_cyclic_energy(z, matrix):
    count = 0
    cursor = (Q(1),Q(0))
    for L in range(1, 6):
        N = 1 << L
        power = [z**a.bit_count() for a in range(N)]
        coeff = [Q(0)] * N
        for a in range(N):
            for b in range(N):
                coeff[(a+b) % N] += power[a]*power[b]
                count += 1
        cursor = tuple(sum(cursor[i]*matrix[i][j] for i in range(2)) for j in range(2))
        assert sum(x*x for x in coeff) == sum(cursor)
    return count


if __name__ == '__main__':
    z, matrix = transitions()
    print('certified: e_0.27 < 2.4; e_0.258 < 2.34; H_2(alpha) < .824')
    print(f'cyclic convolution pairs: {check_cyclic_energy(z, matrix):,}')
