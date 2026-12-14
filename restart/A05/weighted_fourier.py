#!/usr/bin/env python3
"""Rational certificates and exact small cases for the weighted Fourier lemma."""
from fractions import Fraction as Q
from itertools import product
from entropy import H_interval

Z = Q(7,10)
C = Q(113,100)


def certify():
    lin = 6*Z*Z-2
    quad = 1-6*Z*Z+Z**4
    assert quad < 0 and 1 - lin**2/(4*quad) < C
    assert C**1000 * (1/Z)**1100 < 2**743          # G(.275) < .743
    assert C**250 * (1/Z)**258 < 2**177            # G(.258) < .708
    assert H_interval(Q('.275'))[1] < Q('.849')
    assert H_interval(Q('.258'))[1] < Q('.824')


def test_energies():
    cases = 0
    for L in range(4):
        N = 1 << L
        for seed in range(5):
            g = [[Q((x*(i+1)*(seed+1)+i*i+x*x+seed) % (seed+7), 3)
                  for x in range(N)] for i in range(4)]
            norms_product_sq = Q(1)
            for row in g:
                norms_product_sq *= sum(x*x for x in row)
            f = [[row[x]*Z**x.bit_count() for x in range(N)] for row in g]
            for h in range(N):
                value = sum(f[0][a] * f[1][b] * f[2][c] * f[3][(a+b-c-h) % N]
                            for a,b,c in product(range(N), repeat=3))
                assert value**2 <= C**(2*L) * norms_product_sq
                cases += 1
    return cases


if __name__ == '__main__':
    certify()
    print('certified exponents: >.204 at radius .275; >.234 at radius .258')
    print(f'weighted cyclic energy trials: {test_energies()}')
