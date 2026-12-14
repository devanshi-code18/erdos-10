#!/usr/bin/env python3
"""Exact finite checks for the smooth Mersenne construction and padding."""
from math import gcd, prod
from random import Random


def cyclotomic_product():
    values = {}
    for m in range(1, 161):
        divisors = [d for d in range(1, m) if m % d == 0]
        power = (1 << m) - 1
        values[m], r = divmod(power, prod(values[d] for d in divisors))
        assert r == 0 and 0 < values[m] <= 3**sum(gcd(a, m) == 1 for a in range(1, m+1))
    return len(values)


def intersections():
    total = 0
    for s in (1, 2, 6, 30):
        for a in (13, 17, 19, 257, 263):
            for b in (29, 31, 43, 269, 271):
                common = gcd(2*((1 << (a*s)) - 1), 2*((1 << (b*s)) - 1))
                assert common == 2*((1 << s)-1)
                total += 1
    return total


def padding():
    rng = Random(148015)
    total = 0
    for s, ell_values in ((2, (13, 17, 19, 29, 31, 43)), (6, (257, 263, 269))):
        G = (1 << s) - 1
        for ell in ell_values:
            m = s * ell
            Q = (1 << m) - 1
            for j in (0, 1, m//8, m//4):
                q0 = 1 << j
                exponents = range(1, (m-j-2)//s+1)
                # Integer upper bound for the number of excluded exponents.
                assert len(exponents) > m//((2*ell+1).bit_length()-1)
                for n in (0, 1, 2, 3, *[rng.getrandbits(2*m) for _ in range(30)]):
                    b = ((n-q0)*pow(q0, -1, G) - 1) % G
                    for a in exponents:
                        v = b + (1 << (a*s))
                        t = q0-1 + q0*v
                        assert 0 <= t < Q and (n-t) % G == 1
                        if gcd(n-t, Q) != 1:
                            continue
                        e = (n-t-1) & 1
                        assert gcd(n-t-e*Q, 2*Q) == 1
                        for u in (0, q0-1, rng.randrange(q0)):
                            d = Q*u+t
                            assert d.bit_count() == j+v.bit_count() <= j+s+1
                            assert ((n-d) % 2 == 1) == (u % 2 == e)
                            total += 1
                        break
                    else:
                        raise AssertionError((s, ell, j, n))
    return total


if __name__ == '__main__':
    for check in (cyclotomic_product, intersections, padding):
        print(f'{check.__name__}: {check()} exact cases')
