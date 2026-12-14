#!/usr/bin/env python3
"""Entropy values for the exact thresholds; decimal enclosures use certified series."""
from fractions import Fraction as F


def ln_interval(x, terms=200):
    """Rational lower and upper bounds for ln(x), using scaling by 2."""
    assert x > 0

    def interval_for_unit(y):
        assert 1 <= y <= 2
        u = (y-1)/(y+1)
        lo = 2*sum((u**(2*j+1)/(2*j+1) for j in range(terms)), F(0))
        hi = lo + 2*u**(2*terms+1)/((2*terms+1)*(1-u*u))
        return lo, hi

    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    lo, hi = interval_for_unit(x)
    a, b = interval_for_unit(F(2))
    return (lo+k*a, hi+k*b) if k >= 0 else (lo+k*b, hi+k*a)


def H_interval(x):
    a,b = ln_interval(x)
    c,d = ln_interval(1-x)
    g,h = ln_interval(F(2))
    return (-x*b-(1-x)*d)/h, (-x*a-(1-x)*c)/g


def verify(theta, gamma, lo, hi):
    x = (lo-theta/2)/(1-theta)
    y = (hi-theta/2)/(1-theta)
    assert 0 < x < y < F(1,2)
    assert (1-theta)*H_interval(x)[1] < gamma
    assert (1-theta)*H_interval(y)[0] > gamma
    print(f'theta={float(theta)} gamma={float(gamma)}: {float(lo):.9f} < threshold < {float(hi):.9f}')


if __name__ == '__main__':
    verify(F('0.45'), F('0.18'), F('0.2579759'), F('0.2579762'))
    verify(F('0.50'), F('0.07'), F('0.2598718'), F('0.2598722'))
