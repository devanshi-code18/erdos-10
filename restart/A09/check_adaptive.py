#!/usr/bin/env python3
"""Exact finite checks for the adaptive-hitting follow-up."""
from collections import defaultdict
from math import comb, isqrt


def fibers():
    cases = 0
    for m in range(2, 9):
        q = 1 << m
        g = q // 2
        for n in range(q):
            delta = 1 - n % 2
            for k in range(delta, m + 1):
                cs = [(n-t) % q for t in range(q)
                      if t % 2 == delta and t.bit_count() <= k]
                for a in range(1, m + 1):
                    B = 1 << (m-a)
                    V = sum(comb(m-a, j) for j in range(k-delta+1))
                    fibers = defaultdict(list)
                    for b in cs:
                        fibers[b % (1 << a)].append(b)
                    assert max(map(len, fibers.values())) <= V
                    assert any(len(f) == B for f in fibers.values()) == (m-a <= k-delta)
                    # Test both uniform and nonuniform signed weights. The high
                    # energy is computed by subtracting quotient Parseval.
                    for weights in (lambda b: 1, lambda b: (b % 13) - 6):
                        norm = sum(weights(b)**2 for b in cs)
                        fiber_norm = sum(sum(weights(b) for b in f)**2 for f in fibers.values())
                        high = g * norm - (g//B) * fiber_norm
                        assert B*high >= g*(B-V)*norm
                    cases += 1
    return cases


def future_anchor():
    cases = 0
    for M in range(2, 11):
        N = (1 << M) - 1
        for m in range(1, M + 1):
            q = 1 << m
            for k in range(1, m + 1):
                # A fixed integer approximation to the quotient budget N^(1/2).
                U = isqrt(N-1) + 1
                for t in range(q):
                    if t % 2 or t.bit_count() > k:
                        continue
                    for u in range(U):
                        p = N - q*u - t
                        if p < 2:
                            continue
                        assert p % q == q-1-t
                        if p <= N // 2:
                            assert 2*q*U >= N
                            assert q <= (1 << k)*(p+1)
                        cases += 1
    return cases


if __name__ == '__main__':
    for check in (fibers, future_anchor):
        print(f'{check.__name__}: {check()} exact cases')
