#!/usr/bin/env python3
"""Exact certificates for MEAN.md."""
from collections import Counter
from math import comb, gcd


def sums_and_energies():
    pairs_checked = 0
    moments_checked = 0
    for m in range(2, 8):
        q = 1 << m
        for k in range(3):
            bound = 2**(2*k+1)*sum(max(1, 2*k)**j for j in range(2*k+1))
            for delta in range(min(k, 1) + 1):
                S = [t for t in range(q) if t % 2 == delta and t.bit_count() <= k]
                sums = Counter((a+b) % q for a in S for b in S)
                assert max(sums.values()) <= bound
                merges = Counter(((a+b) % q, (a*b) % q) for a in S for b in S)
                direct = 0
                for n in range(1-delta, q, 2):
                    products = Counter((n-a)*(n-b) % q for a in S for b in S)
                    direct += sum(x*x for x in products.values())
                    moments_checked += 1
                reduced = 0
                for (a, c), w1 in merges.items():
                    for (b, d), w2 in merges.items():
                        v = gcd(a-b, q)
                        if (c-d) % v == 0:
                            step = q//v
                            if step == 1:
                                reduced += q//2*w1*w2
                            else:
                                n0 = ((c-d)//v)*pow((a-b)//v, -1, step) % step
                                if n0 % 2 == 1-delta:
                                    reduced += v*w1*w2
                        pairs_checked += 1
                assert reduced == direct
                rhs_moment = bound*len(S)**2*(3 + 8*k)
                assert 2*direct <= q*rhs_moment
    return pairs_checked, moments_checked


def entropy():
    # 0.5977 H2(0.041/0.5977) > 0.2155 > 1-2(0.3923).
    assert 5977**5977 > (1 << 2155) * 410**410 * 5567**5567
    for j in range(1, 9):
        # Sum_{l>=j} 2^{-l} binom(l,j) = 2; finite sums are below.
        assert 0 < sum(comb(l, j) << (64-l) for l in range(j, 65)) < (2 << 64)


if __name__ == '__main__':
    pairs, moments = sums_and_energies()
    print(f'multiplicative congruence: {pairs} exact cases, {moments} moments')
    entropy()
    print('entropy: exact integer certificate holds')
