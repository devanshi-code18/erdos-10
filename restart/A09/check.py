#!/usr/bin/env python3
"""Finite checks for A09; no probabilistic arithmetic, no third-party packages."""

from itertools import combinations
from math import comb, gcd, prod


def dyadic():
    cases = 0
    for m in range(1, 7):
        q = 1 << m
        for j in range(6):
            h = q << j
            for n in range(h + q, h + 2 * q):
                delta = (n + 1) % 2
                for k in range(m + 1):
                    compatible = {(n - t) % q for t in range(q)
                                  if t % 2 == delta and t.bit_count() <= k}
                    assert len(compatible) == sum(comb(m - 1, e)
                                                  for e in range(k + 1 - delta))
                    assert all(a % 2 for a in compatible)
                    if m >= 2 and k >= delta:
                        one = sum((a + q//2) % q not in compatible for a in compatible)
                        assert one == comb(m - 2, k-delta)
                for d in range(h):
                    u, t = divmod(d, q)
                    assert n - d >= 2 and u < 1 << j
                    assert d.bit_count() == u.bit_count() + t.bit_count()
                    if (n - d) % 2:
                        assert t % 2 == delta
                    cases += 1
    return cases


def mersenne():
    cases = 0
    for m in range(2, 9):
        q = (1 << m) - 1
        for u in range(1 << m):
            for t in range(q):
                d = q * u + t
                expected = (u.bit_count() + (t-u).bit_count() if u <= t
                            else (u-1).bit_count() + m - (u-t-1).bit_count())
                assert d.bit_count() == expected
                if u and t == 0:
                    assert expected == m
                cases += 1
        for j in range(m - 1):
            for v in range(1 << (m-j)):
                t = (1 << j) - 1 + (v << j)
                if t >= q:
                    continue
                for u in range(1 << j):
                    d = q * u + t
                    assert d.bit_count() == j + v.bit_count()
                    if u > t:
                        assert d.bit_count() >= m - j
                    cases += 1
    factors = {3: (7,), 5: (31,), 7: (127,), 11: (23, 89)}
    for m, primes in factors.items():
        q = (1 << m) - 1
        assert prod(primes) == q
        for j in range(m - 1):
            for n in range(2*q):
                ts = [(1 << j) - 1 + (1 << (j+a)) for a in range(m-j)]
                if m-j > len(primes):
                    assert any(gcd(n-t, q) == 1 for t in ts)
                for t in ts:
                    if gcd(n-t, q) != 1:
                        continue
                    e = (n - 1 - t) % 2
                    assert gcd(n-t-e*q, 2*q) == 1
                    for u in (0, (1 << j) - 1):
                        assert ((q*u+t-t-e*q) % (2*q) == 0) == (u % 2 == e)
    # The strict candidate-count condition cannot be omitted.
    assert gcd(1713 - 1023, 2047) == 23
    assert gcd(1713 - 1535, 2047) == 89
    return cases


def sparse_lifts():
    cases = 0
    for m in range(2, 9):
        q = (1 << m) - 1
        for r in range(1, 5):
            for K in range(1, min(m, 5)):
                counts = [0] * q
                for k in range(K + 1):
                    for positions in combinations(range(r*m), k):
                        d = sum(1 << a for a in positions)
                        counts[d % q] += 1
                        coeff = [0] * m
                        for a in positions:
                            coeff[a % m] += 1
                        while max(coeff) > 1:
                            a = next(i for i, c in enumerate(coeff) if c > 1)
                            coeff[a] -= 2
                            coeff[(a+1) % m] += 1
                        assert sum(c << a for a, c in enumerate(coeff)) == d % q
                        cases += 1
                assert counts[0] == 1
                assert max(counts) <= r**K * sum(K**e for e in range(K+1))
    return cases


def moving_crt():
    # A toy cover of [1,10]. Strip out the parity covered by 2 and reindex.
    cover = {2: 0, 3: 0, 5: 0, 7: 0, 11: 1}
    assert all(any(z % p == a for p, a in cover.items()) for z in range(1, 11))
    odd_cover = {p: ((a - 1)*pow(2, -1, p)) % p for p, a in cover.items() if p != 2}
    P = prod(cover)
    cases = 0
    for q in (4096, 8192):
        window = 4 * q
        for b in (5, 6, 13):
            congruences = {p: q*(a-b) % p for p, a in odd_cover.items()}
            congruences[2] = 1
            a = sum(res * (P//p) * pow(P//p, -1, p)
                    for p, res in congruences.items()) % P
            assert 0 < a < q and a % 2
            for low in range(q):
                z = b*q + low
                for v in range(5):
                    d = a + q*(b-v)
                    if z - window < d <= z:
                        assert d > max(odd_cover) and any(d % p == 0 for p in odd_cover)
                        cases += 1
    return cases


def entropy_certificate():
    # (0.55) H_2(0.03298/0.55) > 0.18001.
    # Equiv. (27500^27500 / (1649^1649 * 25851^25851))^2 > 2^18001.
    assert pow(27500, 55000) > (1 << 18001) * pow(1649, 3298) * pow(25851, 51702)


if __name__ == '__main__':
    for check in (dyadic, mersenne, sparse_lifts, moving_crt):
        print(f'{check.__name__}: {check()} exact cases')
    entropy_certificate()
    print('entropy_certificate: exact integer inequality holds')
