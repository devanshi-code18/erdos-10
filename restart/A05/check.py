#!/usr/bin/env python3
"""Exhaustive small-instance checks; proofs do not rely on these ranges."""
from collections import Counter, defaultdict
from math import comb


def digits(value, places):
    return sum(((value >> i) & 1) << j for j, i in enumerate(places))


def check_borrows(max_bits):
    cases = 0
    for length in range(1, max_bits + 1):
        limit = 1 << length
        for n in range(limit):
            for p in range(limit):
                r = (n - p) % limit
                b = total = 0
                for i in range(length):
                    low = (1 << i) - 1
                    assert b == int((n & low) < (p & low))
                    a, c = (n >> i) & 1, (p >> i) & 1
                    nex = b if a == c else c
                    assert a - c - b + 2*nex == (a ^ c ^ b) == ((r >> i) & 1)
                    total += b
                    b = nex
                assert b == int(n < p)
                if n >= p:
                    assert r.bit_count() == n.bit_count() - p.bit_count() + total
                cases += 1
    return cases


def check_cylinders(max_bits):
    cases = 0
    for L in range(1, max_bits + 1):
        limit = 1 << L
        mask = limit - 1
        for free in range(limit):
            places = [i for i in range(L) if (free >> i) & 1]
            d = len(places)
            fixed = mask ^ free
            cubes = defaultdict(list)
            for p in range(limit):
                cubes[p & fixed].append(p)
            for n in range(limit):
                for cube in cubes.values():
                    proj = {digits((n-p) & mask, places) for p in cube}
                    assert proj == set(range(1 << d))
                    actual = Counter((n-p).bit_count() for p in cube if p <= n)
                    for k in range(d + 1):
                        assert sum(actual[j] for j in range(k + 1)) <= sum(comb(d, j) for j in range(k + 1))
                    if n == mask and cube[0] == fixed:
                        assert actual == Counter({j: comb(d, j) for j in range(d + 1)})
                    cases += 1
    return cases


def check_mersenne_removal(max_bits, a, b):
    cases = 0
    for L in range(1, max_bits + 1):
        n = (1 << L) - 1
        for p in range(1, n + 1):
            m = p.bit_length()
            zeros = m - p.bit_count()
            if b*zeros > a*m:
                assert b*(n-p).bit_count() > a*L
            cases += 1
    return cases


def check_transference(max_length):
    cases = 0
    for m in range(1, max_length + 1):
        top = 1 << (m - 1)
        for mask in range(top):
            for assignment in range(top):
                if assignment & ~mask:
                    continue
                for n in range(2*top, 4*top):
                    v = n
                    for i in range(m - 1):
                        b = 1 << i
                        if (v ^ assignment) & mask & b:
                            v -= b
                    assert top <= v < 4*top
                    u = top + v % top
                    assert u & mask == assignment
                    assert 0 <= n-u and (n-u).bit_count() <= mask.bit_count()+1
                    cases += 1
    return cases


if __name__ == '__main__':
    print(f'borrow pairs: {check_borrows(9):,}')
    print(f'cylinder/target pairs: {check_cylinders(7):,}')
    print(f'removal comparisons: {sum(check_mersenne_removal(15, a, b) for a,b in [(1,4),(21,80),(1,3)]):,}')
    print(f'transference comparisons: {check_transference(7):,}')
