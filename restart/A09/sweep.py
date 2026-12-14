#!/usr/bin/env python3
"""Exact finite experiment on odd-prime hits in dyadic windows.

Run: python3 sweep.py L [max_low_weight=4] [max_free_bits=8]
Rows with m=-1 are the union over the tested m band.
"""
import csv
from math import isqrt
import sys


def primes(N):
    sieve = bytearray(N)
    sieve[3::2] = b'\x01' * (N//2-1)
    for p in range(3, isqrt(N-1)+1, 2):
        if sieve[p]:
            start, step = p*p, 2*p
            sieve[start::step] = bytes(1+(N-1-start)//step)
    # Python's base-2 parser packs the sieve into a single bit vector in C.
    digits = bytes([48, 49] + [48]*254)
    return int(sieve.translate(digits)[::-1], 2)


def low_layers(base, m, K, mask):
    layers = [base]*(K+1)
    for i in range(m):
        d = 1 << i
        upto = min(K, i+1)
        for k in range(upto, 0, -1):
            layers[k] |= layers[k-1] << d & mask
        if upto < K:
            layers[upto+1:] = [layers[upto]]*(K-upto)
    return layers


def self_test():
    N = 1 << 9
    P = primes(N)
    mask = (1 << N)-1
    Ps = [p for p in range(3, N, 2) if all(p % q for q in range(3, isqrt(p)+1, 2))]
    assert P == sum(1 << p for p in Ps)
    for m in range(1, 9):
        q = 1 << m
        base = P
        for j in range(4):
            if j:
                base |= base << (q << (j-1)) & mask
            for k, bits in enumerate(low_layers(base, m, 4, mask)):
                for n in range(N):
                    brute = any(0 <= n-p < q << j and ((n-p) % q).bit_count() <= k
                                for p in Ps)
                    assert brute == ((bits >> n) & 1)


def rows(L, K, J):
    N = 1 << L
    mask = (1 << N) - 1
    P = primes(N)
    mlo, mhi = (L+2)//3, L//2
    J = min(J, L-2-mhi)
    band = mask ^ ((1 << (N//2))-1)
    even = band & int.from_bytes(b'\x55'*(N//8), 'little')
    odd = band ^ even

    def row(m, j, k, bits):
        vals = (even & ~bits, odd & ~bits)
        nums = [item for bad in vals
                for item in (bad.bit_count(), (bad & -bad).bit_length()-1 if bad else 0)]
        return L, m, j, k, *nums

    union = [[0]*(K+1) for _ in range(J+1)]
    for m in range(mlo,mhi+1):
        base = P
        for j in range(J+1):
            if j:
                base |= base << (1 << (m+j-1)) & mask
            for k, bits in enumerate(low_layers(base,m,K,mask)):
                yield row(m,j,k,bits)
                union[j][k] |= bits
    for j in range(J+1):
        for k, bits in enumerate(union[j]):
            yield row(-1,j,k,bits)


if __name__ == '__main__':
    if not 2 <= len(sys.argv) <= 4:
        raise SystemExit('usage: sweep.py L [K=4] [J=8]')
    L, K, J = list(map(int, sys.argv[1:])) + [4,8][len(sys.argv)-2:]
    if not 9 <= L <= 27 or not 0 <= K <= 10 or not 0 <= J <= 12:
        raise SystemExit('out of range')
    self_test()
    w = csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(('L','m','j','k','even_misses','even_first','odd_misses','odd_first'))
    w.writerows(rows(L,K,J))
