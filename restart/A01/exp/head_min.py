"""Exact minimum uncovered measure for a finite head of primes at budget 3 (periodic model).
Head primes have orders dividing L; triples (a,b,c) uniform in (Z/L)^3; prime q with residue r covers {2^a+2^b+2^c = r mod q}.
min over all residue choices of the uncovered fraction (exhaustive with bitsets, numba).
usage: python3 head_min.py L q1 q2 ...
"""
import sys, itertools
import numpy as np
from numba import njit

L = int(sys.argv[1]); qs = [int(x) for x in sys.argv[2:]]
for q in qs: assert pow(2, L, q) == 1
T = L**3; W = (T + 63)//64
masks = []  # per prime: array (q, W) of uint64
for q in qs:
    m = np.zeros((q, W), np.uint64)
    p = [pow(2, a, q) for a in range(L)]
    idx = 0
    for a in range(L):
        for b in range(L):
            for c in range(L):
                r = (p[a]+p[b]+p[c]) % q
                m[r, idx >> 6] |= np.uint64(1) << np.uint64(idx & 63)
                idx += 1
    # keep only residues that cover something; drop dominated duplicates
    keep = [r for r in range(q) if m[r].any()]
    masks.append(m[keep])
@njit(cache=True)
def popc(x):
    c = 0
    for w in x:
        v = w
        while v:
            v &= v - np.uint64(1); c += 1
    return c
@njit(cache=True)
def search(ms0, ms1, ms2, ms3, ms4, ms5, W):
    best = 1 << 62
    acc = np.zeros(W, np.uint64)
    for i0 in range(ms0.shape[0]):
        for i1 in range(ms1.shape[0]):
            for i2 in range(ms2.shape[0]):
                for i3 in range(ms3.shape[0]):
                    for i4 in range(ms4.shape[0]):
                        for i5 in range(ms5.shape[0]):
                            c = 0
                            for w in range(W):
                                v = ms0[i0, w] | ms1[i1, w] | ms2[i2, w] | ms3[i3, w] | ms4[i4, w] | ms5[i5, w]
                                v = ~v
                                while v:
                                    v &= v - np.uint64(1); c += 1
                            if c < best: best = c
    return best
while len(masks) < 6: masks.append(np.zeros((1, W), np.uint64))
pad = W*64 - T  # padded bits count as uncovered; subtract
b = search(*masks[:6], W) - pad
print(f"L={L} head={qs} triples={T} min_uncovered={b} fraction={b/T:.5f}")
