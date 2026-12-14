# Brute-force reference: exact b°(n) (odd primes only) for odd n in [lo, hi), full sieve up to hi.
# Prints n with b°(n) > J, with b°(n). Usage: python3 ref.py lo hi J
import sys, numpy as np, numba as nb

@nb.njit(cache=True)
def sieve(N):
    s = np.ones(N + 1, dtype=np.uint8); s[0] = 0; s[1] = 0
    i = 2
    while i * i <= N:
        if s[i]:
            s[i*i::i] = 0
        i += 1
    return s

@nb.njit(cache=True)
def bodd(n, s, maxw):
    # min s_2(m) over even m <= n-3 with n-m odd prime; brute force over all even m by weight
    best = 99
    m = 0
    # enumerate all even m <= n - 3 would be O(n); instead enumerate by weight via bit combinations
    nbits = 0
    t = n
    while t:
        nbits += 1; t >>= 1
    for w in range(0, maxw + 1):
        # combinations of w positions from 1..nbits-1
        idx = np.empty(w, dtype=np.int64)
        for i in range(w):
            idx[i] = i + 1
        if w > nbits - 1:
            continue
        while True:
            mm = 0
            for i in range(w):
                mm |= (1 << idx[i])
            if mm + 3 <= n and s[n - mm]:
                return w
            i = w - 1
            while i >= 0 and idx[i] == nbits - 1 - (w - 1 - i):
                i -= 1
            if i < 0:
                break
            idx[i] += 1
            for k in range(i + 1, w):
                idx[k] = idx[k - 1] + 1
    return 99

@nb.njit(cache=True)
def run(lo, hi, J, s):
    out = []
    n = lo | 1
    if n < 3:
        n = 3
    while n < hi:
        w = bodd(n, s, J)
        if w > J:
            out.append((n, bodd(n, s, 8)))
        n += 2
    return out

lo, hi, J = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
s = sieve(hi)
for n, w in run(lo, hi, J, s):
    print(n, w)
