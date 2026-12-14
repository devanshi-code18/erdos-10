# Implementation B: backward from n.
# For each odd n in [LO, HI) scan the even shifts m with s_2(m) <= 2 in increasing order and stop at the
# first m with n - m an odd prime. n - m is looked up in a byte sieve of the window [B - 2^K2, B + W);
# shifts m >= 2^K2 are tested with Miller-Rabin, bases 2,3,5,7,11,13,17 (deterministic below
# 341,550,071,728,321 > 2^48, Jaeschke), using 14-bit-chunk modular multiplication (no 128-bit arithmetic).
# Prints every odd n in [LO,HI) with no such prime (b°(n) >= 3).  n = 1 is skipped.
# Usage: python3 bwd.py LO HI [K2=21] [logW=24] [threads]
import sys, time, numpy as np, numba as nb
from numba import prange

LIMIT = 1 << 48

@nb.njit(cache=True)
def mulmod(a, b, n):
    r = (a * (b >> 42)) % n
    r = ((r << 14) + a * ((b >> 28) & 16383)) % n
    r = ((r << 14) + a * ((b >> 14) & 16383)) % n
    r = ((r << 14) + a * (b & 16383)) % n
    return r

@nb.njit(cache=True)
def powmod(a, e, n):
    r = 1
    a = a % n
    while e > 0:
        if e & 1:
            r = mulmod(r, a, n)
        a = mulmod(a, a, n)
        e >>= 1
    return r

SMALL = np.array([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], dtype=np.int64)
BASES = np.array([2, 3, 5, 7, 11, 13, 17], dtype=np.int64)

@nb.njit(cache=True)
def is_prime(n, small, bases):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    if n < 2209:
        return True
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = powmod(a, d, n)
        if x == 1 or x == n - 1:
            continue
        ok = False
        for _ in range(s - 1):
            x = mulmod(x, x, n)
            if x == n - 1:
                ok = True
                break
        if not ok:
            return False
    return True

@nb.njit(cache=True)
def base_primes(lim):
    c = np.zeros(lim + 1, dtype=np.uint8)
    out = []
    for i in range(3, lim + 1, 2):
        if c[i] == 0:
            out.append(i)
            for j in range(i * i, lim + 1, 2 * i):
                c[j] = 1
    return np.array(out, dtype=np.int64)

@nb.njit(cache=True)
def window_sieve_bits(L, cnt, bp):
    # bit j set iff L + 2j is an odd prime (L odd); 64-bit words, little-endian bit order
    nw = (cnt + 63) // 64 + 2
    bits = np.full(nw, np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
    # clear the tail beyond cnt
    for j in range(cnt, nw * 64):
        bits[j >> 6] &= ~(np.uint64(1) << np.uint64(j & 63))
    top = L + 2 * cnt
    j = 0
    while j < cnt and L + 2 * j < 3:
        bits[j >> 6] &= ~(np.uint64(1) << np.uint64(j & 63))
        j += 1
    for q in bp:
        if q * q >= top:
            break
        lo = L if L > q * q else q * q
        f = ((lo + q - 1) // q) * q
        if f % 2 == 0:
            f += q
        k = (f - L) // 2
        while k < cnt:
            bits[k >> 6] &= ~(np.uint64(1) << np.uint64(k & 63))
            k += q
    return bits

@nb.njit(cache=True)
def segment(B, W, HI, K2, ms, bp, small, bases, out):
    S2 = 1 << K2
    L = B - S2 + 1
    cnt = (W + S2) // 2
    bits = window_sieve_bits(L, cnt, bp)
    nout = 0
    nsurv = 0
    half = S2 // 2
    hw = W // 2
    nwords = hw // 64
    # the first NV shifts (smallest m) are looked up for 64 consecutive n at a time
    NV = min(64, ms.shape[0])
    for w in range(nwords):
        acc = np.uint64(0)
        for t in range(NV):
            j = w * 64 + half - ms[t] // 2
            q = j >> 6
            r = np.uint64(j & 63)
            if r == 0:
                acc |= bits[q]
            else:
                acc |= (bits[q] >> r) | (bits[q + 1] << (np.uint64(64) - r))
        z = ~acc
        while z != 0:
            b = 0
            while ((z >> np.uint64(b)) & np.uint64(1)) == 0:
                b += 1
            z &= z - np.uint64(1)
            i = w * 64 + b
            n = B + 1 + 2 * i
            if n >= HI:
                continue
            if n < 3:
                continue
            found = False
            for t in range(NV, ms.shape[0]):
                m = ms[t]
                if m + 3 > n:
                    break
                jj = i + half - m // 2
                if (bits[jj >> 6] >> np.uint64(jj & 63)) & np.uint64(1):
                    found = True
                    break
            if found:
                continue
            nsurv += 1
            a = K2
            while a < 62 and not found:
                A = 1 << a
                if A + 3 > n:
                    break
                if is_prime(n - A, small, bases):
                    found = True
                    break
                for bb in range(1, a):
                    m = A + (1 << bb)
                    if m + 3 > n:
                        break
                    if is_prime(n - m, small, bases):
                        found = True
                        break
                a += 1
            if not found:
                if nout < out.shape[0]:
                    out[nout] = n
                nout += 1
    return nout, nsurv

@nb.njit(parallel=True, cache=True)
def batch(B0, nseg, W, HI, K2, ms, bp, small, bases, cap):
    res = np.zeros((nseg, cap), dtype=np.int64)
    cnts = np.zeros(nseg, dtype=np.int64)
    survs = np.zeros(nseg, dtype=np.int64)
    for s in prange(nseg):
        o = np.zeros(cap, dtype=np.int64)
        c, sv = segment(B0 + s * W, W, HI, K2, ms, bp, small, bases, o)
        cnts[s] = c
        survs[s] = sv
        for t in range(min(c, cap)):
            res[s, t] = o[t]
    return res, cnts, survs

def main():
    LO, HI = int(sys.argv[1]), int(sys.argv[2])
    K2 = int(sys.argv[3]) if len(sys.argv) > 3 else 21
    W = 1 << (int(sys.argv[4]) if len(sys.argv) > 4 else 24)
    if len(sys.argv) > 5:
        nb.set_num_threads(int(sys.argv[5]))
    assert HI <= LIMIT and LO % 2 == 0 and W % 2 == 0
    ms = sorted({0} | {1 << a for a in range(1, K2)} | {(1 << a) + (1 << b) for a in range(2, K2) for b in range(1, a)})
    ms = np.array(ms, dtype=np.int64)
    import math
    bp = base_primes(math.isqrt(HI) + 2)
    small, bases = SMALL, BASES
    cap = 64
    nseg_total = (HI - LO + W - 1) // W
    per = 4 * nb.get_num_threads()
    found = []
    surv_total = 0
    t0 = time.time()
    for s0 in range(0, nseg_total, per):
        k = min(per, nseg_total - s0)
        res, cnts, survs = batch(LO + s0 * W, k, W, HI, K2, ms, bp, small, bases, cap)
        assert cnts.max() <= cap, "segment output overflow"
        surv_total += int(survs.sum())
        for s in range(k):
            found.extend(int(x) for x in res[s, :cnts[s]])
    found.sort()
    for n in found:
        print(n)
    sys.stderr.write(f"# B LO={LO} HI={HI} K2={K2} W={W} shifts={len(ms)} survivors_after_window={surv_total} exceptions={len(found)} time={time.time()-t0:.1f}s\n")

if __name__ == "__main__":
    main()
