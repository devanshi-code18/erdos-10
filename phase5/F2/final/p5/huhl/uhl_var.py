#!/usr/bin/env python3
"""Direct numerical test of UHL+ (variance of r(n) = sum_{s in S_k} Lambda(n-s) around the W-trick model r_w).
N = 2^L, S_k = {s < N/2 : s_2(s) = k}, n sampled uniformly in (N/2, N].  Lambda via a prime bitmap (prime powers ignored),
Lambda_w(m) = (W/phi(W)) 1_{(m,W)=1}.  Reports E|r - r_w|^2 / |S_k|^2 (density-1 needs -> 0 as w grows), and / (|S_k| L) (H_UHL scale),
and the fraction of sampled n with r(n) = 0.
"""
import numpy as np, math, sys, itertools
L = int(sys.argv[1]); N = 1 << L
K = [int(x) for x in sys.argv[2].split(",")]
nsamp = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
sieve[4::2] = False
for i in range(3, math.isqrt(N) + 1, 2):
    if sieve[i]: sieve[i * i::2 * i] = False
logw = np.log(np.arange(1, N + 2, dtype=np.float64))
rng = np.random.default_rng(7)
ns = rng.integers(N // 2 + 1, N + 1, nsamp)
for k in K:
    S = np.array([sum(1 << e for e in c) for c in itertools.combinations(range(L - 1), k)], dtype=np.int64)
    for w in (7, 13, 23):
        W = math.prod(p for p in range(2, w + 1) if all(p % d for d in range(2, p)))
        phiW = W
        for p in range(2, w + 1):
            if all(p % d for d in range(2, p)): phiW = phiW // p * (p - 1)
        cop = np.gcd(np.arange(W), W) == 1
        tot2 = 0.0; zeros = 0; rw_min = 1e18
        for i in range(0, nsamp, 2000):
            blk = ns[i:i + 2000]
            M = blk[:, None] - S[None, :]               # n - s
            valid = M >= 2
            Mi = np.where(valid, M, 0)
            r = np.where(valid & sieve[Mi], np.log(np.maximum(Mi, 2)), 0.0).sum(1)
            rw = np.where(valid & cop[Mi % W], (W / phiW), 0.0).sum(1)
            tot2 += ((r - rw) ** 2).sum(); zeros += int((r == 0).sum()); rw_min = min(rw_min, rw.min())
        m2 = tot2 / nsamp; sz = len(S)
        print(f"L={L} k={k} |S_k|={sz} w={w}: E|r-r_w|^2/|S_k|^2 = {m2/sz**2:.4f}   /(|S_k| L ln2) = {m2/(sz*L*math.log(2)):.3f}   frac r=0: {zeros/nsamp:.5f}   min r_w/|S_k| = {rw_min/sz:.3f}", flush=True)
