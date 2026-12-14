#!/usr/bin/env python3
"""Phase 4 numerics for the near-1/2 tilt route.
R_d = (d/N) * sum_{n<N, d|n} w(n) - 1 for odd d,   w(n) = prod_j (1+eps*(2n_j-1)),  N = 2^L, eps = 2q-1.
(a) Mersenne moduli d = 2^t - 1: structural bias (n = A 2^t + B with A+B = d forces s2(n)=t).
(b) S(D) = sum_{odd d<=D} |R_d|/d for D = 2^{tau L}: the Type I quantity the circle-method main term needs (<< x^{-delta}).
"""
import math, random, sys
from multiprocessing import Pool
def R(args):
    d, L, eps = args
    N = 1 << L
    cnt = [0] * (L + 1)
    for m in range(0, N, d):
        cnt[m.bit_count()] += 1
    S = sum(c * (1 + eps) ** k * (1 - eps) ** (L - k) for k, c in enumerate(cnt))
    return d, S * d / N - 1
if __name__ == '__main__':
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 28
    out = []
    for eps in (0.02, 0.05, 0.1):
        jobs = [((1 << t) - 1, L, eps) for t in range(2, L // 2 + 2)]
        with Pool(64) as P:
            res = P.map(R, jobs)
        print(f"eps={eps} L={L} Mersenne d=2^t-1:", ", ".join(f"t={int(math.log2(d+1))}:{r:+.3f}" for d, r in res))
    random.seed(1)
    for eps in (0.02, 0.05, 0.1):
        for tau in (0.25, 0.35, 0.45):
            D = int(2 ** (tau * L))
            ds = sorted(set(random.randrange(3, D, 2) for _ in range(600)))
            with Pool(150) as P:
                res = P.map(R, [(d, L, eps) for d in ds])
            # estimate S(D) = sum_{odd d<=D}|R_d|/d by stratified sampling over dyadic shells
            shells = {}
            for d, r in res:
                shells.setdefault(int(math.log2(d)), []).append(abs(r))
            est = 0.0
            for k, v in shells.items():
                lo, hi = max(3, 1 << k), min(D, 1 << (k + 1))
                nodd = max(0, (hi - lo) // 2)
                est += nodd * (sum(v) / len(v)) / (1.5 * (1 << k))
            med = sorted(abs(r) for d, r in res)[len(res) // 2]
            print(f"eps={eps} L={L} tau={tau}: median|R_d|={med:.2e}  est S(D)={est:.3e}  log2 S/L={math.log2(est)/L:+.3f}")
