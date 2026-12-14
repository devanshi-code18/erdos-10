#!/usr/bin/env python3
"""Certified upper bound for the Fourier l1 growth rate of the binary tilt.
g(t) = (1-q) + q e(t).  B_b(v) = sum_{k mod 2^b} prod_{i=1}^b |g((k+v)/2^i)| satisfies B_b = L^b 1 with
(Lf)(v) = sum_{k0 in {0,1}} |g((k0+v)/2)| f((k0+v)/2).
Discretize [0,1) into 2^m dyadic intervals; (k0 + I)/2 lies inside one interval of the same partition.
Matrix entry = rigorous sup of |g| on (k0+I)/2  (center value + Lipschitz 2*pi*q * halfwidth, | |g(t)|-|g(s)| | <= 2 pi q |t-s|).
If M h <= lam h componentwise for a positive vector h, then sup_v B_b(v) <= (max h / min h) * lam^b, so
r*(q) <= log2(lam).  Also gives J_b = int_0^1 |F_b| <= 2^{-b} sup B_b (since J_b = 2^{-b} int B_b(u) du).
Usage: tilt_rate_cert.py m q1 q2 ...
"""
import math, sys
def cert(q, m=14, iters=400):
    n = 1 << m
    w = 1.0 / n
    rows = []
    for i in range(n):
        ent = []
        for k0 in (0, 1):
            lo = (k0 + i * w) / 2.0
            hi = (k0 + (i + 1) * w) / 2.0
            c = (lo + hi) / 2.0
            val = math.hypot((1 - q) + q * math.cos(2 * math.pi * c), q * math.sin(2 * math.pi * c))
            val = min(1.0, val + 2 * math.pi * q * (hi - lo) / 2.0 + 1e-12)
            j = int(lo * n)  # interval containing [lo,hi)
            if j >= n: j = n - 1
            ent.append((j, val))
        rows.append(ent)
    h = [1.0] * n
    lam = None
    for _ in range(iters):
        nh = [sum(v * h[j] for j, v in r) for r in rows]
        s = max(nh)
        h = [x / s for x in nh]
    Mh = [sum(v * h[j] for j, v in r) for r in rows]
    lam = max(Mh[i] / h[i] for i in range(n) if h[i] > 0)
    hmin = min(h)
    return lam, hmin, max(h)
if __name__ == '__main__':
    m = int(sys.argv[1])
    for qs in sys.argv[2:]:
        q = float(qs)
        lam, hmin, hmax = cert(q, m)
        print(f"q={q}: lam={lam:.6f}  r*<= {math.log2(lam):.5f}   (h ratio {hmax/hmin:.3g})", flush=True)
