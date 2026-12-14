# kappa.py: kappa_k(d) = max_beta #{(a_1..a_k) in (Z/d)^k : sum zeta_d^{a_i} = beta} / d^k  (exact counts via
# iterated convolution over the value set, values identified by rounding).  Then the union bound
#   U_k(D) = sum_{d=2}^{D} kappa_k(d) + sum_{d>D} (2 + [d even]) / d^2
# (tail bound PROVED in barriers.md N5: N_k(beta) <= 2 d^{k-2} for odd d, <= 3 d^{k-2} for even d).
import math, cmath, sys
from collections import defaultdict
def kappa(k, d):
    z = [cmath.exp(2j*math.pi*t/d) for t in range(d)]
    key = lambda s: (round(s.real, 8)+0.0, round(s.imag, 8)+0.0)
    dist = {key(0j): (0j, 1)}
    for _ in range(k):
        nd = defaultdict(lambda: [0j, 0])
        for kk, (v, c) in dist.items():
            for w in z:
                s = v + w; kk2 = key(s)
                e = nd[kk2]; e[0] = s; e[1] += c
        dist = {kk: (e[0], e[1]) for kk, e in nd.items()}
    return max(c for v, c in dist.values()) / d**k
def tail(D, terms=200000):
    s = 0.0
    for d in range(D+1, terms): s += (2 + (d % 2 == 0)) / d**2
    # remainder beyond 'terms': <= 3/terms
    return s + 3.0/terms
K = [int(x) for x in sys.argv[1].split(',')]; DMAX = int(sys.argv[2])
for k in K:
    ks = [kappa(k, d) for d in range(2, DMAX+1)]
    best = None
    for D in range(2, DMAX+1):
        U = sum(ks[:D-1]) + tail(D)
        if best is None or U < best[1]: best = (D, U)
    print(f"k={k}: kappa(2..8)=" + ",".join(f"{x:.4f}" for x in ks[:7]) + f"  best union bound U={best[1]:.4f} at D={best[0]}")
