# kappa_exact.py: exact kappa_k(d) = max_beta N_k(beta)/d^k with values in Z[zeta_d] represented exactly
# as coefficient vectors of x^a mod Phi_d(x) (basis 1..x^{phi(d)-1}); then the union bound U_k(D).
import sys
from collections import Counter
from sympy import cyclotomic_poly, Poly, symbols
x = symbols('x')
def reductions(d):
    P = Poly(cyclotomic_poly(d, x), x)
    out = []
    for a in range(d):
        r = Poly(x**a, x).rem(P)
        c = r.all_coeffs()[::-1]
        phi = P.degree()
        c = [int(t) for t in c] + [0]*(phi - len(c))
        out.append(tuple(c))
    return out
def kappa(k, d):
    red = reductions(d)
    dist = Counter({tuple([0]*len(red[0])): 1})
    for _ in range(k):
        nd = Counter()
        for v, c in dist.items():
            for w in red:
                nd[tuple(p+q for p, q in zip(v, w))] += c
        dist = nd
    return max(dist.values()), d**k
def tail(D, terms=400000):
    s = 0.0
    for d in range(D+1, terms): s += (2 + (d % 2 == 0)) / d**2
    return s + 3.0/terms
K = [int(t) for t in sys.argv[1].split(',')]; DMAX = int(sys.argv[2])
for k in K:
    ks = []
    for d in range(2, DMAX+1):
        num, den = kappa(k, d); ks.append(num/den)
    best = min(((sum(ks[:D-1]) + tail(D)), D) for D in range(2, DMAX+1))
    print(f"k={k}: kappa(2..10)=" + ",".join(f"{t:.5f}" for t in ks[:9]) + f"  U_k={best[0]:.4f} at D={best[1]}", flush=True)
