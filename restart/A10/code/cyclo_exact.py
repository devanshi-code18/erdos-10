# cyclo_small.py: worst case over F of the fraction of exponent triples (a,b,c) mod Lambda = lcm(Dset)
# for which Phi_d(x) | F(x) - x^a - x^b - x^c for some d in Dset.  For each d the condition is
# zeta_d^a + zeta_d^b + zeta_d^c = beta_d := F(zeta_d); F ranges over Z[x], so (beta_d)_d ranges over
# all tuples (each beta_d any element of Z[zeta_d]; only values that are 3-sums matter).
# Exhaustive: histogram over value tuples, fiber transform, minimum survival.
import numpy as np, math, cmath, itertools, sys
from functools import reduce
D = [int(x) for x in sys.argv[1:]] or [2,3,4,5,6]
lam = reduce(lambda a,b: a*b//math.gcd(a,b), D)
vals = []   # per d: dict value-key -> index
keys = []
for d in D:
    from sympy import cyclotomic_poly, Poly, symbols
    X = symbols('X'); Pd = Poly(cyclotomic_poly(d, X), X); ph = Pd.degree()
    red = []
    for t in range(d):
        cc = Poly(X**t, X).rem(Pd).all_coeffs()[::-1]; cc = [int(u) for u in cc] + [0]*(ph-len(cc)); red.append(cc)
    dic = {}
    tab = np.zeros((d,d,d), dtype=np.int64)
    for a in range(d):
        for b in range(d):
            for c in range(d):
                k = tuple(red[a][i]+red[b][i]+red[c][i] for i in range(ph))
                if k not in dic: dic[k] = len(dic)
                tab[a,b,c] = dic[k]
    vals.append(tab); keys.append(dic)
sizes = [len(k) for k in keys]
strides = []; N = 1
for s in sizes: strides.append(N); N *= s
print("Dset", D, "Lambda", lam, "value counts", sizes, "product", N)
H = np.zeros(N, dtype=np.int64)
r = np.arange(lam)
A, B, C = np.meshgrid(r, r, r, indexing='ij')
idx = np.zeros(A.shape, dtype=np.int64)
for d, tab, st in zip(D, vals, strides):
    idx += tab[A % d, B % d, C % d] * st
np.add.at(H, idx.ravel(), 1)
G = H.reshape(sizes[::-1])  # axis order: last d first
for ax in range(G.ndim):
    tot = G.sum(axis=ax, keepdims=True)
    G = tot - G
surv = G.ravel()
tot = lam**3
m = surv.min()
print("min survival fraction over all F:", m/tot, " (exact", m, "/", tot, ")")
# per-d max single kill fraction, for reference
for d, tab in zip(D, vals):
    cnt = np.bincount(tab.ravel()); print(f"  d={d}: max single-d kill fraction {cnt.max()/d**3:.4f}")
