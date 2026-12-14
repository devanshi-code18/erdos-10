"""Structure gain: for the primes chosen by greedy (first picks up to a bit budget B),
compare uncovered fraction with greedy residues vs random residues (mean of trials).
usage: python3 structure_gain.py gr/k3_H60.txt k H B trials
"""
import sys, re, random, itertools, math
import numpy as np
from numba import njit

@njit(cache=True)
def uncovered(qs, rs, H, E, L):
    N = E.shape[0]; cov = np.zeros(N, np.uint8)
    for t in range(qs.shape[0]):
        q = qs[t]; r = rs[t]
        pv = np.empty(H, np.int64); p = 1
        for a in range(H):
            pv[a] = p; p = (p*2) % q
        for i in range(N):
            if cov[i]: continue
            s = 0
            for j in range(L[i]): s += pv[E[i, j]]
            if s % q == r: cov[i] = 1
    return N - cov.sum()

f, k, H, B, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
picks = []
for line in open(f):
    m = re.match(r'([\d.]+) (\d+) q=(\d+) ord=(\d+) r=(\d+)', line)
    if m and float(m.group(1)) <= B: picks.append((int(m.group(3)), int(m.group(5))))
rows = []; lens = []
for j in range(k+1):
    for c in itertools.combinations(range(H), j):
        rows.append(list(c)+[0]*(k-j)); lens.append(j)
E = np.array(rows, np.int64).reshape(len(rows), k); L = np.array(lens, np.int64); N = len(L)
qs = np.array([q for q,_ in picks], np.int64); rs = np.array([r for _,r in picks], np.int64)
ug = uncovered(qs, rs, H, E, L)
random.seed(7); ur = []
for _ in range(T):
    rr = np.array([random.randrange(q) for q in qs], np.int64)
    ur.append(uncovered(qs, rr, H, E, L))
prod = 1.0
for q in qs: prod *= (1 - 1/q)
print(f"k={k} H={H} bits<={B} primes={len(qs)} N={N} greedy_unc={ug/N:.4f} random_unc_mean={np.mean(ur)/N:.4f} prod(1-1/q)={prod:.4f}")
