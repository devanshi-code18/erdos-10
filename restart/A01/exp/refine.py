"""Coordinate-descent refinement of residues for a fixed prime set (from a greedy run, bit budget B).
usage: python3 refine.py greedyfile k H B
"""
import sys, re, itertools
import numpy as np
from numba import njit

@njit(cache=True)
def residues(q, H, E, L):
    pv = np.empty(H, np.int64); p = 1
    for a in range(H):
        pv[a] = p; p = (p*2) % q
    N = E.shape[0]; res = np.empty(N, np.int64)
    for i in range(N):
        s = 0
        for j in range(L[i]): s += pv[E[i, j]]
        res[i] = s % q
    return res

@njit(cache=True)
def best_given(res, q, cnt, own, hist):
    # elements whose cover count excluding this prime is 0
    N = res.shape[0]; bc = -1; br = 0
    for i in range(N):
        c = cnt[i] - (1 if res[i] == own else 0)
        if c == 0:
            hist[res[i]] += 1
    for r in range(q):
        if hist[r] > bc: bc = hist[r]; br = r
        hist[r] = 0
    return br, bc

f, k, H, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
picks = []
for line in open(f):
    m = re.match(r'([\d.]+) (\d+) q=(\d+) ord=(\d+) r=(\d+)', line)
    if m and float(m.group(1)) <= B: picks.append([int(m.group(3)), int(m.group(5))])
rows = []; lens = []
for j in range(k+1):
    for c in itertools.combinations(range(H), j):
        rows.append(list(c)+[0]*(k-j)); lens.append(j)
E = np.array(rows, np.int64).reshape(len(rows), k); L = np.array(lens, np.int64); N = len(L)
R = [residues(q, H, E, L) for q, _ in picks]
cnt = np.zeros(N, np.int64)
for (q, r), res in zip(picks, R): cnt += (res == r)
print('start uncovered', (cnt == 0).sum()/N)
hist = np.zeros(max(q for q, _ in picks)+1, np.int64)
for it in range(20):
    changed = 0
    for t, ((q, r), res) in enumerate(zip(picks, R)):
        br, bc = best_given(res, q, cnt, r, hist)
        cur = int(((cnt - (res == r)) == 0)[res == r].sum())
        if bc > cur:
            cnt -= (res == r); cnt += (res == br); picks[t][1] = br; changed += 1
    print('pass', it, 'changed', changed, 'uncovered', (cnt == 0).sum()/N, flush=True)
    if changed == 0: break
