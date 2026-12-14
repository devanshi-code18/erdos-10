"""Branch-and-bound minimum uncovered measure for a finite head at budget 3 (periodic model mod L).
usage: python3 head_bb.py L q1 q2 ...   (any number of primes with orders dividing L)
Bound: uncovered(partial) - sum over remaining primes of max residue coverage restricted to the currently uncovered set
(recomputed at each node).
"""
import sys
import numpy as np
from numba import njit

L = int(sys.argv[1]); qs = [int(x) for x in sys.argv[2:]]
for q in qs: assert pow(2, L, q) == 1, q
T = L**3; W = (T + 63)//64
allm = []; offs = [0]
for q in qs:
    p = [pow(2, a, q) for a in range(L)]
    m = np.zeros((q, W), np.uint64); idx = 0
    for a in range(L):
        for b in range(L):
            for c in range(L):
                r = (p[a]+p[b]+p[c]) % q
                m[r, idx >> 6] |= np.uint64(1) << np.uint64(idx & 63); idx += 1
    keep = [r for r in range(q) if m[r].any()]
    allm.append(m[keep]); offs.append(offs[-1] + len(keep))
M = np.concatenate(allm); offs = np.array(offs, np.int64)
# order primes by decreasing max coverage (helps pruning)
@njit(cache=True)
def popc_and_not(a, cov):
    c = 0
    for w in range(a.shape[0]):
        v = a[w] & ~cov[w]
        while v:
            v &= v - np.uint64(1); c += 1
    return c
@njit(cache=True)
def popc_not(cov, W, pad):
    c = 0
    for w in range(W):
        v = ~cov[w]
        while v:
            v &= v - np.uint64(1); c += 1
    return c - pad
@njit(cache=True)
def bb(M, offs, W, pad, init_best):
    n = offs.shape[0] - 1
    best = init_best
    stack_cov = np.zeros((n + 1, W), np.uint64)
    choice = np.zeros(n, np.int64)
    gains = np.zeros(M.shape[0], np.int64)
    # iterative DFS
    level = 0; choice[0] = -1
    nodes = 0
    while level >= 0:
        choice[level] += 1
        if choice[level] >= offs[level+1] - offs[level]:
            level -= 1; continue
        nodes += 1
        cov = stack_cov[level+1]
        row = M[offs[level] + choice[level]]
        for w in range(W): cov[w] = stack_cov[level][w] | row[w]
        unc = popc_not(cov, W, pad)
        if level == n - 1:
            if unc < best: best = unc
            continue
        # bound
        tot = 0
        for j in range(level+1, n):
            mx = 0
            for t in range(offs[j], offs[j+1]):
                g = popc_and_not(M[t], cov)
                if g > mx: mx = g
            tot += mx
        if unc - tot >= best: continue
        level += 1; choice[level] = -1
    return best, nodes
pad = W*64 - T
best, nodes = bb(M, offs, W, pad, T)
print(f"L={L} head={qs} triples={T} min_uncovered={best} fraction={best/T:.5f} nodes={nodes}")
