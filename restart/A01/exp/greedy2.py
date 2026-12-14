"""Greedy covering-capacity experiment (numba).
Elements: s in S_k with s < 2^H (all subsets of [0,H) of size <= k).
Candidates: odd primes q (with order info); (q, r) covers {s : s = r mod q}.
Lazy greedy maximizing newly covered / log2 q. Prints trajectory (bits, uncovered).
usage: python3 greedy.py k H Qsmall Qord ordmax [stop_unc]
"""
import sys, math, heapq, itertools
import numpy as np
from numba import njit
import sympy

@njit(cache=True)
def best(q, H, E, L, covered, hist, touched):
    pv = np.empty(H, np.int64)
    p = 1
    for a in range(H):
        pv[a] = p; p = (p * 2) % q
    nt = 0; bc = 0; rb = 0
    N = E.shape[0]
    for i in range(N):
        if covered[i]: continue
        r = 0
        for j in range(L[i]): r += pv[E[i, j]]
        r %= q
        if hist[r] == 0:
            touched[nt] = r; nt += 1
        hist[r] += 1
        if hist[r] > bc: bc = hist[r]; rb = r
    for t in range(nt): hist[touched[t]] = 0
    return bc, rb

def best_big(q, H, E, L, covered):
    pv = [pow(2, a, q) for a in range(H)]
    from collections import Counter
    idx = np.nonzero(covered == 0)[0]
    sub = E[idx]; ln = L[idx]
    # vectorized residues with python ints (object) to avoid overflow
    P = np.array(pv, dtype=object)
    res = np.zeros(len(idx), dtype=object)
    for j in range(E.shape[1]):
        m = ln > j
        res[m] = res[m] + P[sub[m, j]]
    res = res % q
    c = Counter(res.tolist())
    if not c: return 0, 0
    r, bc = c.most_common(1)[0]
    return bc, r

def apply_big(q, r, H, E, L, covered):
    pv = [pow(2, a, q) for a in range(H)]
    idx = np.nonzero(covered == 0)[0]
    P = np.array(pv, dtype=object); sub = E[idx]; ln = L[idx]
    res = np.zeros(len(idx), dtype=object)
    for j in range(E.shape[1]):
        m = ln > j
        res[m] = res[m] + P[sub[m, j]]
    hit = idx[(res % q) == r]
    covered[hit] = 1
    return len(hit)

@njit(cache=True)
def apply(q, r, H, E, L, covered):
    pv = np.empty(H, np.int64)
    p = 1
    for a in range(H):
        pv[a] = p; p = (p * 2) % q
    c = 0
    for i in range(E.shape[0]):
        if covered[i]: continue
        rr = 0
        for j in range(L[i]): rr += pv[E[i, j]]
        if rr % q == r:
            covered[i] = 1; c += 1
    return c

def main():
    k, H = int(sys.argv[1]), int(sys.argv[2])
    Qs, Qo, ordmax = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    stop = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    extra = sys.argv[7] if len(sys.argv) > 7 else None
    rows = []
    for j in range(k + 1):
        for c in itertools.combinations(range(H), j):
            rows.append(list(c) + [0] * (k - j))
    E = np.array(rows, dtype=np.int64).reshape(len(rows), k)
    L = np.array([0] * 1 + [0] * 0, dtype=np.int64)
    L = np.array([sum(1 for _ in [0])] , dtype=np.int64)
    lens = []
    for j in range(k + 1):
        lens += [j] * math.comb(H, j)
    L = np.array(lens, dtype=np.int64)
    N = len(L)
    cand = []
    for q in sympy.primerange(3, Qo + 1):
        if q <= Qs:
            cand.append(q)
        else:
            o = sympy.n_order(2, q)
            if o <= ordmax: cand.append(q)
    if extra:
        import json
        js = json.load(open(extra)); cs=set(cand)
        for dstr, fl in js.items():
            if fl is None or int(dstr) > ordmax: continue
            for q in fl:
                if 2 < q < 2**59 and q not in cs: cand.append(q); cs.add(q)
    big = [q for q in cand if q > 10**7]
    maxq = max(q for q in cand if q <= 10**7)
    hist = np.zeros(maxq + 1, np.int64)
    touched = np.zeros(N + 1, np.int64)
    covered = np.zeros(N, np.uint8)
    unc = N
    pq = []
    def BEST(q):
        return best_big(q, H, E, L, covered) if q > 10**7 else best(q, H, E, L, covered, hist, touched)
    for q in cand:
        c, r = BEST(q)
        heapq.heappush(pq, (-c / math.log2(q), q))
    bits = 0.0
    print(f"# k={k} H={H} N={N} cands={len(cand)}", flush=True)
    print(f"{bits:.2f} {unc}")
    while pq and unc > stop:
        s, q = heapq.heappop(pq)
        c, r = BEST(q)
        if c == 0: continue
        sc = c / math.log2(q)
        if pq and -sc > pq[0][0] + 1e-12:
            heapq.heappush(pq, (-sc, q)); continue
        got = apply_big(q, r, H, E, L, covered) if q > 10**7 else apply(q, r, H, E, L, covered)
        unc -= got; bits += math.log2(q)
        print(f"{bits:.2f} {unc} q={q} ord={sympy.n_order(2,q)} r={r} cov={got}", flush=True)


main()
