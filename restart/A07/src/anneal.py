# Simulated annealing over congruence classes of n (residues mod a set of primes, each prime fixed or free),
# maximising the model count of the class:  log2 count = (k-1) - sum_{fixed q} log2 q + s * log2(1 - 2 C_P / ln x),
# s = candidates n - m (m even, s_2(m) <= J) not divisible by any fixed prime, C_P = prod_{fixed} q/(q-1).
# Usage: python3 anneal.py J k [iters=200000] [seed=1]
import sys, math, json, os, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import odd_primes
from ce import cands

def main():
    J, k = int(sys.argv[1]), int(sys.argv[2])
    iters = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rnd = random.Random(seed)
    so = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'small_order_primes_d90.json')))
    P = sorted(set(odd_primes(200)) | {q for q in so if q < 2 ** 40})
    ms = cands(k, J); C = len(ms)
    lnx = math.log(1.5 * 2 ** k)
    # index lists: for prime q, residue r -> candidate indices with m = r mod q
    idx = {}
    for q in P:
        rm = ms % q
        order = np.argsort(rm, kind='stable'); srt = rm[order]
        idx[q] = (order, srt)
    def members(q, r):
        order, srt = idx[q]
        lo = np.searchsorted(srt, r, 'left'); hi = np.searchsorted(srt, r, 'right')
        return order[lo:hi]
    kc = np.zeros(C, dtype=np.int32)
    state = {}  # q -> residue (fixed primes)
    def score(s, CP, ld):
        p = 2 * CP / lnx
        if p >= 1: return (k - 1) + ld if s == 0 else -1e9
        return (k - 1) + ld + s * math.log2(1 - p)
    s, CP, ld = C, 1.0, 0.0
    cur = score(s, CP, ld); best = (cur, dict(state))
    T0 = 5.0
    for it in range(iters):
        T = T0 * (1 - it / iters) + 0.05
        q = rnd.choice(P)
        old = state.get(q)
        # proposal: if fixed -> change residue (70%) or free it; if free -> fix at a residue (biased to popular ones)
        if old is None:
            order, srt = idx[q]
            new = int(srt[rnd.randrange(C)]) if rnd.random() < 0.8 else rnd.randrange(q)
        else:
            new = None if rnd.random() < 0.3 else (int(idx[q][1][rnd.randrange(C)]) if rnd.random() < 0.8 else rnd.randrange(q))
        if new == old: continue
        # apply
        ds = 0
        if old is not None:
            mo = members(q, old); kc[mo] -= 1; ds += int(np.sum(kc[mo] == 0))
        if new is not None:
            mn = members(q, new); ds -= int(np.sum(kc[mn] == 0)); kc[mn] += 1
        s2 = s + ds
        CP2 = CP * ((q - 1) / q if old is not None else 1) * (q / (q - 1) if new is not None else 1)
        ld2 = ld + (math.log2(q) if old is not None else 0) - (math.log2(q) if new is not None else 0)
        sc = score(s2, CP2, ld2)
        if sc >= cur or rnd.random() < math.exp((sc - cur) / T):
            s, CP, ld, cur = s2, CP2, ld2, sc
            if new is None: state.pop(q, None)
            else: state[q] = new
            if cur > best[0]: best = (cur, dict(state))
        else:  # revert
            if new is not None:
                kc[mn] -= 1
            if old is not None:
                kc[mo] += 1
    print(f"J={J} k={k} candidates={C} best log2 count = {best[0]:.1f}; fixed primes: {sorted(best[1].items())[:25]}")

if __name__ == "__main__":
    main()
