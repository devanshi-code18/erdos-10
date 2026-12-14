# Greedy search for residue classes of n that make all candidates n - m composite most likely
# (m even, s_2(m) <= J, m <= 1.5*2^k - 3).  Fixing n = r mod q for q in a set P kills the candidates
# with m = r mod q; unfixed primes act randomly.  Model contribution of the class:
#   count(P) = 2^(k-1) * prod_{q in P} 1/q * (1 - 2 C_P / ln x)^{s_P},  C_P = prod_{q in P} q/(q-1),
# s_P = surviving candidates, x = 1.5*2^k (Bernoulli model averaged over the unfixed primes).
# Each step adds the (q, r) giving the largest count(P); prints the trajectory.
# Usage: python3 greedy.py J Q k [steps=30]
import sys, math, numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import odd_primes
from ce import cands

EXTRA = [65537, 6700417, 641, 8191, 131071, 524287, 2147483647, 2731, 8737, 43691, 174763, 2796203,
         1103, 2089, 4513, 3191, 251, 4051, 1801, 683, 331, 337, 5419, 1613, 4643, 7681, 14449, 61681]

def main():
    J, Q, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    import json, os
    so = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'small_order_primes_d90.json')))
    qs = sorted(set(odd_primes(Q)) | set(EXTRA) | {q for q in so if q < 2 ** 40})
    lnx = math.log(1.5 * 2 ** k)
    ms = cands(k, J)
    alive = np.ones(len(ms), dtype=bool)
    mods = {q: ms % q for q in qs}
    used, usedq, logdens, CP = [], set(), 0.0, 1.0
    def lcount(s, C, ld):
        p = 2 * C / lnx
        if p >= 1: return (k - 1) + ld if s == 0 else -1e18
        return (k - 1) + ld + s * math.log2(1 - p)
    s0 = int(alive.sum())
    print(f"# J={J} Q={Q} k={k} candidates={s0}")
    print(f"# step q r survivors log2(density) log2(model count of class)   [start: {lcount(s0, 1.0, 0.0):.1f}]")
    best_overall = (lcount(s0, 1.0, 0.0), [])
    for st in range(steps):
        best = None
        for q in qs:
            if q in usedq: continue
            sub = mods[q][alive]
            if sub.size == 0: continue
            vals, c = np.unique(sub, return_counts=True)
            i = int(np.argmax(c)); r = int(vals[i])
            s = int(alive.sum()) - int(c[i])
            lc = lcount(s, CP * q / (q - 1), logdens - math.log2(q))
            if best is None or lc > best[0]:
                best = (lc, q, r, s)
        if best is None: break
        lc, q, r, s = best
        used.append((q, r)); usedq.add(q); alive &= mods[q] != r
        logdens -= math.log2(q); CP *= q / (q - 1)
        print(f"{st} {q} {r} {s} {logdens:.1f} {lc:.1f}", flush=True)
        if lc > best_overall[0]: best_overall = (lc, list(used))
    print(f"# best class: log2 count = {best_overall[0]:.1f} with residues {best_overall[1]}")

if __name__ == "__main__":
    main()
