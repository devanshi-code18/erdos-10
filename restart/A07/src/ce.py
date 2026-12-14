# Rare-event estimate of the model probability E_n[f(n)], f(n) = prod_c (1 - p 1[candidate c survives sieving by odd q <= Q]),
# by cross-entropy importance sampling over the residues of n modulo the primes in Sb (others uniform).
# n is represented by its residues (independent, uniform under the model); size enters via p = 2 C_Q / ln(1.5 * 2^k)
# and the candidate set: even m with s_2(m) <= J, m <= 1.5 * 2^k - 3.
# Usage: python3 ce.py J Q k [Sbmax=61] [N=20000] [iters=12]
import sys, math, numpy as np, numba as nb
from numba import prange
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import odd_primes

def cands(k, J):
    from itertools import combinations
    top = int(1.5 * (1 << k)) - 3
    ms = []
    for w in range(J + 1):
        for c in combinations(range(1, k + 1), w):
            m = sum(1 << i for i in c)
            if m <= top: ms.append(m)
    return np.array(sorted(ms), dtype=np.int64)

@nb.njit(parallel=True, cache=True)
def logf_batch(R, mmod, logq):
    # R: (N, NQ) residues; returns log f and survivor counts
    N, NQ = R.shape
    C = mmod.shape[0]
    out = np.empty(N); sv = np.empty(N, dtype=np.int64)
    for i in prange(N):
        s = 0
        for c in range(C):
            alive = True
            for j in range(NQ):
                if mmod[c, j] == R[i, j]:
                    alive = False
                    break
            if alive:
                s += 1
        sv[i] = s
        out[i] = s * logq
    return out, sv

def main():
    J, Q, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    Sbmax = int(sys.argv[4]) if len(sys.argv) > 4 else 61
    N = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    iters = int(sys.argv[6]) if len(sys.argv) > 6 else 12
    qs = np.array(odd_primes(Q), dtype=np.int64)
    CQ = float(np.prod([q / (q - 1) for q in qs]))
    x = 1.5 * 2.0 ** k
    p = 2 * CQ / math.log(x)
    assert p < 1
    logq = math.log1p(-p)
    ms = cands(k, J)
    mmod = np.empty((ms.shape[0], qs.shape[0]), dtype=np.int64)
    for j, q in enumerate(qs): mmod[:, j] = ms % q
    Sb = [j for j, q in enumerate(qs) if q <= Sbmax]
    pis = {j: np.full(qs[j], 1.0 / qs[j]) for j in Sb}
    rng = np.random.default_rng(7 + k + 1000 * J)
    print(f"# J={J} Q={Q} k={k} candidates={len(ms)} p={p:.4f} biased primes<= {Sbmax} N={N}")
    for it in range(iters + 1):
        R = np.empty((N, len(qs)), dtype=np.int64)
        logw = np.zeros(N)
        for j, q in enumerate(qs):
            if j in pis:
                r = rng.choice(q, size=N, p=pis[j])
                R[:, j] = r
                logw += np.log(1.0 / q) - np.log(pis[j][r])
            else:
                R[:, j] = rng.integers(0, q, N)
        lf, sv = logf_batch(R, mmod, logq)
        a = logw + lf
        amax = a.max()
        est = amax + math.log(np.mean(np.exp(a - amax)))  # log E[f]
        wts = np.exp(a - amax); ess = wts.sum() ** 2 / (wts ** 2).sum()
        print(f"iter {it}: log10 E[f] = {est / math.log(10):.3f}  ESS={ess:.0f}  min surv={sv.min()}  "
              f"mean surv (weighted)={np.sum(wts * sv) / wts.sum():.1f}", flush=True)
        if it == iters: break
        # CE update with smoothing; target density proportional to f * uniform
        for j in pis:
            q = qs[j]
            newp = np.bincount(R[:, j], weights=wts, minlength=q) / wts.sum()
            pis[j] = 0.7 * newp + 0.3 * pis[j]
            pis[j] = np.maximum(pis[j], 1e-6); pis[j] /= pis[j].sum()
    # report the dominant residues
    dom = []
    for j in pis:
        r = int(np.argmax(pis[j])); dom.append(f"{qs[j]}:{r}({pis[j][r]:.2f})")
    print("# dominant residues of n: " + " ".join(dom))
    nodd = 2 ** (k - 1)
    print(f"# predicted count in [2^{k},2^{k+1}) = 10^{(est / math.log(10)) + math.log10(nodd):.3f}")

if __name__ == "__main__":
    main()
