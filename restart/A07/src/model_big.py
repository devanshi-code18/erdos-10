# Large-k extrapolation of the Bernoulli sieve model for E_2 (residue-only: n is represented by its residues).
# Strata: n divisible by the first j members of FERMAT (nested), coprime to the rest of FERMAT.
# Candidate residues mod q are computed from tables of 2^a mod q (no big integers), so k can be large.
# Usage: python3 model_big.py Q samples k1 k2 step
import sys, math, numpy as np, numba as nb
from numba import prange
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import odd_primes

FERMAT = [3, 5, 17, 257, 65537, 641, 6700417, 274177, 67280421310721]

@nb.njit(parallel=True, cache=True)
def run(R, A, Bb, pw, logq1, kk, bmax):
    # R: (N, NQ) residues of n; candidates: m = 0 (A=B=-1), singles (A>=1, B=-1), pairs (A>B>=1)
    # pw[j, a] = 2^a mod q_j
    N, NQ = R.shape
    C = A.shape[0]
    out = np.empty(N)
    for i in prange(N):
        s = 0
        for c in range(C):
            if A[c] == kk and Bb[c] > bmax[i]:
                continue
            alive = True
            for j in range(NQ):
                if A[c] < 0:
                    mr = 0
                elif Bb[c] < 0:
                    mr = pw[j, A[c]]
                else:
                    mr = (pw[j, A[c]] + pw[j, Bb[c]]) % pw[j, 0 + pw.shape[1] - 1]
                if mr == R[i, j]:
                    alive = False
                    break
            if alive:
                s += 1
        out[i] = s * logq1
    return out

def main():
    Q, samples, k1, k2, step = map(int, sys.argv[1:6])
    rng = np.random.default_rng(5)
    base = odd_primes(Q)
    print(f"# residue-only Bernoulli model, Q={Q}, nested Fermat strata, samples/stratum={samples}")
    print("# k  log10(pred count in [2^k,2^(k+1)))  log10(density)  best_j  shares(j: mass)")
    for k in range(k1, k2 + 1, step):
        qs = sorted(set(base) | set(FERMAT))
        NQ = len(qs)
        CQ = float(np.prod([q / (q - 1) for q in qs]))
        lnx = k * math.log(2) + math.log(1.5)
        p = 2 * CQ / lnx
        logq1 = math.log(1 - p)
        # candidate list (exponents < k)
        # exponents up to k (n in [2^k, 2^(k+1)); candidates with top bit k are kept only if m <= n - 3)
        A = [-1] + list(range(1, k + 1)) + [a for a in range(2, k + 1) for b in range(1, a)]
        Bb = [-1] + [-1] * k + [b for a in range(2, k + 1) for b in range(1, a)]
        A = np.array(A, dtype=np.int64); Bb = np.array(Bb, dtype=np.int64)
        # pw table, last column stores q
        pw = np.zeros((NQ, k + 2), dtype=np.int64)
        for j, q in enumerate(qs):
            x = 1
            for a in range(k + 1):
                pw[j, a] = x; x = x * 2 % q
            pw[j, k + 1] = q
        nodd = 2.0 ** (k - 1)
        tot = 0.0; shares = []
        for jF in range(0, len(FERMAT) + 1):
            T = FERMAT[:jF]; rest = FERMAT[jF:]
            dens = 1.0
            for q in T: dens /= q
            for q in rest: dens *= (1 - 1 / q)
            R = np.empty((samples, NQ), dtype=np.int64)
            for j, q in enumerate(qs):
                if q in T:
                    R[:, j] = 0
                elif q in rest:
                    R[:, j] = rng.integers(1, q, samples)
                else:
                    R[:, j] = rng.integers(0, q, samples)
            u = rng.random(samples) + 1.0   # n = u * 2^k
            bmax = np.floor(np.log2(np.maximum(u - 1.0, 1e-300)) + k - 1e-12).astype(np.int64)
            lf = run(R, A, Bb, pw, logq1, k, bmax)
            mx = lf.max()
            mean = math.exp(mx) * np.mean(np.exp(lf - mx))
            c = dens * mean
            tot += c; shares.append(c)
        best = int(np.argmax(shares))
        sh = " ".join(f"{j}:{s / tot:.2f}" for j, s in enumerate(shares) if s / tot > 0.01)
        print(f"{k} {math.log10(nodd * tot):.3f} {math.log10(tot):.3f} {best} {sh}", flush=True)

if __name__ == "__main__":
    main()
