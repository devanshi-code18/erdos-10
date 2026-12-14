# Probabilistic model for E_J = {odd n : no odd prime n - m, m even, s_2(m) <= J}.
# For odd n, candidate m (even, s_2(m) <= J, m <= n-3) is "killed" if q | n - m for some odd prime q <= Q.
# A surviving candidate is prime with probability p = 2 C_Q / ln(n - m), C_Q = prod_{3<=q<=Q} q/(q-1).
#   Poisson form:   P(n in E_J) = exp(-sum p)
#   Bernoulli form: P(n in E_J) = prod (1 - p)
# Expected count in [2^k, 2^(k+1)) = (#odd n) * E_n[P], estimated by importance sampling: residues of n
# modulo the primes in S (default 3,5,17,257,65537) are drawn from a biased law and reweighted.
# Usage: python3 model.py J Q samples k1 k2 [bias...]
import sys, math, numpy as np, numba as nb
from numba import prange

def odd_primes(Q):
    s = bytearray([1]) * (Q + 1); s[0] = s[1] = 0
    for i in range(2, int(Q ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(3, Q + 1) if s[i]]

def cands(L, J):
    from itertools import combinations
    ms = []
    for w in range(0, J + 1):
        for c in combinations(range(1, L), w):
            ms.append(sum(1 << i for i in c))
    return np.array(sorted(ms), dtype=np.int64)

@nb.njit(parallel=True, cache=True)
def evaluate(ns, ms, qs, mmod, CQ, smallprime):
    N = ns.shape[0]; C = ms.shape[0]; NQ = qs.shape[0]
    pois = np.zeros(N); bern = np.zeros(N); surv = np.zeros(N, dtype=np.int64)
    for i in prange(N):
        n = ns[i]
        rr = np.empty(NQ, dtype=np.int64)
        for j in range(NQ):
            rr[j] = n % qs[j]
        lam = 0.0; lb = 0.0; sv = 0
        for c in range(C):
            m = ms[c]
            if m + 3 > n:
                continue
            x = n - m
            if x < smallprime.shape[0]:
                if smallprime[x]:
                    lam += 1e9; lb += -1e9
                continue
            killed = False
            for j in range(NQ):
                if mmod[c, j] == rr[j]:
                    killed = True
                    break
            if killed:
                continue
            sv += 1
            p = 2.0 * CQ / math.log(x)
            lam += p
            if p >= 1.0:
                lb += -1e9
            else:
                lb += math.log1p(-p)
        pois[i] = math.exp(-lam); bern[i] = math.exp(lb); surv[i] = sv
    return pois, bern, surv

def sample_stratum(k, S, T, size, rng):
    """odd n in [2^k, 2^(k+1)) with q | n for q in T and q does not divide n for q in S \\ T (rejection)."""
    lo, hi = 1 << k, 1 << (k + 1)
    D = 1
    for q in T: D *= q
    # n = D*u, u odd (D odd), u in [ceil(lo/D), floor((hi-1)/D)]
    u0 = (lo + D - 1) // D; u1 = (hi - 1) // D
    if u1 < u0: return None
    out = []
    rest = [q for q in S if q not in T]
    tries = 0
    while len(out) < size and tries < 50 * size:
        u = rng.integers(u0, u1 + 1, size)
        u = u[(u % 2) == 1]
        n = D * u
        ok = np.ones(n.shape[0], dtype=bool)
        for q in rest: ok &= (n % q) != 0
        out.extend(n[ok].tolist()); tries += size
    if not out: return None
    return np.array(out[:size], dtype=np.int64)

def main():
    J, Q, samples, k1, k2 = map(int, sys.argv[1:6])
    S = [int(x) for x in sys.argv[6].split(',')] if len(sys.argv) > 6 else [3, 5, 17, 257, 65537]
    qs = np.array(sorted(set(odd_primes(Q)) | set(S)), dtype=np.int64)
    CQ = float(np.prod([q / (q - 1) for q in qs]))
    smallprime = np.zeros(Q * Q + 1, dtype=np.uint8)
    for p in odd_primes(Q * Q): smallprime[p] = 1
    rng = np.random.default_rng(12345 + k1)
    from itertools import combinations
    strata = [T for r in range(len(S) + 1) for T in combinations(S, r)]
    print(f"# J={J} Q={Q} samples/stratum={samples} CQ={CQ:.4f} S={S} (stratified over divisibility pattern by S)")
    print("# k  pred_bernoulli  rel_se  pred_poisson  top strata (T: share)")
    for k in range(k1, k2):
        L = k + 1
        ms = cands(L, J)
        mmod = np.empty((ms.shape[0], qs.shape[0]), dtype=np.int64)
        for j, q in enumerate(qs): mmod[:, j] = ms % q
        nodd = (1 << k) // 2
        totb = totp = var = 0.0; contrib = []
        for T in strata:
            dens = 1.0
            for q in S: dens *= (1.0 / q) if q in T else (1 - 1.0 / q)
            ns = sample_stratum(k, S, T, samples, rng)
            if ns is None: continue
            pois, bern, surv = evaluate(ns, ms, qs, mmod, CQ, smallprime)
            cb = nodd * dens * bern.mean(); cp = nodd * dens * pois.mean()
            totb += cb; totp += cp; var += (nodd * dens) ** 2 * bern.var() / ns.shape[0]
            contrib.append((cb, T))
        contrib.sort(reverse=True)
        top = " ".join(f"{'x'.join(map(str,T)) or '1'}:{c/totb:.2f}" for c, T in contrib[:3])
        print(f"{k} {totb:.4g} {math.sqrt(var)/totb:.3f} {totp:.4g} {top}", flush=True)

if __name__ == "__main__":
    main()
