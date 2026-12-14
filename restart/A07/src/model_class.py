# Model predictions for E_2 inside Fermat classes: per block [2^k, 2^(k+1)),
#   C4(k) = expected #{n in E_2 : 65535 | n}       (strata 3·5·17·257 with and without 65537)
#   C5(k) = expected #{n in E_2 : 2^32 - 1 | n}    (stratum 3·5·17·257·65537)
# Usage: python3 model_class.py Q samples k1 k2
import sys, math, numpy as np, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import odd_primes, cands, evaluate, sample_stratum

def main():
    Q, samples, k1, k2 = map(int, sys.argv[1:5])
    S = [3, 5, 17, 257, 65537]
    qs = np.array(sorted(set(odd_primes(Q)) | set(S)), dtype=np.int64)
    CQ = float(np.prod([q / (q - 1) for q in qs]))
    smallprime = np.zeros(Q * Q + 1, dtype=np.uint8)
    for p in odd_primes(Q * Q): smallprime[p] = 1
    rng = np.random.default_rng(99)
    print(f"# Bernoulli model, Q={Q}, samples={samples}: k  C4(65535|n)  C5(2^32-1|n)  rel_se4 rel_se5")
    for k in range(k1, k2 + 1):
        ms = cands(k + 1, 2)
        mmod = np.empty((ms.shape[0], qs.shape[0]), dtype=np.int64)
        for j, q in enumerate(qs): mmod[:, j] = ms % q
        nodd = (1 << k) // 2
        out = []
        for T in ((3, 5, 17, 257), (3, 5, 17, 257, 65537)):
            dens = 1.0
            for q in S: dens *= (1.0 / q) if q in T else (1 - 1.0 / q)
            ns = sample_stratum(k, S, T, samples, rng)
            if ns is None: out.append((0.0, 0.0)); continue
            pois, bern, surv = evaluate(ns, ms, qs, mmod, CQ, smallprime)
            out.append((nodd * dens * bern.mean(), bern.std() / math.sqrt(len(ns)) / max(bern.mean(), 1e-300)))
        c4 = out[0][0] + out[1][0]; c5 = out[1][0]
        print(f"{k} {c4:.4g} {c5:.4g} {out[0][1]:.3f} {out[1][1]:.3f}", flush=True)

if __name__ == "__main__":
    main()
