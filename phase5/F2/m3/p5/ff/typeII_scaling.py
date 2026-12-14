# Type II with arithmetic coefficients (prime x Mobius), integers vs F_2[t]; relative size vs random model and l1 prediction.
import numpy as np, math, sys
def clmul_vec(G, H, dh):
    P = np.zeros((len(G), len(H)), dtype=np.int64)
    for j in range(dh):
        mask = ((H >> j) & 1).astype(bool)
        P[:, mask] ^= (G[:, None] << j)
    return P
def popcount(A, nb):
    pc = np.zeros(A.shape); x = A.copy()
    for _ in range(nb): pc += (x & 1); x >>= 1
    return pc
def int_mu_primes(n):
    mu = np.ones(n + 1, dtype=np.int64); isp = np.ones(n + 1, dtype=bool); isp[:2] = False
    for p in range(2, n + 1):
        if isp[p]:
            isp[2 * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
    mu[0] = 0
    return mu, isp
def ff_mu_irr(D):
    # mobius over F_2[t] for degree < D via factor counting: use the identity sum_{d|f} mu(d) = [f=1] with carry-less multiplication sieve
    n = 1 << D
    mu = np.zeros(n, dtype=np.int64); mu[1] = 1
    # Dirichlet-style: for f increasing, mu(f) = -sum_{d|f, d<f} mu(d). Do via multiples: maintain acc[f] = sum_{d|f,d<f} mu(d)
    acc = np.zeros(n, dtype=np.int64)
    for d in range(1, n):
        if d > 1: mu[d] = -acc[d]
        if mu[d] == 0: continue
        dd = d.bit_length() - 1
        gs = np.arange(2, 1 << (D - dd), dtype=np.int64)
        if len(gs) == 0: continue
        m = clmul_vec(np.array([d], dtype=np.int64), gs, D - dd)[0]
        m = m[m < n]
        np.add.at(acc, m, mu[d])
    irr = np.zeros(n, dtype=bool)
    # irreducible iff mu=-1 and no proper divisor: count divisors via acc of 1's is heavy; use: f irreducible iff number of divisors == 2
    cnt = np.zeros(n, dtype=np.int64)
    for d in range(1, n):
        dd = d.bit_length() - 1
        gs = np.arange(1, 1 << (D - dd), dtype=np.int64)
        m = clmul_vec(np.array([d], dtype=np.int64), gs, D - dd)[0]
        m = m[m < n]
        np.add.at(cnt, m, 1)
    irr = cnt == 2
    return mu, irr
if __name__ == "__main__":
    d = int(sys.argv[1])
    qs = (0.4, 0.3, 0.2368)
    # F_2[t]
    mu, irr = ff_mu_irr(d + 1)
    G = np.arange(1 << (d - 1), 1 << d, dtype=np.int64)
    P = clmul_vec(G, G, d); nb = 2 * d - 2
    pc = popcount(P & ((1 << nb) - 1), nb)
    a = irr[G].astype(float); b = mu[G].astype(float)
    for q in qs:
        W = (2 * q) ** pc * (2 * (1 - q)) ** (nb - pc)
        s = math.log2(2 * (q * q + (1 - q) ** 2)); eps = abs(1 - 2 * q)
        base = a.sum() * np.abs(b).sum(); main = W.mean()
        rel = abs(a @ (W - main) @ b) / base / main
        print(f"FF d={d} q={q}: |irr x mu| rel = {rel:.3e}  random {2**(nb*s/2)/math.sqrt(base):.3e}  l1 {2**(nb*math.log2(1+eps))/math.sqrt(base):.3e}", flush=True)
    # integers: p prime in [2^(d-1),2^d), n in [2^(d-1),2^d) with mu(n); tilt on all 2d bits of p*n (lowest bit always 1 for odd: exclude bit0 and the top 2 bits)
    imu, isp = int_mu_primes(1 << d)
    Ns = np.arange(1 << (d - 1), 1 << d, dtype=np.int64)
    a = isp[Ns].astype(float); b = imu[Ns].astype(float)
    PN = np.outer(Ns, Ns); nb = 2 * d - 3
    pc = popcount((PN >> 1) & ((1 << nb) - 1), nb)
    from rho_p import rate
    for q in qs:
        W = (2 * q) ** pc * (2 * (1 - q)) ** (nb - pc)
        s = math.log2(2 * (q * q + (1 - q) ** 2))
        base = a.sum() * np.abs(b).sum(); main = W.mean()
        rel = abs(a @ (W - main) @ b) / base / main
        print(f"INT d={d} q={q}: |prime x mu| rel = {rel:.3e}  random {2**(nb*s/2)/math.sqrt(base):.3e}  l1 {2**(nb*rate(q,1,m=10,iters=150))/math.sqrt(base):.3e}", flush=True)
