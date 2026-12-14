#!/usr/bin/env python3
"""H_UHL numerics. For N = 2^L and moduli q near N^{1/2}, compute S(a/q) = sum_{n<N} Lambda(n) e(an/q) (primes only, weight log p)
via residue-class sums + FFT, the error Err(a) = S(a/q) - mu(q)/phi(q)*N, and the lacunary sum G1(a/q) = sum_{j<L} e(2^j a/q).
Question: on the structured set A_q = {a : |G1(a/q)| >= lambda L}, is the mean |Err|^2 ~ N (square-root, H_UHL) or ~ qN (GRH pointwise)?
"""
import numpy as np, math, sys, json
L = int(sys.argv[1]); N = 1 << L
qs_n = int(sys.argv[2]) if len(sys.argv) > 2 else 12
# sieve
sieve = np.ones(N // 2, dtype=bool); sieve[0] = False
for i in range(1, (math.isqrt(N) + 1) // 2 + 1):
    if sieve[i]:
        p = 2 * i + 1
        sieve[p * p // 2::p] = False
primes = (2 * np.nonzero(sieve)[0] + 1).astype(np.int64)
primes = np.concatenate([[2], primes])
logs = np.log(primes.astype(np.float64))
def mu_phi(q):
    m, n, ph, mu = q, 2, q, 1
    while n * n <= m:
        if m % n == 0:
            e = 0
            while m % n == 0: m //= n; e += 1
            ph = ph // n * (n - 1); mu = 0 if e > 1 else -mu
        n += 1
    if m > 1: ph = ph // m * (m - 1); mu = -mu
    return mu, ph
rng = np.random.default_rng(1)
base = int(round(N ** 0.5))
out = []
for qq in sorted(set(int(x) for x in rng.integers(base // 2, base * 2, qs_n))) + [(1 << (L // 2)) - 1, (1 << (L // 2 - 1)) + 1]:
    q = qq
    mu, ph = mu_phi(q)
    psi = np.bincount(primes % q, weights=logs, minlength=q)
    S = np.fft.ifft(psi) * q          # S[a] = sum_b psi_b e(ab/q)
    a = np.arange(q)
    red = np.gcd(a, q) == 1
    Err = S - mu / ph * N
    # G1(a/q)
    ang = np.zeros(q, dtype=np.complex128); t = a.copy()
    for j in range(L):
        ang += np.exp(2j * np.pi * t / q); t = (2 * t) % q
    W = np.abs(ang) / L
    E2 = np.abs(Err[red]) ** 2; Wr = W[red]
    rec = {"q": q, "mu": mu, "mean|Err|^2/N": float(E2.mean() / N), "max|Err|^2/N": float(E2.max() / N), "q": q}
    for lam in (0.5, 0.6, 0.7, 0.8):
        sel = Wr >= lam
        rec[f"A(lam={lam})"] = int(sel.sum())
        rec[f"meanErr2/N on A({lam})"] = float(E2[sel].mean() / N) if sel.any() else None
    out.append(rec)
    print(json.dumps(rec), flush=True)
