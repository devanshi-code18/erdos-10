# F_2[t] Type II with arithmetic coefficients: sum_{g,h} a_g b_h (w(gh) - E[w])  for a,b = irreducible indicators or Mobius,
# g of exact degree dg-1, h of exact degree dh-1; w = tilt on the dg+dh-2 non-top coefficients of gh (top coefficient is 1).
# Compare the relative error with (i) the l1 prediction 2^{L' log2(1+eps)} / sqrt(#), (ii) the random model 2^{L' s/2}/sqrt(#pairs).
import numpy as np, math, sys
from spectral import clmul
def poly_mobius(D):
    # mu and irreducibility for all polys with degree < D (ints 1..2^D-1), via smallest-factor sieve using carry-less products
    n = 1 << D
    spf = np.zeros(n, dtype=np.int64)  # smallest irreducible factor (as int), 0 = not set
    irr = []
    for f in range(2, n):
        if spf[f] == 0:
            spf[f] = f; irr.append(f)
            # mark multiples f*g for g with deg(f)+deg(g) < D
            df = f.bit_length() - 1
            for g in range(2, 1 << (D - df)):
                m = clmul(f, g)
                if m < n and spf[m] == 0: spf[m] = f
    mu = np.zeros(n, dtype=np.int64); mu[1] = 1
    for f in range(2, n):
        p = int(spf[f])
        # f = p * r : find r by polynomial division
        r = polydiv(f, p)
        mu[f] = 0 if (polydiv_rem(r, p) == 0 and r > 1) else -mu[r]
    return mu, set(irr)
def polydiv(a, b):
    q = 0; db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        s = a.bit_length() - 1 - db; q |= 1 << s; a ^= b << s
    return q
def polydiv_rem(a, b):
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a
if __name__ == "__main__":
    dg, dh = int(sys.argv[1]), int(sys.argv[2])
    D = max(dg, dh) + 1
    mu, irr = poly_mobius(D)
    G = np.arange(1 << (dg - 1), 1 << dg); H = np.arange(1 << (dh - 1), 1 << dh)
    P = np.array([[clmul(int(g), int(h)) for h in H] for g in G], dtype=np.int64)
    nb = dg + dh - 2
    low = P & ((1 << nb) - 1)
    pc = np.zeros(low.shape); x = low.copy()
    for _ in range(nb): pc += (x & 1); x >>= 1
    aI = np.array([1.0 if int(g) in irr else 0.0 for g in G]); bI = np.array([1.0 if int(h) in irr else 0.0 for h in H])
    aM = mu[G].astype(float); bM = mu[H].astype(float)
    for q in (0.4, 0.35, 0.3, 0.25, 0.2368, 0.2):
        W = (2 * q) ** pc * (2 * (1 - q)) ** (nb - pc)   # mean over uniform low bits = 1
        s = math.log2(2 * (q * q + (1 - q) ** 2)); eps = abs(1 - 2 * q)
        for name, a, b in (("irr x irr", aI, bI), ("irr x mu", aI, bM), ("mu x mu", aM, bM)):
            mask = np.outer(G % 2 == 1, H % 2 == 1)   # local model: constant terms 1 (irreducibles != t)
            main = W[mask].mean()
            tot = a @ (W - main) @ b; base = np.abs(a).sum() * np.abs(b).sum()
            if name != "irr x irr": tot = a @ (W - W.mean()) @ b if False else tot
            rel = abs(tot) / base / main
            rnd = 2 ** (nb * s / 2) / math.sqrt(base)
            print(f"dg={dg} dh={dh} q={q} {name}: |sum a b (w-1)| / (sum|a| sum|b|) = {rel:.3e}   random-model {rnd:.3e}   l1 prediction {2**(nb*math.log2(1+eps))/math.sqrt(base):.3e}", flush=True)
