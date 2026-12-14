# F_2[t] Hankel-rank (l1) bound for the tilted Type II matrix vs the actual operator norm.
# M[g,h] = w(gh) on all g in F_2^{dg}, h in F_2^{dh} (full spaces). Walsh: w = sum_S eps^{|S|} chi_S (eps = 1-2q) on L' = dg+dh-1 coefficient positions.
# chi_S(gh) = (-1)^{g^T H_S h}, H_S Hankel (H_S)_{j,l} = 1_S(j+l);  ||(-1)^{g^T H h}||_op = 2^{(dg+dh-rank H)/2}.
# l1 bound: ||M - mean|| <= sum_{S != 0} eps^{|S|} 2^{(dg+dh-rank H_S)/2}.  Normalize by sqrt(2^{dg+dh}).
import numpy as np, math, random, sys
def rank_f2(rows, ncols):
    rows = rows[:]; r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if (rows[i] >> c) & 1: piv = i; break
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and (rows[i] >> c) & 1: rows[i] ^= rows[r]
        r += 1
    return r
def hankel_rank(S, dg, dh):
    rows = []
    for j in range(dg):
        v = 0
        for l in range(dh):
            if (j + l) in S: v |= 1 << l
        rows.append(v)
    return rank_f2(rows, dh)
def l1_bound_exp(dg, dh, q, samples=300, seed=1):
    eps = abs(1 - 2 * q); Lp = dg + dh - 1
    rnd = random.Random(seed); tot = 0.0
    for w in range(1, Lp + 1):
        acc = 0.0
        for _ in range(samples):
            S = set(rnd.sample(range(Lp), w))
            acc += 2.0 ** (-hankel_rank(S, dg, dh) / 2)
        tot += math.comb(Lp, w) * eps ** w * acc / samples
    # ||M - mean|| / sqrt(2^{dg+dh}) <= tot  (since 2^{(dg+dh-r)/2}/2^{(dg+dh)/2} = 2^{-r/2})
    return math.log2(tot) / Lp
if __name__ == "__main__":
    dg, dh = int(sys.argv[1]), int(sys.argv[2])
    from spectral import clmul
    gs = range(1 << dg); hs = range(1 << dh); Lp = dg + dh - 1
    P = np.array([[clmul(g, h) for h in hs] for g in gs], dtype=np.int64)
    pc = np.zeros(P.shape); x = P.copy()
    for _ in range(Lp): pc += (x & 1); x >>= 1
    for q in (0.4, 0.35, 0.3, 0.2368):
        W = (2 * q) ** pc * (2 * (1 - q)) ** (Lp - pc); M = W - W.mean()
        opn = np.linalg.norm(M, 2); size = math.sqrt(M.shape[0] * M.shape[1])
        fro = np.linalg.norm(M); rm = fro * (1 / math.sqrt(M.shape[0]) + 1 / math.sqrt(M.shape[1]))
        print(f"ff full spaces dg={dg} dh={dh} q={q}: actual {math.log2(opn/size)/Lp:+.4f}  random-matrix {math.log2(rm/size)/Lp:+.4f}  l1-Hankel bound {l1_bound_exp(dg, dh, q):+.4f}   (Walsh l1 rate log2(1+eps) = {math.log2(1+abs(1-2*q)):.4f})", flush=True)
