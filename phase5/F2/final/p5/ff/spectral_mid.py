# Same as spectral.py but the tilt acts only on "middle" bits [k1, L-k2) of the product (removes 2-adic low-bit and archimedean top-bit structure).
import numpy as np, math, sys
from spectral import clmul
def run(dm, dn, q, kind, k1, k2, nsv=8):
    L = dm + dn - (1 if kind == "ff" else 0)
    ms = np.arange(1 << (dm - 1), 1 << dm); ns = np.arange(1 << (dn - 1), 1 << dn)
    ms = ms[ms % 2 == 1]; ns = ns[ns % 2 == 1]
    if kind == "int":
        prod = np.outer(ms, ns)
    else:
        prod = np.array([[clmul(int(g), int(h)) for h in ns] for g in ms], dtype=np.int64)
    mid = (prod >> k1) & ((1 << (L - k1 - k2)) - 1)
    pc = np.zeros(mid.shape); x = mid.copy()
    for _ in range(L - k1 - k2):
        pc += (x & 1); x >>= 1
    nb = L - k1 - k2
    W = (2 * q) ** pc * (2 * (1 - q)) ** (nb - pc)
    W = W / W.mean(); M = W - 1
    sv = np.linalg.svd(M, compute_uv=False)
    r, c = M.shape; size = math.sqrt(r * c)
    fro = np.linalg.norm(M); rm = fro * (1 / math.sqrt(r) + 1 / math.sqrt(c))
    return [math.log2(v / size) / nb for v in sv[:nsv]], math.log2(rm / size) / nb, nb
if __name__ == "__main__":
    dm, dn, k1, k2 = map(int, sys.argv[1:5])
    for kind in ("int", "ff"):
        for q in (0.4, 0.3, 0.2368, 0.2):
            sv, rmp, nb = run(dm, dn, q, kind, k1, k2)
            print(f"{kind} dm={dm} dn={dn} mid bits={nb} q={q}: top singular exps/nb = {' '.join('%+.3f'%v for v in sv[:5])}  random-matrix {rmp:+.3f}", flush=True)
