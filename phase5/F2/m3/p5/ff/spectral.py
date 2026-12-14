#!/usr/bin/env python3
"""Spectral Type II test for tilted digit weights, integers vs F_2[t].
M_int[m,n] = w(m*n) - 1 for m in [2^(dm-1), 2^dm), n in [2^(dn-1), 2^dn) (odd m,n), w = tilt on the low L-1 bits (top bit fixed),
M_ff[g,h]  = w(g (x) h) - 1 for F_2[t] polys g (deg dm-1), h (deg dn-1), carry-less product.
Type II with |a|,|b|<=1:  |sum a_m b_n M| <= ||M||_op * sqrt(#m #n).  Needed: <= #m #n * X^{-delta}  <=>  ||M||_op <= sqrt(#m #n) X^{-delta}.
Random-matrix prediction: ||M|| ~ ||M||_F (1/sqrt(rows) + 1/sqrt(cols))  ~  sqrt(E[(w-1)^2]) (sqrt(rows)+sqrt(cols)).
Prints log2(||M||/sqrt(#m#n)) per bit of L, and the same for the random-matrix prediction and for the l1 (Walsh/Fourier) bound.
"""
import numpy as np, math, sys
def clmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def tilt_vals(xs, L, q):
    # w over bits 0..L-2 (bit L-1 is the fixed top bit when product has full length); bits above contribute nothing
    pc = np.array([bin(int(x) & ((1 << (L - 1)) - 1)).count("1") for x in xs], dtype=np.float64)
    return (2 * q) ** pc * (2 * (1 - q)) ** (L - 1 - pc)
def run(dm, dn, q, kind):
    L = dm + dn - (1 if kind == "ff" else 0)
    ms = np.arange(1 << (dm - 1), 1 << dm)
    ns = np.arange(1 << (dn - 1), 1 << dn)
    if kind == "int":
        ms = ms[ms % 2 == 1]; ns = ns[ns % 2 == 1]
        prod = np.outer(ms, ns)  # < 2^(dm+dn)
        # use bits 0..L-2 of m*n where L = dm+dn; top bits vary (m*n in [2^(L-2), 2^L)): use full L bits tilt normalized per bit
        flat = prod.ravel()
        pc = np.zeros(flat.shape, dtype=np.float64)
        x = flat.copy()
        for _ in range(L):
            pc += (x & 1); x >>= 1
        W = ((2 * q) ** pc * (2 * (1 - q)) ** (L - pc)).reshape(prod.shape)
    else:
        ms = ms[ms % 2 == 1]; ns = ns[ns % 2 == 1]
        W = np.empty((len(ms), len(ns)))
        for i, g in enumerate(ms):
            prods = [clmul(int(g), int(h)) for h in ns]
            W[i] = tilt_vals(prods, L, q) * 2 * q / (2 * q)  # top bit fixed: excluded from tilt
    W = W / W.mean()
    M = W - 1.0
    opn = np.linalg.norm(M, 2)
    fro = np.linalg.norm(M)
    r, c = M.shape
    rm = fro * (1 / math.sqrt(r) + 1 / math.sqrt(c))
    size = math.sqrt(r * c)
    if opn <= 1e-12: return float("-inf"), float("-inf"), L
    return math.log2(opn / size) / L, math.log2(rm / size) / L, L
if __name__ == "__main__":
    dm, dn = int(sys.argv[1]), int(sys.argv[2])
    for kind in ("ff", "int"):
        for q in (0.5, 0.45, 0.4, 0.35, 0.3, 0.25, 0.2368, 0.2, 0.15):
            a, b, L = run(dm, dn, q, kind)
            s = math.log2(2 * (q * q + (1 - q) ** 2))
            print(f"{kind} dm={dm} dn={dn} L={L} q={q}: log2(||M||/sqrt(mn))/L = {a:+.4f}   random-matrix {b:+.4f}   (s/2 - min(dm,dn)/(2L) = {s/2 - min(dm,dn)/(2*L):+.4f})", flush=True)
