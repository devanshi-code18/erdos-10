#!/usr/bin/env python3
"""Untrusted reference for the head of Delta_10 (E6/Delta10): odd squarefree 1 < e <= E0.

deltaTerm(e) = phi(e)^-2 * P(e), with the Moebius form (independent of the Lean recursion)
  P(e) * T_e^(2K) = sum_{d | e} mu(e/d) * d * E_K(d) * (T_e / T_d)^(2K),
E_K(d) = #{(a, a') in [0, T_d)^(2K) : sum 2^{a_i} = sum 2^{a'_i} (mod d)}, T_d = ord_d(2),
computed by one big-integer power (Kronecker substitution modulo B^d - 1).
Prints, per shard of E6/Delta10/Cap.lean, the sum of ceil(10^22 * deltaTerm(e)).

usage: python3 delta10_head_reference.py [K] [E0] [processes]
"""
import sys
from ctypes import CDLL, POINTER, Structure, byref, c_int, c_size_t, c_ulong, c_void_p, create_string_buffer
from ctypes.util import find_library
from math import prod
from multiprocessing import Pool

K = int(sys.argv[1]) if len(sys.argv) > 1 else 10
E0 = int(sys.argv[2]) if len(sys.argv) > 2 else 65536
PROCS = int(sys.argv[3]) if len(sys.argv) > 3 else 8
SCALE = 10 ** 22
BOUNDS = [0, 23170, 32768, 40132, 46341, 51811, 56756, 61303, 65536]


class Mpz(Structure):
    _fields_ = [("alloc", c_int), ("size", c_int), ("d", c_void_p)]


def make_power():
    """x -> x^k on little-endian byte strings, with GMP if available."""
    name = find_library("gmp")
    if not name:
        return lambda blob, k: pow(int.from_bytes(blob, "little"), k)
    lib = CDLL(name)
    init, clear = lib.__gmpz_init, lib.__gmpz_clear
    imp, exp, pw = lib.__gmpz_import, lib.__gmpz_export, lib.__gmpz_pow_ui
    init.argtypes = clear.argtypes = [POINTER(Mpz)]
    imp.argtypes = [POINTER(Mpz), c_size_t, c_int, c_size_t, c_int, c_size_t, c_void_p]
    exp.argtypes = [c_void_p, POINTER(c_size_t), c_int, c_size_t, c_int, c_size_t, POINTER(Mpz)]
    exp.restype = c_void_p
    pw.argtypes = [POINTER(Mpz), POINTER(Mpz), c_ulong]

    def power(blob, k):
        a, r = Mpz(), Mpz()
        init(byref(a)); init(byref(r))
        try:
            imp(byref(a), len(blob), -1, 1, 0, 0, create_string_buffer(bytes(blob)))
            pw(byref(r), byref(a), k)
            out = create_string_buffer(len(blob) * k + 1)
            n = c_size_t()
            exp(out, byref(n), -1, 1, 0, 0, byref(r))
            return int.from_bytes(out.raw[:n.value], "little")
        finally:
            clear(byref(r)); clear(byref(a))
    return power


POWER = make_power()


def sqf_factors(n):
    fs, m, p = [], n, 3
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return None
            fs.append(p)
        p += 2
    if m > 1:
        fs.append(m)
    return fs


def orbit(d):
    res, x = [], 1
    while True:
        res.append(x)
        x = 2 * x % d
        if x == 1:
            return res


def energy(d):
    res = orbit(d)
    t = len(res)
    stride = (pow(t, K).bit_length() + 7) // 8
    packed = bytearray(stride * d)
    for a in res:
        packed[stride * a] = 1
    raw = POWER(packed, K)
    bits = 8 * stride * d
    mask = (1 << bits) - 1
    while raw >> bits:
        raw = (raw & mask) + (raw >> bits)
    blob = raw.to_bytes(stride * d, "little")
    counts = [int.from_bytes(blob[i:i + stride], "little") for i in range(0, len(blob), stride)]
    assert sum(counts) == t ** K
    return d, t, sum(c * c for c in counts)


def main():
    ds = [d for d in range(3, E0 + 1, 2) if sqf_factors(d) is not None]
    with Pool(PROCS) as pool:
        out = pool.map(energy, sorted(ds, reverse=True), chunksize=8)
    E = {1: (1, 1)}
    for d, t, en in out:
        E[d] = (t, en)
    shard = [0] * (len(BOUNDS) - 1)
    total = 0
    for e in ds:
        fs = sqf_factors(e)
        t = E[e][0]
        divs = [(e, 1)]
        for p in fs:
            divs += [(d // p, -s) for d, s in divs]
        top = sum(s * d * E[d][1] * (t // E[d][0]) ** (2 * K) for d, s in divs)
        bot = t ** (2 * K) * prod(p - 1 for p in fs) ** 2
        up = -((-SCALE * top) // bot)
        total += up
        for i in range(len(BOUNDS) - 1):
            if BOUNDS[i] < e <= BOUNDS[i + 1]:
                shard[i] += up
    print("moduli", len(ds))
    for i, v in enumerate(shard):
        print(f"shard {i} ({BOUNDS[i] + 1}..{BOUNDS[i + 1]}): {v}")
    print("head total (x 10^-22):", total)


if __name__ == "__main__":
    main()
