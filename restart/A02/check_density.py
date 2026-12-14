#!/usr/bin/env python3
"""Exact bounds for the averaged two-prime singular series.

Usage: python3 check_density.py [--qmax 16384] [--tail-bins 100] [--pure]
The optional system GMP path uses only integer arithmetic and agrees with
--pure. No floating-point values enter the certificate.
"""
import argparse
from collections import defaultdict
from ctypes import CDLL, POINTER, Structure, byref, c_int, c_size_t, c_ulong, c_void_p, create_string_buffer
from ctypes.util import find_library
from fractions import Fraction
from itertools import product
from math import comb, isqrt, prod


class Mpz(Structure):
    _fields_ = [("allocation", c_int), ("size", c_int), ("digits", POINTER(c_ulong))]


def make_gmp_power():
    library = find_library("gmp")
    if not library:
        return None
    lib = CDLL(library)
    init = getattr(lib, "__gmpz_init")
    clear = getattr(lib, "__gmpz_clear")
    import_ = getattr(lib, "__gmpz_import")
    export = getattr(lib, "__gmpz_export")
    pow_ = getattr(lib, "__gmpz_pow_ui")
    init.argtypes = clear.argtypes = [POINTER(Mpz)]
    import_.argtypes = [POINTER(Mpz), c_size_t, c_int, c_size_t, c_int, c_size_t, c_void_p]
    export.argtypes = [c_void_p, POINTER(c_size_t), c_int, c_size_t, c_int, c_size_t, POINTER(Mpz)]
    export.restype = c_void_p
    pow_.argtypes = [POINTER(Mpz), POINTER(Mpz), c_ulong]
    init.restype = clear.restype = import_.restype = pow_.restype = None

    def power(blob, exponent):
        a, result = Mpz(), Mpz()
        init(byref(a))
        init(byref(result))
        try:
            raw = create_string_buffer(bytes(blob))
            import_(byref(a), len(blob), -1, 1, 0, 0, raw)
            pow_(byref(result), byref(a), exponent)
            out = create_string_buffer(len(blob) * exponent + 1)
            count = c_size_t()
            export(out, byref(count), -1, 1, 0, 0, byref(result))
            return int.from_bytes(out.raw[:count.value], "little")
        finally:
            clear(byref(result))
            clear(byref(a))

    return power


def cyclic_energy(q, residues, h, power):
    """Number of ordered 2h tuples with equal sums modulo q."""
    t = len(residues)
    # The maximum total coefficient after folding is at most t**h.
    stride = (pow(t, h).bit_length() + 7) // 8
    packed = bytearray(stride * q)
    for a in residues:
        packed[stride * a] = 1
    raw = power(packed, h)
    blockbits = 8 * stride * q
    mask = (1 << blockbits) - 1
    while raw >> blockbits:
        raw = (raw & mask) + (raw >> blockbits)
    blob = raw.to_bytes(stride * q, "little")
    counts = [int.from_bytes(blob[i:i + stride], "little") for i in range(0, len(blob), stride)]
    assert sum(counts) == t**h
    return sum(c*c for c in counts)


def integer_energies(h, max_digits):
    """Exact energy of {2^0,...,2^(b-1)} for b=1,...,max_digits."""
    ways = {(0, 0, 0): 1}
    out = [0]
    choose = [[comb(n, k) for k in range(n + 1)] for n in range(h + 1)]
    for _ in range(max_digits):
        new = defaultdict(int)
        for (a, b, carry), amount in ways.items():
            for i, wi in enumerate(choose[h-a]):
                for j, wj in enumerate(choose[h-b]):
                    z = carry + i - j
                    if z % 2 == 0:
                        new[(a+i, b+j, z//2)] += amount * wi * wj
        ways = new
        out.append(ways.get((h, h, 0), 0))
    return out


def squarefree_factors(n):
    factors = []
    p = 3
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return None
            factors.append(p)
        p += 2
    if n > 1:
        factors.append(n)
    return factors


def orbit(q):
    out = [1]
    x = 2 % q
    while x != 1:
        out.append(x)
        x = 2*x % q
    return out


def refined_tail_weights(qmax):
    """Rational upper bounds A*log(2)/2 + B*sqrt(2/u) for dyadic bins."""
    if qmax < 8192:
        return lambda j: Fraction(13, 5)
    primes = [p for p in range(3, 98, 2) if all(p % d for d in range(2, isqrt(p)+1))]
    a = lambda p: Fraction(2*p-1, (p-1)**2)
    A = prod(1+a(p)/p for p in primes)/(1-Fraction(5,194))
    B = prod(1+a(p)/isqrt(p) for p in primes)/(1-Fraction(490,873))
    root = isqrt(qmax//2)
    assert A*Fraction(7,20)+B/root < Fraction(4,5)
    return lambda j: A*Fraction(7,20)+B/(root*(1 << (j//2)))


def run(qmax, tail_bins, pure):
    hs = (3, 4, 5, 9, 10)
    builtin = lambda packed, h: int.from_bytes(packed, "little")**h
    power = builtin if pure else (make_gmp_power() or builtin)
    # Spatially independent checks of the exact-integer subroutines.
    for h in (2, 3, 4):
        ee = integer_energies(h, 6)
        for B in range(1, 7):
            counts = defaultdict(int)
            for digs in product(range(B), repeat=h):
                counts[sum(1 << j for j in digs)] += 1
            assert ee[B] == sum(c*c for c in counts.values())
        for q in (3, 5, 7, 9, 15, 17, 25, 31):
            res = orbit(q)
            counts = defaultdict(int)
            for digs in product(res, repeat=h):
                counts[sum(digs) % q] += 1
            assert cyclic_energy(q, res, h, power) == sum(c*c for c in counts.values())
    orders = {1: 1}
    energies = {1: [1]*len(hs)}
    scale = 10**14
    small_lo = [scale]*len(hs)
    small_hi = [scale]*len(hs)
    for q in range(3, qmax + 1, 2):
        fs = squarefree_factors(q)
        if fs is None:
            continue
        res = orbit(q)
        t = len(res)
        orders[q] = t
        energies[q] = [cyclic_energy(q, res, h, power) for h in hs]
        phi = prod(p-1 for p in fs)
        divs = [(q, 1)]
        for p in fs:
            divs += [(d//p, -sign) for d, sign in divs]
        for i, h in enumerate(hs):
            top = sum(sign*d*energies[d][i]*(t//orders[d])**(2*h) for d, sign in divs)
            assert top >= 0
            bot = t**(2*h)*phi*phi
            small_lo[i] += scale*top//bot
            small_hi[i] += (scale*top + bot - 1)//bot
    print(f"odd squarefree moduli: {len(orders)}, limit: {qmax}")
    far_B = (qmax//3).bit_length() - 1 + tail_bins
    denom_weight = refined_tail_weights(qmax)
    certificate = {}
    for i, h in enumerate(hs):
        base = (qmax//h).bit_length() - 1
        assert base > 0
        ee = integer_energies(h, base+tail_bins)
        tail = sum(denom_weight(j)*Fraction(ee[base+j], (base+j)**(2*h)) for j in range(tail_bins))
        tail += denom_weight(tail_bins)*6*(Fraction(1,far_B**3)+Fraction(1,2*far_B**2))
        total_upper = Fraction(small_hi[i], scale) + tail
        up = (10**7*total_upper.numerator + total_upper.denominator - 1)//total_upper.denominator
        certificate[h] = Fraction(up, 10**7)
        print(f"h={h}: part <= Q in [{small_lo[i]}/{scale}, {small_hi[i]}/{scale}]; "
              f"full C_h <= {up}/10^7; tail <= {float(tail):.9f} (display only)")
    for k, expected in ((4, 754271), (5, 751278), (10, 750288)):
        bound = 1 - (1/certificate[k]+1/certificate[k-1])/8
        if qmax == 16384 and tail_bins == 100:
            assert bound < Fraction(expected, 10**6)
        print(f"k={k}: density upper bound {bound} ({float(bound):.12f}, display only)")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qmax", type=int, default=16384)
    parser.add_argument("--tail-bins", type=int, default=100)
    parser.add_argument("--pure", action="store_true")
    args = parser.parse_args()
    run(args.qmax, args.tail_bins, args.pure)
