# z(L) = minimum number of zero bits of an L-bit prime (2^(L-1) <= p < 2^L), and
# f(2^L - 1) = min over primes p < 2^L of s_2(2^L - 1 - p) = min_{L'<=L} (L - L') + z(L').
# Compositeness of every candidate with fewer zeros is proved (GMP returns 0 only for composites).
# The witness prime: deterministic for p < 2^64 (BPSW, no counterexample below 2^64); for z = 1 and
# zero position a > L/2 a Lucas N+1 proof is attempted (p + 1 = 2^a (2^(L-a) - 1)); else BPSW PRP.
# Usage: python3 mersenne.py Lmax procs > mersenne_zeros.txt
import sys, gmpy2
from gmpy2 import mpz
from itertools import combinations
from multiprocessing import Pool

def lucas_np1_proof(p, a):
    """Prove p prime given 2^a | p+1 with 2^a - 1 > sqrt(p): find D with (D/p) = -1, P = 1, Q = (1-D)/4,
    gcd(p, 2QD) = 1, such that U_{p+1} = 0 mod p and gcd(U_{(p+1)/2}, p) = 1 (Lucas N+1 test, F = 2^a:
    every prime r | p has r = +-1 mod 2^a, so r > sqrt(p)).  Tries several D."""
    F = mpz(2) ** a
    if not (F - 1) ** 2 > p:
        return False
    def U(k, D, P, Q):
        u, v, qk = mpz(0), mpz(2), mpz(1)
        for bit in bin(k)[2:]:
            u, v = (u * v) % p, (v * v - 2 * qk) % p
            qk = (qk * qk) % p
            if bit == '1':
                u, v = (P * u + v) % p, (D * u + P * v) % p
                u = (u if u % 2 == 0 else u + p) // 2
                v = (v if v % 2 == 0 else v + p) // 2
                qk = (qk * Q) % p
        return u
    D, tried = 5, 0
    while tried < 30 and abs(D) < 10 ** 6:
        if gmpy2.jacobi(D, p) == -1:
            P, Q = 1, (1 - D) // 4
            if Q != 0 and gmpy2.gcd(p, 2 * Q * D) == 1:
                tried += 1
                if U(p + 1, D, P, Q) != 0:
                    return False   # p is composite
                if gmpy2.gcd(U((p + 1) // 2, D, P, Q), p) == 1:
                    return True
        D = -D - 2 if D > 0 else -D + 2
    return False

def proved_bound(L, z0):
    top = (mpz(1) << L) - 1
    for z in range(max(z0, 1), 5):
        for pos in combinations(range(L - 2, L // 2, -1), z):
            p = top
            for a in pos:
                p -= mpz(1) << a
            if gmpy2.is_strong_prp(p, 2) and gmpy2.is_prime(p, 30) and lucas_np1_proof(p, min(pos)):
                return z
    return None

def zL(L):
    top = (mpz(1) << L) - 1
    if L == 2:
        return (L, 0, (), "proved", 3)
    for z in range(0, L - 1):
        # order: lowest zero position as high as possible first (so p + 1 = 2^b * odd with b large: N+1 proof)
        for pos in sorted(combinations(range(L - 2, 0, -1), z), key=lambda c: (-min(c), c) if c else ()) if z <= 2 else combinations(range(L - 2, 0, -1), z):
            p = top
            for a in pos:
                p -= mpz(1) << a
            if not gmpy2.is_strong_prp(p, 2):
                continue
            if gmpy2.is_prime(p, 30):
                if p < (mpz(1) << 64):
                    st = "proved(<2^64)"
                elif z >= 1 and lucas_np1_proof(p, min(pos)):
                    st = "proved(N+1)"
                elif z == 0:
                    st = "Mersenne(PRP; LL-known)"
                else:
                    st = "PRP"
                if st == "PRP":
                    # rigorous fallback: least z' with a prime whose zeros all lie above L/2 (N+1 provable)
                    st = "PRP;proved_bound=" + str(proved_bound(L, z))
                return (L, z, pos, st, int(p) if L <= 64 else None)
    return (L, None, (), "none", None)

if __name__ == "__main__":
    Lmax, procs = int(sys.argv[1]), int(sys.argv[2])
    Lmin = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    with Pool(procs) as pool:
        res = list(pool.imap_unordered(zL, range(Lmax, Lmin - 1, -1), chunksize=1))
    res.sort()
    print("# L z(L) f(2^L-1) zero_positions status")
    best = {}
    for L, z, pos, st, p in res:
        f = min([z] + [(L - L2) + best[L2] for L2 in best])
        best[L] = z
        print(L, z, f, ",".join(map(str, pos)) if pos else "-", st)
