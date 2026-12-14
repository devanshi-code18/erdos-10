# Representation counts r_j(n) = #{even m <= n-3 : s_2(m) = j, n - m prime} for odd n, j = 0..3,
# for every n in the E_2 list (r_0 = r_1 = r_2 = 0 there) and for random odd n of the same size.
# Usage: python3 reps.py E2file(s) > reps.txt
import sys, numpy as np, numba as nb
from numba import prange
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bwd import is_prime, SMALL, BASES

@nb.njit(parallel=True, cache=True)
def r3_counts(ns, small, bases):
    out = np.zeros((ns.shape[0], 4), dtype=np.int64)
    for i in prange(ns.shape[0]):
        n = ns[i]
        L = 0
        t = n
        while t:
            L += 1; t >>= 1
        if is_prime(n, small, bases):
            out[i, 0] += 1
        for a in range(1, L):
            m1 = 1 << a
            if m1 + 3 <= n and is_prime(n - m1, small, bases):
                out[i, 1] += 1
            for b in range(1, a):
                m2 = m1 + (1 << b)
                if m2 + 3 <= n and is_prime(n - m2, small, bases):
                    out[i, 2] += 1
                for c in range(1, b):
                    m3 = m2 + (1 << c)
                    if m3 + 3 <= n and is_prime(n - m3, small, bases):
                        out[i, 3] += 1
    return out

def main():
    E = set()
    for f in sys.argv[1:]:
        for line in open(f):
            if line.strip() and not line.startswith('#'):
                E.add(int(line.split()[0]))
    E = np.array(sorted(E), dtype=np.int64)
    R = r3_counts(E, SMALL, BASES)
    print("# n r0 r1 r2 r3")
    for n, r in zip(E.tolist(), R.tolist()):
        print(n, *r)
    # random odd n of the same sizes, and random odd n = 0 mod 255 (same class as E_2)
    rng = np.random.default_rng(1)
    for name, mult in (("random odd", 1), ("random odd, 0 mod 255", 255)):
        sys.stderr.write(f"# {name}: k  mean r2  mean r3  min r3 (2000 samples)\n")
        for k in range(30, 48):
            if not any((1 << k) <= x < (1 << (k + 1)) for x in E.tolist()):
                continue
            u = rng.integers((1 << k) // mult, (1 << (k + 1)) // mult, 2000)
            ns = (u * mult) | 1 if mult == 1 else u * mult
            ns = ns[ns % 2 == 1]
            Rr = r3_counts(ns.astype(np.int64), SMALL, BASES)
            sys.stderr.write(f"{k} {Rr[:,2].mean():.1f} {Rr[:,3].mean():.1f} {Rr[:,3].min()}\n")

if __name__ == "__main__":
    main()
