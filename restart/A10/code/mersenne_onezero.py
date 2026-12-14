# For L = 2^s: list a in [1, L-1] with 2^L - 2^a - 1 a probable prime (Miller-Rabin, 20 bases via sympy.isprime
# for L <= 64, else MR with 12 fixed bases). By N4 these are the only primes p with s_2(2^L - 1 - p) <= 2 (L >= 8).
import sys, sympy
from concurrent.futures import ProcessPoolExecutor
def mr(n, bases=(2,3,5,7,11,13,17,19,23,29,31,37)):
    if n < 2: return False
    for p in bases:
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d //= 2; s += 1
    for b in bases:
        x = pow(b, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def test(args):
    L, a = args
    n = (1 << L) - (1 << a) - 1
    return a if (sympy.isprime(n) if L <= 64 else mr(n)) else None
if __name__ == '__main__':
    for s in range(3, int(sys.argv[1])+1):
        L = 1 << s
        with ProcessPoolExecutor(160) as ex:
            hits = [a for a in ex.map(test, [(L, a) for a in range(1, L)], chunksize=4) if a is not None]
        print(L, len(hits), hits[:12], flush=True)
