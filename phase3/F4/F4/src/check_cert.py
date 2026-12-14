#!/usr/bin/env python3
"""F4 certificate checker (pure Python, independent of the search codes).
Input: lines from post.c:  n bodd r3 m3 p3 s2(n-1) s2(n-2) | x:f x:f ...
For each line it proves, from the certificate alone:
  (a) n is odd and n - m is composite for EVERY even m <= n-3 with s_2(m) <= 2
      (a prime factor < 64 found here by trial division, or the certificate's factor f with 1 < f < x, f | x);
  (b) p3 = n - m3 is prime, m3 even with s_2(m3) = 3 (deterministic Miller-Rabin, Sinclair bases, valid < 2^64;
      with --td also by trial division up to sqrt(p3));
  hence b°(n) = 3 exactly; and with s_2(n-1) >= 4, the even N = n+1 has b(N) = 1 + b°(n) = 4 exactly;
  b(n) = min(3, s_2(n-2)) for the odd n itself.
Prints a summary; exit status 1 on any failure."""
import sys

SMALL = [p for p in range(2, 64) if all(p % d for d in range(2, p))]
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)

def is_prime_mr(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def is_prime_td(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def main():
    td = '--td' in sys.argv
    ok = bad = 0
    need4 = 0
    for line in sys.stdin:
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        head, _, tail = line.partition('|')
        f = head.split()
        n, bodd, r3, m3, p3, s1, s2 = (int(t) for t in f[:7])
        hard = {}
        for tok in tail.split():
            x, fac = tok.split(':')
            hard[int(x)] = int(fac)
        good = n % 2 == 1 and n >= 3
        L = n.bit_length() - 1
        ms = [0]
        for b in range(1, L + 1):
            ms.append(1 << b)
            for a in range(1, b):
                ms.append((1 << b) + (1 << a))
        for m in ms:
            if not good:
                break
            if m > n - 3:
                continue
            x = n - m
            if any(x % p == 0 and x != p for p in SMALL):
                continue
            fac = hard.get(x)
            if fac is None or not (1 < fac < x and x % fac == 0):
                good = False
        good = good and bodd == 3 and m3 % 2 == 0 and bin(m3).count('1') == 3 and m3 <= n - 3 and p3 == n - m3
        good = good and is_prime_mr(p3) and (not td or is_prime_td(p3))
        good = good and s1 == bin(n - 1).count('1') and s2 == bin(n - 2).count('1')
        if good:
            ok += 1
            if s1 >= 4:
                need4 += 1
        else:
            bad += 1
            print('FAIL', n)
    print(f'checked {ok} certificates, {bad} failures; even N = n+1 needing exactly 4 powers: {need4}')
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
