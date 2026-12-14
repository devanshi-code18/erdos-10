# A01 plan: disproof beyond congruences

Notation. S_k = {s >= 0 : s_2(s) <= k}. n is k-bad if n - s is not prime for all s in S_k, s <= n.
Disproof = for every k, infinitely many k-bad n. Expected answer: disproof false; aim = barrier theorems for defined classes, plus best constructions at small k.

## Statement A (periodic coverings), first lemma
For an odd modulus Q and residue r, (Q,r) is a k-covering if every s in S_k has gcd(r - s, Q) > 1.
A(k): no k-covering exists for any odd Q. Find least K0 with A(K0).
Known: A(1) false (Erdos: 3,5,7,13,17,241). k=2: Fermat primes give r = 0 mod F_0..F_m covering 2^a(1+2^d) with v_2(d) <= m only; Crocker/Pan use growing moduli. Conjecture A(2) true.
Attack: reduce S_k structure to "shifted k=1 coverings": for s = 2^a(1+2^d), each d needs a k=1 covering with residues r_p/(1+2^d); show the shifts cannot all align. Computation: exact search for k=2 coverings with bounded L = ord_Q(2) (finite problem on (Z/L)^2).

## Statement B (truncation barrier, class C(L))
Certificate of n: set P of primes, p | n - s for every s in S_k, s <= n-2, all ord_p(2) | L.
If T = floor(log2 n) >= k L then the certificate is a full periodic k-covering mod Q => contradicts A(k).
So any k-bad n needs L > log2(n)/k. Quantify what this forces on prime sizes / CRT modulus; find precise class where "modulus > n" is a theorem.

## Statement C (algebraic factorizations)
n = F(x): n - s reducible only if s in a thin set (Capelli / Fried). For k >= 2 the algebraic part covers a lower-dimensional exponent family.
Need robust A: a finite covering cannot cover all of S_k outside a finite union of lower-dimensional exponent cosets. Prove for k >= K1.

## Statement D (growing coverings vs density)
Crocker-type n = multiple of 2^T - 1. Count what fraction of S_k with exponents < T stays uncovered by primes with ord | T; heuristic and exact counts at budget 3,4,5.

## Order of work
1. Prove/compute A(2), A(3). 2. Write B as a theorem. 3. Robust A + C. 4. Experiments on growing coverings at budget 3-5. 5. Read prior report only after 1 to avoid duplication.
