# Referee verdicts: F3 milestone 1 (F3_M1.md), 13 Dec 2026

Summary: (1) SOUND; (2) SOUND (standard); (3) SOUND modulo the cited Shkredov–Vyugin bound; (4) SOUND, all head-survival numbers reproduced exactly. One minor slip in a Lemma R consequence bullet.

## (1) Lemma R: SOUND
- Statement: for even n >= 4, f(n) = min(wt(n-2), 1 + f_odd(n-1)). Hence f(n) >= 5 iff f_odd(n-1) >= 4 and wt(n-2) >= 5.
- Proof is correct. An odd prime p <= n has p <= n-1, and wt(n-p) = 1 + wt(n-1-p) because n-1-p is even. The prime 2 gives wt(n-2).
- Own code (exact f by weight enumeration, independent of F3's): 0 mismatches for all even n < 200,000.
- Minor slip (in the consequences bullet, not the lemma): "f_odd(m) >= 4 means m - 2s' is composite for every s' of weight 1..3" must include s' = 0 (m itself composite), i.e. weight 0..3. The "iff, apart from wt(m-1) <= 4" reduction is otherwise correct.

## (2) Theorem A: SOUND (standard result)
- Statement: F(y) = n - sum_{i<=k} 2^{w_i} y^{M_i} with k >= 2, n != 0, rank M = k is irreducible in C[y^{+-1}].
- Checked line by line:
  - V = hyperplane minus coordinate hyperplanes is smooth and connected; it is nonempty and not inside any {Y_i = 0} since n != 0.
  - The loop around D_i is e_i: D_i has a point with the other Y_j != 0 when k >= 2, and Y_i restricts to a transverse coordinate since some alpha_j != 0 for j != i. So pi_1(V) -> Z^k is onto.
  - Smith normal form plus torus automorphisms reduce to the isogeny z -> z^D. Its preimage of V is connected (surjectivity onto Z^k/DZ^k) and etale, hence smooth, hence irreducible and reduced. So F = unit times an irreducible; F is not a unit since its rows are independent and nonzero.
- The consequence (a factoring identity forces rank <= k-1, so O(H^(k-1)) exponent points) follows.
- Checks: reran exp/thmA_check.py (rank-2 reducible cases only at n = 16, a power of two, matching the claim). Own check: 180 random Laurent cases with k = 2..4, rank k, negative exponents allowed: 0 reducible over Q.
- Novelty: classical in substance (irreducibility of sparse polynomials with independent exponent vectors); the topological proof is clean.
- HYPOTHESIS A' is correctly labelled unproved.

## (3) Theorem B: SOUND, modulo Shkredov–Vyugin as used in A01 Lemma 1(c)
- Statement: log2 W <= C H, any residues, theta in [3/4, 1]. Primes with ord_q(2) >= H^theta cover <= (log(1/theta) + o(1)) H^3 of the triples in [0,H)^3.
- Checked:
  - N_q <= (H+d)^3 M_3(q), using ceil(H/d) <= (H+d)/d.
  - M_3(q) <= 1/q + kappa(d), with kappa(d) <= 20 d^(-4/3) for d >= 100 (verified at d = 100: 0.0376 <= 0.0431; asymptotic constant about 12.7).
  - (i) d_q >= H: N_q <= H^2 and there are <= C H/log2 H such primes, so o(H^3).
  - (ii) Structured part: <= 160 C H^(4 - 4 theta/3)/(theta log2 H) = o(H^3) exactly when theta >= 3/4.
  - Mass lemma: the j-th smallest prime of the set is at least the j-th prime >= Y_0, and the product bound caps the count. So sum 1/q <= sum over primes p in [Y_0, (C log 2 + o(1))H + Y_0] of 1/p = log(1/theta) + o(1) (Mertens); for Y_0 = eps H it is o(1).
- Variants: k >= 3 (M_k <= M_3, factor 2^k on the structured part) and B' (at most B primes per order: structured sum <= 160 B sum_{d >= H^theta} d^(-4/3) = o(1) for every theta > 0) are correct.
- Dependency: A01 Lemma 1(c) cites Shkredov–Vyugin 2012 Cor. 1.2 / Shparlinski arXiv 1301.2872 Lemma 3. I did not re-verify that source statement here.

## (4) Corollary C: SOUND; raw-survival numbers reproduced exactly
- Logic: the tail (orders >= H^theta, theta >= 3/4) covers <= log(1/theta) + o(1) wherever it lands; the head leaves >= u for every residue choice; so >= (u - log(1/theta) - o(1)) H^3 triples survive. Equidistribution of [0,H) mod Lambda costs O(1/H). The threshold is theta > max(3/4, e^(-u)), with theta = 3/4 allowed when u > log(4/3) = 0.2877.
- Own exact branch and bound over all residue choices (ordered triples in (Z/Lambda)^3, head = every prime with ord_q(2) | Lambda), certified minima:

| Lambda | head primes | min survivors / total | raw u | sigma | threshold |
|---|---|---|---|---|---|
| 16 | 3, 5, 17, 257 | 1680 / 4096 | 0.41016 | 0.8203 | 3/4 |
| 48 | 3, 5, 7, 13, 17, 97, 241, 257, 673 | 30946 / 110592 | 0.27982 | 0.7187 | e^-u = 0.7559 |
| 60 | 3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321 | 56428 / 216000 | 0.26124 | 0.7410 | e^-u = 0.7701 |
| 64 | 3, 5, 17, 257, 65537, 641, 6700417 | 106200 / 262144 | 0.40512 | 0.8115 | 3/4 |
| 80 | 3, 5, 11, 17, 31, 41, 257, 61681, 4278255361 | 172694 / 512000 | 0.33729 | 0.7859 | 3/4 |

- These match F3's 0.410, 0.2798, 0.2612, 0.405, 0.3372, and the stated thresholds 0.756 and 0.771.
- Not re-checked: the "whole Fermat engine >= 0.296" row (cited from A12 R6) and A01 Thm 2' (0.0673).
- The budget-5 reading via Lemma R is correct for the stated scope (head class plus large-order tail, log W <= C log n).
