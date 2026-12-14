# A10 plan: barriers and models for Erdős #10

Notation. S_k = {m >= 0 : s_2(m) <= k}. W(n,k) = {p prime : p <= n, s_2(n-p) <= k} (witnesses).
YES_k(P) for a set P of "primes": all large n have n - m in P for some m in S_k, m <= n.
L = log_2 n.

## YES-side barriers (classes that cannot prove YES)
Y1 Deletion barrier (main). Any property Pi of sets of primes stable under deleting a set
   with counting function D(x) <= (log x)^{w(x)} (w -> infinity arbitrarily slowly) cannot
   imply YES_k for any k. Construction: sparse n_j, delete W(n_j, k_j), k_j -> infinity.
   Quantitative form: Pi stable under deleting (log x)^{K} primes cannot imply YES_K.
   Lemma 1: |S_k cap [0,n]| = sum_{j<=k} C(L+1, j) <= (L+1)^k.
   Corollaries: BV / EH-type averaged statements, pointwise GRH-strength counts with error
   >= x^delta, short-interval counts, exponential sums over primes, digit-restricted prime
   counts (all with error >= x^delta) are deletion-stable => cannot alone give YES.
   Sharpness: threshold for deletions that kill budget K infinitely often.
Y2 Local-information barrier. Arguments using only residues of n - m (m in S_k) modulo
   integers <= D, with lcm(1..D) <= n^{1-eps}: a prime-free B with the same residue data
   exists. Plus level ceiling: a set of X integers has no level of distribution beyond
   X^{1+o(1)}, so sieve-only on A = n - S_k sifts only to (log n)^{O(k)}.
Y3 Averaged-over-n barrier: "almost all n" inputs cannot reach all n (models with
   exceptional sets x^{1-delta} that keep the averaged inputs).

## NO-side barriers (classes that cannot prove NO)
N1 Fixed covering (modulus M independent of n): kills only budgets k < log_2 g(M)
   (Jacobsthal g). Lemma: [0, 2^k) subset of S_k. Refine with the 2-adic structure:
   k_cov(M) := max blocked budget; compute k_cov for small M.
N2 Bounded moduli (all primes q <= y, n-dependent residues): blocks only
   k <= log_2 g(P_y) = 2 log_2 y + O(log log y).
N3 Union-bound / density barrier: certificate by primes Q needs sum of covered fractions
   >= 1; covered fraction of k-sums mod q is <= 1/ord_q(2), and for k >= 3 it is ~1/q plus
   structured solutions. Crocker-type (Fermat / cyclotomic) constructions die at k = 3?
   Make "algebraic factorization of bounded degree" precise: n = F(2^N), moduli = values of
   factors of polynomials F(x) - m(x).

## Random model
R1 Cramér model with local factors: P(n-m prime) = sigma(n-m)/ln n, sigma = local factor
   at odd primes (2-adic structure of m mod q). E #W(n,k) ~ sigma(n) L^{k-1}/(k! ln 2).
R2 Predict minimal eventual budget and exception counts per dyadic interval at each budget;
   test vs exact counts (first n needing 4: 1,117,175,146).

First lemma: Lemma 1 + Y1 construction, written fully. Then N1/N2, then R1 numerics.
