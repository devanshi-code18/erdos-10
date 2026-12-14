# A03 plan: sieve, almost-prime version

Notation. L = floor(log_2 n). S_k = {s >= 0 : s_2(s) <= k}. A = A(n,k) = {n - s : s in S_k, n - s > 1}.
P_r = integers with Omega <= r.

## Target as briefed
T(k,r): every large n is in P_r + S_k.

## First observation (drives everything)
|A| <= sum_{j<=k} C(L+1,j) <= (L+1)^k. For fixed k the sifted set has polylog size, elements of size ~n.
Any sieve driven by the data {|A_d| : d <= D} needs D <~ |A| (for d > |A| the expected count |A|g(d) < 1 and
integer rounding alone makes sum |r_d| >~ |A|). With D <= (log n)^{k+o(1)}, every Richert/Chen/DHR weighted
sieve outputs r >= log n / log D - O(1) >= log n / ((k+o(1)) log log n). So T(k,r) with fixed (k,r) is out of
reach of sieve methods. Plan: prove this barrier precisely, then pivot to the strongest sieve theorems.

## Statements to attack
1. Barrier B1 (PROVED target): axiomatic sieve at level D > 4|A| violates the remainder requirement; hence
   r >= (1-o(1)) log n/(k log log n) for any sieve proof with fixed k.
2. Reduction B2 (PROVED target): T(k,r) for n = 2^m - 1 gives infinitely many P_r with <= k zero bits;
   for n = 2^m gives P_r of form 2^m - s. Check literature: open for fixed r? (same sparse-sequence class.)
3. Theorem F (fixed k, PROVED target): for fixed k >= k0 and large n there is s in S_k with n - s free of
   primes < (log n)^{c k}; so Omega(n-s) <= C log n/(k log log n). Needs: equidistribution of
   2^{a_1}+...+2^{a_k} mod d for d <= (log n)^{ck}, uniform in n, via moments
   N_j(q) = #{a,a' in [0,L)^j : sum 2^{a_i} = sum 2^{a'_i} mod q}; small-order moduli (q | 2^t - 1, t small)
   handled separately.
4. Theorem G (k = theta log_2 n, PROVED target): explicit pairs (theta, r): every large n is
   P_r + at most theta log_2 n powers of 2. Base: [n - 2^K, n) subset of n - S_K + interval sieve.
   Improvement target: use digit structure (|S_K| = n^{H(theta)} >> n^theta) via level of distribution of
   digit-restricted sets beyond the interval.
5. r = 1 map: what Type I / Type II information on A (or on primes in n - S_k) a prime result needs; why
   parity blocks it even at level |A|^{1-eps}.

## First lemma
L1: For squarefree d with every prime factor p having ord_p(2) > t0, the number of (a_1..a_k) in [0,L)^k with
sum 2^{a_i} = n (mod d) is L^k/d (1 + O(E)) with E explicit, uniformly in n.

## Labels
PROVED / CHECKED / HEURISTIC / HYPOTHESIS / DEAD END on every claim. Hostile-referee pass before reporting.
