# A11 plan: neighbouring problems ladder

General form P(A,B,k,N): every large n in N is a + b_1+...+b_j, a in A, j<=k, b_i in B.
Original: A = primes, B = {2^a}, N = Z. S_k(n) = {m<=n : s_2(m)<=k}, |S_k| ~ (log_2 n)^k/k!.

Core difficulty (first principles): |S_k(n)| is polylog(n). Any A whose membership
depends on prime factors of size n^{Omega(1)} (primes, P_2, P^+ large, squarefree via
large p^2) must be controlled on polylog many specific integers n - m. Expect every
such rung to break at the same input: control of "large" prime factors of n - m on a
polylog set. Rungs governed only by small primes should be provable.

Rungs to attack, in order:
1. N = progression, or any N with N + S_j covering all large n: EQUIVALENT to original
   (k -> k+j). First lemma: n - r in N for some r < q, s_2(r) <= ceil(log2 q).
2. A = integers coprime to fixed Q (any finite Q): fixed K independent of Q?
   First lemma: local solvability of sum of K powers of 2 avoiding one class mod p,
   uniformly over all p | Q, and a CRT/independence step across primes.
3. A = z-rough numbers (no prime factor <= z(n)), z growing: largest z provable for
   fixed k. Tool: count pairs (m,p) with p | n-m via ord_p(2) and the product trick.
4. A = squarefree. k=1 is Erdos #11 (check status). Find smallest provable k, or k(n).
5. A = {x : P^+(x) > g(n)}: product/valuation counting gives g ~ log n loglog n?
6. Growing k: k(n) for primes (BHP gives 0.525 log_2 n), for squarefree, rough numbers.
7. B = {2^a 3^b}, base b, B = smooth numbers.
8. Prime ideals / Gaussian primes.
For the first rung that fails: isolate the single missing input.
