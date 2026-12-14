# Referee verdicts: Erdős #10 report.md, items 1-4 (independent referee, 13 Dec 2026)

All four items: SOUND. No counterexample found. Gaps listed are presentational and fixable in a line each.

## (1) Uniform finite congruence avoidance (full proof, beyond the atom lemma): SOUND
Checked line by line:
- (1) sum_{d(p)=d} 1/p <= (1+log d)/d: correct (i-th prime of order d is > id). Exact check: no violation for d <= 70.
- (3) rho_Q >> (log Q)^-2: correct. Mertens up to x = exp((log Q)^2); sparse mass <= sum d^-9; dense p > x handled by Rankin with sigma = 1/log Q (Euler factors finite for sigma < 1/2).
- Head: the walk on Z/N_D has step support containing 1, 2, so it mixes. K depends only on Q. The union bound for Q-smooth orders > D uses (2) and the convergence of sum over Q-smooth d of (1+log d)/d. Avoidance probability >= rho_Q/2; conditioning density <= 2/rho_Q.
- Distorted layer law: masses sum to 1, densities <= 1/(1-delta_q); (alpha-delta)_+ <= alpha^2/delta. Density domination for functions of a coordinate subset holds (mixtures of dominated conditionals), giving the factor (2/rho_Q) theta(n).
- E_U f_p << 1/p (BGK at d > p^(1/10)); pointwise f_p <= 1/p + C q^(-4j) via (2) on cosets of the order-q^j subgroup.
- Pairs: the joint law of (a mod d, b mod d') is uniform on {a = b mod gcd(u,u')}, so Fourier inversion gives E f_p f_p' << 1/(pp').
- W_q << (log q)^3/q (actually (log q)^2/q). Dense leaks << (log Q)^8 Q^(-3/4); sparse leaks << (log Q)^2/Q; both -> 0.
- Two-prime bound: unbalanced case (p <= p'^(1/20)) by BGK on the projection kernel (size >= p'^(1/20)). Balanced case (p, p' >= N^(1/21)) follows directly from Bourgain-Chang, C. R. 339 (2004), Thm 2.1 (bounded number of primes > q^eps0, projections > q^eps). I did not referee the report's self-contained ring flattening line by line; it is not needed given Bourgain-Chang.
Fixable gaps:
- "Bourgain's arbitrary-modulus bound applies directly because the subgroup has size > (pp')^(1/20)" is imprecise: subgroup size is not the hypothesis. Cite Bourgain-Chang Thm 2.1 for the balanced case and the report's kernel argument for the unbalanced case.
- The diagonal term E f_p^2 also has a p^-2 part, giving sum theta(u)/p^2 <= W_q/q. It is summable after the q^(1/4) weight; add it to the display.

## (2) K = 3 for prime-power orders: SOUND
- Decoupling: for p of order q^a, 2^x mod p depends only on the q-coordinate of x, so CRT separates order bases. For odd q, fixing the third exponent's q-coordinate shifts targets; for q = 2 all three are random. Distinctness: add multiples of the period.
- Jacobi-sum case (p < t^(4/3)): mu*2(c) <= 1/p + sqrt(p)/t^2 verified (principal pair (p-2)/(p-1)^2 <= 1/p; 3(m-1) unit terms absorbed).
- Stepanov case (p >= t^(4/3)): linear conditions DA + D(D-1)/2 < M^4; Psi is nonzero by the block / falling-factorial Vandermonde argument (exponents td+i distinct and < p since tM <= p); multiplicity D < p; root count < (180/53)t^(2/3) + 90/53 < 4t^(2/3). Numerically: no t in [27, 2e5) violates it.
- Exact two-draw atoms for all 233 primes < 3e5 with prime-power order 3 <= t <= 3000: max atom / (1/p + 4t^(-4/3)) = 0.643.
- Constants recomputed:
  - q=5: U(5)+U(25) = 0.4654, reciprocal tail 0.0312, error tail 0.190 (report's bounds 0.466/0.032/0.242).
  - q=3: orders 3, 9, 27 have the single primes 7, 73, 262657 (the report's 1, 1, 2 bound is conservative); U(81) = 0.1361; tails 0.0217 / 0.182.
  - Dyadic: the Fermat-factor enumeration reproduces the largest triple counts 3, 13, 33, 57, 105, 597, 201 and the sum 86867/131072 = 0.6627; tails 0.0511 / 0.182 / 0.0009.
  - Every union bound is < 1 (q=5: 0.686; q=3: 0.858; dyadic: 0.897 with exact tails, 0.962 with the report's bounds).

## (3) Nearby primes in progressions (>> X Lambda/(1+Lambda) inputs, Lambda = (log H)^d/log X): SOUND
- c = r - u - s0 - d 2^a0 is coprime to M (odd primes via avoidance; parity since r-u is odd and the rest is even). Powers 2^e with e = a0 mod T, e >= v are = 2^a0 mod M. Shifts are distinct, <= H/4, multiples of 2^ceil(log2(H)/2) >= sqrt(H); |S| ~ (log H)^d; n lies in [X,2X] with n = r mod M and p in [n-H/2, n]; budget K+d+1.
- First moment ~ X Lambda (PNT in a fixed progression).
- Second moment: the Selberg two-form upper bound is uniform in even D != 0 (level X^(1/16), error z^6, G >> (log X)^2/W(D) by the Markov truncation). The Romanoff-type average sum_a W(2^a+b) << log H holds (primes > (log H)^2 contribute a bounded factor; at most log H/o(m) + 1 exponents per m); total sum_{s != s'} W << (log H)^(2d).
- Cauchy-Schwarz gives the count; distinct shifts give distinct primes separated by >= sqrt(H). The applications check: d=2, H = exp(sqrt(log X)) gives Lambda = 1; H = X^(1/2) gives Lambda ~ log X.
- No gap.

## (4) Bounded-exponent sieve (remainder n-s >= n/2 free of primes <= c_B (log log n)^B): SOUND
- Size: E = floor(log2(n/(2(K+r)))), so s <= n/2. log L <= pi(U) log z = O(B U), so L <= E^(1/2); reduced exponents in [1,L] and appended exponents 1+jL <= E are admissible.
- Head primes (d(p) | L): each appended power is 2 mod p, so avoidance at target n - 2r works.
- Other p <= z: some prime-power factor of d(p) is missing from L, so its prime is > U and ord_p(2^L) > U, p > U.
- One appended power mod m: TV O(z^T/E^(1/2)) from uniform on the coset 2<2^L>. Bourgain-Chang applies: at most T primes, each > m'^(1/(BT)), projections >= U >= m'^(1/(BT)). Relative Fourier error z^T U^(-eta r) -> 0 for r > BT/eta.
- Bonferroni: sum of 1/p over (U, U^B] is log B + o(1); joint probabilities are (1+o(1))/m uniformly over sets of size <= T; truncation error <= (log B + 1)^(T+1)/(T+1)!. Survival >= 1/(2B) - o(1) > 0. Parity handled by n odd, s even.
- No gap.

Code: my own scripts (exact atoms, Fermat enumeration, constants, bound (1), root-count inequality) run on an attached node; numbers above.
