# A12 wildcard: plan (written before reading the prior report)

Statement. k(n) := min_{p<=n prime} s_2(n-p). Q: is k(n) bounded for large n?
E_k := {n >= 2 : k(n) > k} (exceptional set at budget k). E_0 = non-primes.

## Candidate routes (any area)
1. Morphological / dynamical recursion: E_{k+1} = Phi(E_k), Phi(E) = {n in E : n - 2^a in E for all 2^a < n}
   (erosion by {0} u {2^a}). Study Phi as a dynamical operator on {0,1}^N.
2. One-sided digit metric d(n,m) = s_2(n-m) (m<=n): k is 1-Lipschitz, k(n) <= k(m) + s_2(n-m). Ball packing of
   exceptional sets.
3. Ergodic averages along B_k (sums of <= k powers of 2): mean/pointwise ergodic theorems, Furstenberg systems of primes.
4. Dense-model transference (Green-Tao) for P + B_k.
5. Additive complements of primes (Lorentz, Ruzsa, Kolountzakis): B_k as a structured complement.
6. Automata / Buchi arithmetic: E_k vs 2-automatic families; definability.
7. Model theory / overspill: nonstandard counterexample with nonstandard budget.
8. Transcendence / Mahler functions: G_1(z^2)=G_1(z)-z, positivity of coefficients of F_P * G_k.
9. Exponential-polynomial prime values: n - sum 2^{a_i} on the box [0,L]^k (Birch-type analogue).
10. Kolmogorov complexity: primes in low-complexity sets near n.
11. Random walks x -> 2x + e mod q (Chung-Diaconis-Graham) for local distribution of B_k.
12. Hilbert cubes in composites: counterexample forces n - B_k(n) inside composites.

## Choice
Routes 1+2 (dynamics of the erosion operator + one-sided digit metric). Least explored: every published approach
attacks a fixed budget directly; nobody studies how bounds on E_k propagate along k. It isolates exactly what
information about E_k (not about primes) would close the problem, and yields sharp, checkable transfer theorems.

## First lemmas
L1 (transfer). n in E_{k+j} => n - B_j(n) subset E_k. Hence |E_k cap [1,N]| <= (log N)^C => E_{k+C+1} finite.
L2 (sharpness). For any f -> infinity there is E with |E(N)| <= (log N)^{f(N)} and Phi^j(E) infinite for all j:
   pure counting transfer cannot beat polylog.
L3 (ball packing). |E_{k-j}(N)| >= |E_k(N)| |B_j| / M_j, M_j = clustering multiplicity. Find what controls M_j.
Then: compute |E_k(N)|, multiplicities, cluster structure for k <= 3 (exact, sieve), and look for a structural
theorem on E_k that is both provable and strong enough to push the transfer.
