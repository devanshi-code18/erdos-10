# A06 plan: conditional theory for Erdos #10

Notation. L = L(n) = floor(log2(n/(2K))). Tuples a in [0,L)^K, m(a) = sum 2^{a_i} <= n/2.
r_K(n) = #{a : n - m(a) prime}. For odd prime q: d_q = ord_q(2), H_q = <2> mod q,
mu_q = uniform measure on H_q, mu_q^{*K} its K-fold convolution.

## Statements to attack
1. Local theory (unconditional, the real content).
   - L1: mu_q^{*K}(x) <= 1/d_q for all K >= 1, x.
   - L2: correlations across q are what kill K=2 (Crocker: n = 2^{2^m}-1, Fermat moduli,
     events v_2(a-b)=j disjoint and exhaustive). So the singular series must be the JOINT
     sifted density delta_K(n;W) = P_e( gcd(n-m(e),W)=1 ), e uniform mod D_W = lcm d_q,
     not the Euler product. Show the Euler-product form of Hardy-Littlewood is FALSE at K=2.
   - L3 (target): for K = K0 (hope 4 or 5) and every large n,
     delta_K(n; W_n) >= (log log n)^{-C} with W_n = all primes q with q <= z or d_q <= D(n).
     Tools: split q by size of H_q vs q; large subgroups -> Fourier/Gauss sums; small
     subgroups -> integer relations among powers of 2 (q | 2^{i1}+..-2^{ik}); alignment
     budget: n has L bits, so n can sit at bad residues for only few q.
2. Conditional theorems (each proved in full, K explicit):
   - H_HL(K, delta): r_K(n) = S_K(n) L^K/ln n + O(L^K (log n)^{-1-delta}), S_K = joint
     local density. Then L3 => YES with budget K.
   - H_rough(K): primes are proportional to W-rough elements of the family (lower bound
     only, constant c). Weaker; same proof.
   - Weakest target: a one-sided, averaged-over-tuples hypothesis restricted to ONE
     sub-family (e.g. fix the top bits, vary only 2 exponents) if L3 can be localized.
3. Barrier (unconditional theorem): any hypothesis consisting of prime-counting statements
   with error >= x^{eps} (GRH, EH, Montgomery for moduli 2^m, 2^m-1, pair correlation
   averaged forms, Bombieri-Vinogradov variants) holds equally for P' = P minus a set of
   size x^{o(1)} on which YES fails. So none of them implies YES by counting arguments.
   Prove the construction of P' in full.
4. Converse: NO forces, for every K, infinitely many n with delta_K(n)>0 but no prime:
   contradicts H_HL / Cramer-Granville; check whether it contradicts a named conjecture.
5. Ranking of hypotheses by distance from known results.

## First lemma
L1 and the K=2 Crocker computation (exact), then the energy / representation bounds
for mu_q^{*4}, mu_q^{*5} split by d_q.
