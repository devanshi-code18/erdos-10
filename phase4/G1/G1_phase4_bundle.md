# G1 phase 4, milestone 1: the inverse theorem for Σ_{a<T} e(2^a k/e). The claim is false as stated, the true inverse theorem, and why no inverse theorem can close CL

Notation. e | 2^T - 1, k a unit mod e, S(k,e) = Σ_{a<T} e(2^a k/e), K = k(2^T-1)/e ∈ [1, 2^T - 2], and w ∈ {0,1}^{Z/T} the cyclic T-bit word of K. Then 2^a k/e mod 1 = x_a := Σ_{j>=1} w_{a+j} 2^{-j} (indices mod T, suitably oriented), i.e. the T-periodic binary expansion of k/e read from position a.

## 1. The claim (structured = (a) e is up to T^{O(η)} a product of divisors of 2^t - 1 with t <= T^{1-c}, or (b) the expansion of k/e is concentrated near a short-period block) is FALSE in any non-tautological reading
Proposition C1 (PROVED). Let T >= 7 and e = 2^T - 1.
- (i) If w has Hamming weight <= T/20, then |S| >= 0.53 T.
- (ii) If every cyclic run of w has length >= 30, then |S| >= 0.73 T.
Proof. If the window w_{a+1..a+m} is constant, then x_a lies within 2^{-m} of 0 mod 1, so Re e(x_a) >= cos(2π 2^{-m}). Take m = 4 (cos(π/8) = 0.924).
- (i) At most 4·T/20 = T/5 windows contain a 1, so Re S >= (4/5)(0.924)T - T/5 = 0.539 T.
- (ii) At most (m-1)·#runs <= 3T/30 windows are non-constant, so Re S >= 0.9·0.924 T - 0.1 T = 0.73 T. ∎
Sizes. Family (i) has >= binom(T, T/20) >= 2^{0.28T}/(T+1) units; family (ii) has >= 2^{T/31 - O(1)} units (runs of length 30 or 31 chosen freely; density 1/2). If T is prime, every prime factor of 2^T - 1 has 2-order exactly T, so (a) fails outright. Family (ii) has density 1/2 and, by an entropy count, most of its members are at Hamming distance >= c·T from every word of period <= T^{1-c}. So (b) can only hold if "concentrated" means "the points x_a are Fourier-biased", which is the conclusion |S| large itself (Theorem I1).
CHECKED (exact big-integer arithmetic; e = 2^T - 1 is PRIME for T = 61, 89, 107, 127; 200 random k each). Mean |S|/T for uniform words: 0.113, 0.098, 0.081, 0.075. For Bernoulli(0.1) words: 0.69–0.71. For Bernoulli(0.25): 0.37. For density-1/2 Markov words with long runs (stay probability 0.9): 0.68–0.71. So the large-sum set is exponentially large even for a PRIME modulus with |<2>| = T = log2(e+1).

## 2. The true inverse theorem
Theorem I1 (digit form; PROVED, exact). For every m >= 1, with ν_m the empirical distribution of the T cyclic m-blocks of w and 0.u = Σ_{j<=m} u_j 2^{-j}:
  | S/T - Σ_{u ∈ {0,1}^m} ν_m(u) e(0.u) | <= 2π·2^{-m}.
Since Σ_u e(0.u) = 0, |S| >= T^{1-η} forces ||ν_m - U_m||_1 >= T^{-η} - 2π 2^{-m} >= T^{-η}/2 for m >= η log2 T + 4. Conversely, any word whose m-block law has Fourier coefficient >= 2T^{-η} at the value map gives |S| >= T^{1-η}. The only structure is: the m-block statistics of the expansion of k/e, at m ≍ η log T, are T^{-η}-far from uniform.
Large-subgroup regime (PROVED via Bourgain–Chang Thm 4.7). If e has fewer than C0 prime factors with multiplicity and T = ord_e(2) >= e^δ, then |S| <= T e^{-ε(δ,C0)} for every unit k: no exceptions. With many prime factors the analogue (Bourgain, J. Anal. Math. 97 (2005)) should require ord_{e1}(2) >= e1^δ on large divisors e1 | e. Its failure, a large divisor of small 2-order, is exactly alternative (a). I could not access the exact statement (Springer paywall): HYPOTHESIS. So (a) is the structure of the regime T >= e^δ, not of the claim's regime e > T^{1/δ}.
Counting (PROVED for e = 2^T - 1, where every K occurs). By Theorem I1 and the Bretagnolle–Huber–Carol inequality on the m interleaved sequences of disjoint blocks, #{k : |S| >= T^{1-η}} <= 2^T·m·exp(2^m - c T^{1-2η}/m) = 2^T exp(-T^{1-2η-o(1)}) for η < 1/3. For a proper divisor e the K's are multiples of (2^T-1)/e and this count does not transfer.

## 3. Why no inverse theorem can close CL for concentrated moduli (PROVED)
Proposition O1. Let G <= (Z/f)^* with |G| = T and R = 2r. Then Σ_{v mod f} |Ĝ(v)|^{2r} = f·E_r(G)/T^{2r} with E_r(G) >= r!·T(T-1)...(T-r+1) (permutation solutions). Hence
  Σ_{v≠0} |Ĝ(v)|^R >= f·r!(T)_r/T^{2r} - 1.
The Fourier route to Pr(f | m) <= C/f needs this sum to be <= C - 1, which is impossible once f > C·T^r/(r!(1 - r^2/T)). Independently of Fourier analysis, the R-fold coset sums take <= T^R values, so Pr(f | m) ∈ {0} ∪ [T^{-R}, 1].
For a heavy clique (s primes sharing a rough 2-order of size T ≈ p^θ), f ≈ T^{s/θ} > T^{R/2} as soon as s > θR/2. So the obstacle for concentrated moduli is the SUPPORT SIZE of the R-fold sumset, not large Fourier coefficients. Even if every large coefficient were classified, the bulk of coefficients of size ~T^{-1/2} already makes the moment >> 1. The structured/unstructured split therefore cannot replace the class A/B split:
- the heavy-clique part was already circumvented in milestone 9 (super-units use only bounded-order correlations plus exact factorization across cliques);
- class B's obstacle is completeness and decoupling (primes whose rough 2-order is p^{ε0}-smooth), which is not a Fourier-structure phenomenon.

## 4. New barrier for class B (fixed budget): bounded-order correlations cannot handle mass > k/2
Proposition B1 (CHECKED numerically; standard truncated moment problem). Let N exchangeable events each have probability μ/N, N -> ∞ (Poisson limit), and match all joint probabilities of <= k events to the independent ones, i.e. factorial moments E[(X)_j] = μ^j for j <= k, where X = number of events. A real-valued X >= 1 with these moments exists iff μ >= ceil(k/2), computed for k = 1..14 via the truncated Stieltjes (Hankel) conditions for X - 1. For μ < ceil(k/2) the k moments force Pr(X = 0) > 0. Integer-valued feasibility, i.e. a genuine law on events, was not computed: HYPOTHESIS, threshold O(k).
Consequence. Class-B events have total mass M_B ≍ ρ(1/ε0)·log log E -> ∞. A fixed number R of draws gives approximate independence of class-B correlations only up to bounded order (beyond that, Pr(e|m) is hit-or-miss by Proposition O1). So any argument that uses only "correlations of order <= k are approximately independent" cannot exclude Pr(no class-B prime divides m) = 0 once M_B > k/2 (modulo the integer-valued step). A fixed-budget proof for class B must use structure beyond bounded-order correlations: exact factorization (as for class A, which needs completeness) or the arithmetic of hits (hits make the bad events positively correlated, which helps avoidance, but no lower-bound inequality for these non-monotone events is available).

## Status
- Claim as stated: FALSE (C1, PROVED and CHECKED).
- True inverse theorem: Theorem I1, PROVED. Large-subgroup regime: PROVED (few prime factors), HYPOTHESIS (many prime factors).
- Plug-in to CL: impossible by Proposition O1 (PROVED).
- Class B under a fixed budget: barrier B1 for bounded-order methods (CHECKED in the real-valued moment model).
# G1 phase 4, milestone 2: class B. Positive correlation fails; the bounded-order barrier is rigorous (exact certificates)

## (a) Harris/FKG-type positive correlation: FALSE for these events (PROVED by exact computation)
Events A_q = {q | n - Σ_{i<=R} 2^{a_i}}, a_i iid uniform mod t (the complete-period model).
- Same-order pair q = 23, q' = 89 (both have 2-order 11, 23·89 = 2^11 - 1), R = 2, so 121 equally likely sums. Of the 1210 targets n mod 2047 at which both events are possible, the two events are DISJOINT for 1144 (joint probability 0 < product).
- Explicit instance n = 53: Pr(A_23) = 6/121, Pr(A_89) = 4/121, Pr(A_23 ∩ A_89) = 0, hence Pr(none) = 111/121 = 0.91736 < (115/121)(117/121) = 0.91899 = Π(1 - Pr).
- Also R = 3: Pr(none) < Π(1 - Pr) at 1793 of 2047 targets. For t = 12 with q ∈ {5, 7, 13}, R = 3: it fails at 283 of 455 targets.
Reason. The events are not monotone in any lattice order on exponent vectors. For same-order primes with few draws, a joint hit needs n - s ≡ 0 mod qq', while the R-fold sums cover only t^R << qq' residues. So same-order pairs are typically maximally NEGATIVELY correlated. For R large, Bourgain–Chang makes bounded-order correlations close to independent, but their sign is uncontrolled. No inequality Pr(none) >= Π(1 - Pr(A_q)) is available.

## (b) The barrier with integer-valued (genuine) laws: PROVED for k = 2, 4, 6, 8 by exact rational certificates
Proposition B1'. For k ∈ {2, 4, 6, 8}, N = 60 and μ = (k+1)/2 there are N exchangeable events, each of probability μ/N, every k of them independent (all joint probabilities of <= k events equal the product), such that Pr(no event occurs) = 0.
Construction: draw X from the law below, then let a uniformly random X-subset of the N events occur. Then Pr(A_{i1} ∩ ... ∩ A_{ij}) = E[(X)_j]/(N)_j = (μ/N)^j for j <= k, and Pr(none) = Pr(X = 0) = 0. Exact laws (verified in rational arithmetic: total mass 1 and E[(X)_j] = (N)_j (μ/N)^j for j = 1..k):
- k = 2, μ = 3/2: X = 1, 4, 5 with probabilities 817/960, 23/240, 17/320.
- k = 4, μ = 5/2: X = 1, 3, 4, 8, 9 with probabilities 737537/1548288, 34511/276480, 106793/276480, 639/71680, 4033/1105920.
- k = 6, μ = 7/2: X = 1, 3, 4, 7, 8, 13, 14 (rationals in the bundle source).
- k = 8, μ = 9/2: X = 1, 3, 4, 6, 7, 10, 11, 19, 20 (rationals in the bundle source).
The same holds at N = 120. At μ = k/2 the exact simplex reports infeasibility (CHECKED; no dual certificate written). The real-valued relaxation has threshold exactly ceil(k/2) for k <= 14 (Hankel conditions), consistent with the Charlier identity C_n(1; μ) = 1 - n/μ. General k: HYPOTHESIS, threshold k/2 + O(1).
Consequence (rigorous for k <= 8, conjectural beyond). Information of the form "every k of the class-B events are independent with the right marginals" cannot imply Pr(no class-B event) > 0 once their total mass exceeds (k+1)/2. Class-B mass ≍ ρ(1/ε0)·log log E -> ∞, while a fixed budget yields approximate independence only up to bounded order. So a fixed-budget proof for class B must use arithmetic structure beyond bounded-order correlations. By (a), the obvious such structure (positive correlation) is false.

## Settled status of the cluster lemma (end of G1 phase 4)
- Class A (rough 2-order has a prime factor >= p^{ε0}): roughness E^c with a fixed budget, via clique super-units (milestone 9; PROVED-sketch, with referee [agent]).
- Class B: OPEN. Two proved obstructions: no Fourier/inverse-theorem route (phase 4 m1, Proposition O1), and no bounded-order correlation route (B1'), with positive correlation false (a).
- Best fixed-budget pointwise roughness overall remains exp(c sqrt(log log n)) (prior report).
- Erdős #10: untouched by these results. This line produces roughness, never primes.

## Appendix: exact laws for k = 6, 8 (N = 60)
k=6, mu=7/2: {1: 264585645023/1164533760000, 3: 204804525751/912384000000, 4: 279856489913/671846400000, 7: 2213437949/17915904000, 8: 962028767/124416000000, 13: 3161109511/6718464000000, 14: 49655279/1779148800000}
k=8, mu=9/2: {1: 125055318159103/1260748800000000, 3: 53939988769811/249561088000000, 4: 13590288489943/41287680000000, 6: 787161490807/5734400000000, 7: 454344704491/2359296000000, 10: 1693621608377/92897280000000, 11: 1362680693903/183500800000000, 19: 1515735989/849346560000000, 20: 4480867571/1481768960000000}
