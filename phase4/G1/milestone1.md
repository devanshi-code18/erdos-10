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
