# G1: the cube route to Erdős #10, the exact missing estimate (milestone 1)

Notation: L = floor(log2 n). S_k = {s >= 0 : s_2(s) <= k}. Cube C_k(n) = n - (S_k ∩ [0, n/2]), |C_k(n)| ~ L^k/k!. P = primes.

## 1. Target in cube form (equivalent statements, all from the refereed/proved base)
- (CPH_k) for all large n: C_k(n) ∩ P ≠ ∅.
- ⇔ E_h(X) << (log X)^A for some fixed h, A (amplification, Lean).
- ⇔ CPH with p >= c·n (comparable-prime criterion).
- Local part is solved: the finite congruence theorem gives, for every n, a sub-cube n - s0 - S_d with no local obstruction at any fixed finite set of primes, and the pointwise sieve gives remainders with no prime factor of 2-order <= exp(c sqrt(log log n)).
So the ENTIRE missing content is a global estimate:

**(ME) Missing estimate.** There are fixed k, c > 0 such that for every large n,
  Σ_{s in S_k, s <= n/2} 1_P(n - s) >= 1
(any lower bound >0; the expected value is ≍ S(n)·L^{k-1}).

Nothing weaker suffices pointwise, and the weakest averaged form that suffices is a polylog exceptional set. Any statement with x^{θ} or (log x)^{-A} relative error is too weak (A10 Y1(d), A02 claim 8).

## 2. Reach of each technique on cubes (quantified)
| technique | smallest family it detects primes in, pointwise | best Hamming radius for n - p (every n) | why it stops |
|---|---|---|---|
| Circle method / any Fourier weight on the cube (Bourgain prescribed bits, Mauduit–Rivat, Drmota–Mauduit–Rivat tilts) | size >= X^{1/2+o(1)} | >= L/4 for per-bit product weights (A04 R4); none below 0.110 L even with square-root minor arcs (A04 R5b) | Parseval: minor arcs cost sup|S_Λ|·||ŵ||_1 >= X^{1/2}·(L1 excess); cube has c = 0 |
| Maynard restricted digits | sets of dimension close to 1 (X^{1-c}) | no direct base-2 version; base 2^r digit sets give radius ≈ (1/2 - o(1))L | same L1 / Type II requirements |
| Short intervals + exceptional sets (Järviniemi) | intervals X^{0.45}, exceptions X^{0.18} | 0.258 L (RH: 0.2368 L); exact for block info (A04 R6) | block information robust at x^{0.18} |
| Sieve (Type I/II) on the cube | Type I level <= |A|^{1+o(1)} = (log X)^{O(k)} | roughness only (proved: exp(c sqrt(log log n))) | level below X^{1/2}; Type II with SW coefficients needs |A| >= X^{θ}; parity |
| Pair correlation / second moment (Gallagher) | — | density only: E_k << X e^{-k/200} | needs Hardy–Littlewood on average over the lacunary difference set S_k - S_k with constant exactly 1 |

## 3. Proved obstructions that pin (ME) down (labels)
- PROVED (A10 Y1): every property robust under deleting (log x)^{w(x)} primes, w → ∞, fails to imply (ME). All known prime-value theorems (PNT forms, BV/EH, short intervals, prime exponential sums, restricted digits, Friedlander–Iwaniec) are robust at a power scale.
- PROVED (A04 R5b, Parseval): Fourier detection on any weight supported on {s_2 <= cL}, c < 0.110, fails even assuming square-root cancellation on all minor arcs. Cubes are c = 0.
- PROVED here (trivial, for the record): for any finite A and D > 2|A|, Σ_{2|A|<d<=D} |#{a∈A: d|a} - |A|/d| >= |A|·(log(D/(2|A|)) - 1). Proof: if A_d = 0 the term is |A|/d; if A_d >= 1 it is >= 1 - |A|/d > |A|/d because d > 2|A|. Sum |A|/d over the range. So Type I level of distribution of a cube is at most (log X)^{k+o(1)}, and sieve methods cannot see prime factors beyond (log X)^{O(k)} in the cube.
- PROVED (A05 transference): it suffices to treat one cylinder per bit length with O(1) prescribed bits; it does not reduce the family size below polylog.

## 4. Conclusion of the route (status: DEAD END for a full proof with current inputs)
(ME) is a pointwise prime-detection statement in a family of size (log X)^{O(1)}. It is non-robust (sensitive to polylog deletions). No known theorem about prime VALUES in any natural family of size X^{o(1)} exists, conditional on GRH or not. The only non-robust prime facts known are algebraic (Bang–Zsigmondy primitive divisors, Aurifeuillian splits); they give prime DIVISORS of specified numbers, never prime values n - s, so they cannot feed (ME).

What a proof would have to contain: a new prime-detection principle that uses exact prime structure on the special differences s - s' (sums of ± powers of two), not counting statements. Concretely, the smallest new input that would already move the averaged problem is

**(LHL_k)** Σ_{s≠s' in S_k} w(s,s') [Σ_{m<=X} Λ(m)Λ(m+s-s') - 𝔖(s-s')X] = o(X·L^{2k}),
i.e. Hardy–Littlewood on average over a lacunary shift set of size polylog. It gives E_k(X) = o(X) at fixed k (new), but still not (ME). Known averaged Hardy–Littlewood needs shift sets of size >= X^{8/33+ε} (Matomäki–Radziwiłł–Tao).

## 5. Attempts recorded
- DEAD END: pointwise circle method on C_k(n) (Parseval, §3).
- DEAD END: Bourgain prescribed bits pushed to c → 1 (cylinder must stay >= X^{1/2}; even ideal c = 1/2 gives only ~L/4 radius).
- DEAD END: amplification from a power-saving exceptional set to polylog (A10 Y1(d)(ii): thinned prime sets with E_K >= x^θ).
- DEAD END: algebraic non-robust facts (primitive divisors) — produce divisors, not values.
- DEAD END: short-interval × sub-cube splitting — reduces to primes in a polylog subset of a short interval, the same problem.
- OPEN, possible modest partial result: pointwise roughness (log n)^c for cube elements (vs proved exp(c sqrt(log log n))) via Brun level D = L^{1-ε} with complete-orbit densities; obstacle: non-multiplicative local densities from shared factors of 2-orders. Not a step to primes.

## 6. Further techniques tried against (ME), all DEAD END (reason)
- Transference / relative Szemerédi (Green–Tao): works for dense subsets of a pseudorandom majorant, so it is robust under deleting o(|P|) primes; a polylog deletion kills (ME) (A10 Y1(b)). Also it detects fixed finite linear configurations, not a prime in a prescribed polylog set at a given n.
- Ergodic averages along primes (Bourgain, Wierdl): averaged in n; robust; at best density statements.
- Maynard–Tao multidimensional sieve, incl. "dense clusters of primes in subsets": gives many n with >= c log k primes among n - s_i, but only for a set of n of density about (log x)^{-k}·e^{-Ck}, never all n; weaker than Gallagher for this question.
- Bombieri asymptotic sieve / Friedlander–Iwaniec: need level about x or |A| >= x^{3/4}; cube level <= 2|A| (Type I lemma).
- Polynomial / Schinzel viewpoint: C_k(n) = n - (sums of k S-units, S = {2}). No prime-value result is known for any sumset of S-units of polylog size (k = 1 contains the Mersenne/Fermat-type problems).
- Special case barrier (PROVED, easy, already in the brief's barrier list): (ME) with budget k and the comparable-prime criterion give, for every large L, an L-bit prime with <= k + O(1) binary zeros (take n = 2^L - 1). Primes in any sparse (polynomial-growth) binary regular language are unknown in every instance.
# G1 milestone 2: how deep can a pointwise sieve go on the cube, and why GP bounds cannot give (ME)

L = log2 n, E ~ L the exponent range, cube C_k(n) = n - {sums of k powers 2^a, a < E}.

## 1. Sub-Korobov GP bounds + Type I cannot give (ME)
- PROVED (trivial). For any finite A and D > 2|A|: Σ_{2|A|<d<=D} |#{a in A: d|a} - |A|/d| >= |A|(log(D/2|A|) - 1). (Terms with A_d = 0 equal |A|/d; terms with A_d >= 1 are >= 1 - |A|/d > |A|/d.) So the level of distribution of C_k(n) is at most 2|C_k(n)| ~ 2L^k/k!, whatever exponential-sum bounds hold.
- Standard (beta-sieve, dimension 1): Type I level D yields survivors free of primes < D^{1/2-ε} only (f(s) > 0 iff s > 2). A prime needs z ~ n^{1/2}, i.e. level ~ n. Parity-breaking Type II input requires |A| >= n^θ.
- Consequence. Any sieve-based route reaches at most roughness (log n)^{O(k)} on cubes. G3's "level beyond (log n)^2" is NECESSARY for going past Korobov, never SUFFICIENT for (ME). CHECKED.
- Where GP bounds enter. Equidistribution of K-fold sums of {2^a : a < E} mod m: m <= E^{1-ε}: complete orbits, full-subgroup bounds (BGK, Bourgain) suffice; E < m < E^{2-ε}: Korobov's sqrt(m); E^2 <= m <= E^k: needs Bourgain-type short-GP bounds |Σ_{a<H} e(t 2^a/m)| <= H m^{-δ}, H >= m^ε (known for prime m with large order; arbitrary m open in the needed uniformity).

## 2. The actual bottleneck below level E: dependence, not exponential sums
Proved pointwise result (prior report): remainders free of every prime with 2-order <= exp(c sqrt(log log n)). Target: roughness (log n)^c (Brun at level E^{1-ε}). Findings:
- (a) CHECKED. Up to level E^{1-ε} every needed modulus has complete orbits, so no GP bound is needed. The local densities g(d) = Pr(d | m) are NOT multiplicative: primes whose 2-orders share a prime factor are dependent, and residues n mod p are arbitrary.
- (b) PROVED (Parseval). Multi-prime Fourier bounds uniform in the number of prime factors are false. If r large primes p_1..p_r all have 2-order exactly t, then H = <2> mod e (e = p_1...p_r) is cyclic of order t and every projection to a sub-product is still of order t. Parseval gives Σ_{v mod e} |Ĥ(v)|^2 = e/t, and the same identity on each proper divisor e' bounds the lower-support part by Σ_{e'|e, e'<e} e'/t; hence Σ_{supp v = e} |Ĥ(v)|^2 >= (e/t)(1 - Σ_{e'<e, e'|e} e'/e) and max_{supp v = e} |Ĥ(v)| >> t^{-1/2}. A bound e^{-δ} is therefore impossible once r·δ·log p > (1/2) log t. So Brun's error terms need a cluster-mass estimate, not pointwise bounds; Bourgain's arbitrary-modulus theorem needs large projections on divisors, which such clusters violate.
- (c) PROVED (cap on the prior report's transfer route). The report transfers the complete-model avoidance (a CNF with m = Z^{O(1)} clauses, error ε = (log Z)^{-C0}) to short exponents through bounded-degree marginals; moduli up to 2^{O(k)} must stay <= E. Bazzi–Razborov gives k = O(log^2(m/ε)) = O((log Z)^2), hence Z = exp(c sqrt(log E)) (the proved result). The Luby–Velickovic lower bound (log^{d-1} m · log(1/ε))-wise independence does not fool depth-d size-m circuits; d = 2, cited in Tal's AC0 Fourier paper) shows generic bounded independence can never do better than k >= log m · log(1/ε) ~ log Z · log log Z. So this route is capped at Z = exp(O(log log n / log log log n)) and can never reach (log n)^c. Reaching the cap would need an O(log m · log(1/ε)) DNF fooling bound (not known to me).
- (d) DEAD END (fixed budget). Brun's pure sieve truncated at T terms needs T ~ e·log(log z/log Y) -> ∞ prime factors jointly; Bourgain's δ degrades with the number of factors, forcing the budget K to grow. Fixed K fails.

## 3. Precise lemma that would give pointwise roughness (log n)^c (OPEN)
Cluster lemma. For y large, Y < p <= z = E^c, let H_e = <2^M> mod e with M = Π_{ℓ<=U} ℓ^{floor(log_ℓ z)} <= E^{1/2}, and R fixed. Then
  Σ_{e | P(Y,z), ω(e)>=2} | Pr(e | m) - Π_{p|e} Pr(p | m) | << (log Y)/(log z)^2,
uniformly in the head residues. Pairs (ω=2) follow from the report's two-prime bound when orders >= p^{1/10}; triples and higher clusters of primes sharing large order factors are the open part.

## 4. Status
Sieve line: the cube's natural sieve ceiling is roughness (log n)^{O(k)}; the proved exp(c sqrt(log log n)) sits below it because of dependence among primes with shared 2-order factors; the generic transfer is capped at exp(O(log log n/log log log n)). None of this reaches primes: (ME) remains a non-sieve, non-Fourier statement.
