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
