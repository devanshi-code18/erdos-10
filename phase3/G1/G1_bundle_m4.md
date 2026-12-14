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

## 5. Attempt at roughness (log n)^c: what works and what blocks it (detailed)
Setup tried: exponents a_i = β_i + M·j_i, M = lcm(1..Y) with Y = (1/3) log E (so M ≈ E^{1/3}), β uniform mod M (head), j uniform in [0, E/M) (tail). Head = all primes with d_p | M, avoided with probability >= (log E)^{-C0} by the report's complete-model bound (5), which is exactly realizable because all moduli divide M <= E^{1/3}. Tail = primes p in (Y, z], z = E^c, with t_p := d_p / gcd(d_p, M) > 1; conditional on β the event at p depends on j mod t_p only.
- PROVED (new, sparse dependency). Call tail primes p, p' dependent if gcd(t_p, t_p') > 1. Each common prime ℓ forces p, p' ≡ 1 mod Q_ℓ with Q_ℓ = ℓ^{v_ℓ(M)+1} > Y, so by Brun–Titchmarsh (Σ_{p<=z, p≡1 (Q)} 1/p << (1 + log log z)/φ(Q))
  W := Σ_{dependent p<p'} 1/(pp') << (log log z)^2 Σ_ℓ φ(Q_ℓ)^{-2} << (log log z)^2/(Y log Y) << (log log E)/log E.
  Fourier coefficients factor exactly over connected components of the dependency graph (CRT on coprime t's). In Brun's error sum, divisors containing a component of size >= 4 cost << (log z/log Y)·W^3 = o(log Y/log z), so only components of size <= 3 need multi-prime bounds. Those follow from fixed-size multi-prime estimates (report's two-prime bound; a three-prime analogue via Bourgain's arbitrary-modulus theorem with ε = 1/12) when every t_p >= p^{1/4}, with a fixed number R of tail draws.
- BLOCKER (T2 primes). Tail primes with small rough part t_p < p^{1/R} have conditional events nearly fixed by β: the R-fold coset sums take <= t_p^R values, so Pr(p | m | β) is 0 or >= t_p^{-R} >> 1/p. An adversarial n (CRT over all such p <= z, possible since their count up to x is x^{4/5+o(1)} and Σ log p <= L for z = L^c) makes every one of them "hit". Their unconditional reciprocal mass is small (count x^{4/5+o(1)}; primes with d_p < p^{1/2}/log p are O(x/log^3 x) since they divide Π_{d<=y}(2^d - 1)), but conditioning on the rare head event (probability (log E)^{-C0}) can concentrate on them; the union bound needs Σ_{T2, p>Y} 1/p << (log E)^{-C0-1}, which holds only above Y' = (log E)^{5(C0+2)}. Moving the head up to cover all orders <= Y' needs a head modulus lcm(1..Y') >> E, i.e. the report's Bazzi–Razborov transfer, and then the tail sum destroys the head's avoidance (it is not ≡ const mod the head primes unless the tail exponents lie in a progression of modulus >> E).
- Status: OPEN. The sparse-dependency lemma removes the multi-prime-uniformity obstacle of §2(b); the remaining obstacle is the interface between a realizable head (modulus <= E^{1-ε}) and primes whose 2-orders are almost entirely head-smooth. Even if completed, the result is roughness, not primes.

# G1: LHL_k, the minimal input for E_k(X) = o(X) at fixed k, and why it is not a single-modulus statement

(LHL_k) Σ_{s≠s' in S_k} [Σ_{m<=X} Λ(m)Λ(m+s-s') - 𝔖(s-s')X] = o(X·L^{2k}).
Equivalently ∫_minor |S_Λ(α)|^2 |F_k(α)|^2 dα = o(X L^{2k+1}/L^2·...) with F_k the Fourier transform of S_k. Gallagher's method proves it with error ε(k)·main, ε(k) -> 0 (refereed effective form: e^{-k/200}); A02 claim 8 shows standard inputs cannot give o(1) at fixed k.

Findings (CHECKED reasoning):
1. Where the mass sits. With U(α) = J^{-1} Σ_{j} e(2^j α) over the exponent window (J ≍ log X), arcs with |U| <= (log X)^{-a} are harmless (factor (log X)^{-2ah}); arcs with |U| >= 1 - η sit near dyadic rationals and small-denominator rationals and are handled by A02 (FIXED_MAJOR, REAL_ZERO_SIGN, apart from one possible real zero). The open part is the intermediate band B = {(log X)^{-a} < |U| < 1 - η}: frequencies whose binary digits in a window of length ≍ log X are moderately biased. meas(B) = exp(-(log X)^{1-2a+o(1)}) = X^{-o(1)}.
2. Not reducible to single moduli. B contains b/q with q | 2^d - 1 (periodic binary expansions), so "no bias of primes mod Mersenne-divisor moduli q <= X^θ" is NECESSARY for LHL_k. It is not SUFFICIENT: generic points of B have Dirichlet denominators near X^{1/2} and no small-order structure; since meas(B) = X^{-o(1)}, any sup-norm minor-arc bound must be essentially square-root (|S_Λ| <= X^{1/2+o(1)}) on most of B, which is unknown; power savings X^{1-δ} (Vinogradov) lose.
3. What it is. ∫_B |S_Λ|^2 = Σ_h 1̂_B(h)·Σ_m Λ(m)Λ(m+h): prime pair correlations twisted by a signed digital weight 1̂_B(h) supported on about X^θ shifts h ≡ 0 mod 2^{j0}. Averaged Hardy–Littlewood results with L^1 control (Mikawa; Matomäki–Radziwiłł–Tao, H >= X^{8/33+ε}) cannot exploit the signs; the trivial bound is N_B·X with N_B the number of digit patterns in B (>> 1). Mauduit–Rivat digit methods are linear in Λ (Σ Λ(n) f(n) for digital f), whereas this is bilinear (Λ⊗Λ along a digital difference weight): a "binary" problem of Goldbach type.
4. Verdict: DEAD END with current tools. The sharpest form of the F1 gap is a large-sieve inequality for primes on the digital moderate-deviation frequency set B, saving any o(1) over the equidistributed expectation. It contains Mersenne-modulus equidistribution as a special case.

# G1 milestone 2 revision (answers referee phase3-G1-m2) + Chen-type signed sieve test

## (1) Restated: the ℓ¹ lemma caps ℓ¹-remainder routes only. Added: a cap on coefficient-uniform bilinear (well-factorable) remainder routes.
Lemma WF (PROVED, elementary). Let A ⊂ [1,X] be finite, g(d) <= C/d any density, r_d = #{a in A: d|a} - |A|g(d). Fix D1, D2 and T >= 1. Let B_T = {a in A : τ(a) <= T and a has a divisor d1·d2 with d1 in (D1,2D1], d2 in (D2,2D2]}. Then there are α, β in {0,1}, supported on (D1,2D1] and (D2,2D2], with
  Σ_{d1,d2} α_{d1} β_{d2} r_{d1 d2} >= |B_T| - 2C·|A|·(|A|·T)/D2 ... (precisely >= |B_T| - C log(4)·|A|·#supp(β)/D2, #supp(β) <= |A|·T after discarding a with τ(a) > T).
Proof: α ≡ 1 on (D1,2D1]; β_{d2} = 1 iff d2 pairs with some d1 to divide some a in A with τ(a) <= T. Each a in B_T contributes >= 1 to Σαβ A_{d1d2}; the main-term part is <= |A| Σ_{d1} Σ_{d2 in supp β} C/(d1 d2) <= C log 4 · |A| #supp(β)/D2. ∎
Consequence. Iwaniec's well-factorable linear sieve (and Chen / HBR / Iwaniec–Laborde-type bilinear remainder inputs, which are bounds uniform in bounded coefficients) at a box with D2 >= |A|^2·T·(log X)^2 needs |B_T| = o(|A|/log z). For a cube, |A| ~ L^k/k! is polylog, so this asks that almost no cube element (with τ <= T) have a divisor in a dyadic box at scale >= (log X)^{2k+O(1)}. Under the random-integer model a proportion >> (log D)^{-0.086}(log log D)^{-3/2} (Ford) of integers have such divisors, which is >> 1/log z. So the required uniform remainder bound is not just unproven but heuristically FALSE on cubes beyond level |A|^{2+o(1)}. Status: coefficient-uniform signed-remainder sieves are capped at level (log X)^{O(k)} on cubes. A coefficient-SPECIFIC estimate for the actual β-sieve weights (Σ_{a in A} Σ_{d|a} λ_d) is not ruled out, but it is a statement about factorization patterns of individual cube elements and no method gives one.

## Chen-type signed sieve on C_k(n): P_2 or prime detection? DEAD END (reason)
- Chen's P_2 needs a lower-bound sieve on A at level about X^{1/2} (Bombieri–Vinogradov for {N-p}) plus an upper-bound sieve on a switched set at level about X^{1/2}; both remainders are coefficient-uniform. By Lemma WF and the ℓ¹ lemma, a polylog A has uniform level at most |A|^{2+o(1)}. With level D the β-sieve gives survivors free of primes < D^{1/2}, i.e. Ω(a) <= 2 log X/log D: for D = (log X)^{O(k)} that is P_r with r ≍ log X/log log X, far from P_2.
- Multiplicative structure of the cube: the only exact identity is gcd(n - 2^a, n - 2^b) | 2^{b-a} - 1 (Lean-verified in the prior report). It yields coprimality (pairwise coprime subfamilies), never a factorization or a divisor-distribution statement. Divisibility d | n - s for d with ord_d(2) > L sees the cube as |A| scattered residues mod d, with no equidistribution to exploit. So the multiplicative structure does not raise the level.
- P_2 for almost all n is already proved (A02, refereed). Pointwise P_2 in every cube remains out of reach for the same reason as primes: level.

## (2) Restated cluster statement (with the v = 0 slip fixed and a cleaner proof)
Lemma M (PROVED). For every t >= 7 and q = 2^t - 1, H = <2> <= (Z/q)^* has |H| = t, and v = 1 is a unit (full support), yet |Σ_{h in H} e(h/q)| >= t - 6. Proof: Re e(2^j/q) = cos(2π 2^j/q); for j <= t-3, 2^j/q <= 1/7, so 1 - cos <= 2π^2 4^j/q^2, summing to <= 2π^2·4^{t-2}/(3q^2)·4/3 < 2; the last two terms cost <= 4. ∎ (Checked numerically for t = 5, 7, 11, 13: max normalized |Ĥ| over full-support v is 0.54, 0.62, 0.73, 0.76.) For t prime every prime factor of q has 2-order exactly t, so all projections equal H.
So no Bourgain-type bound uniform in ω(q) holds when projections are only of size ~log p. Referee's point accepted: for projections >= p^ε, large same-order (or small-lcm) clusters among primes <= z would need Mersenne-type numbers with many prime factors below t^{1/ε}; their existence is OPEN. The sieve therefore needs a cluster-MASS estimate, which the new sparse-dependency lemma (milestone 3, §5) supplies for components of size >= 4 only if size-3 Fourier bounds and multi-prime upper bounds Pr(e|m) <= C^{ω(e)}/e are available. That multi-prime upper bound is the open core.

## (3) Restated transfer cap
The Luby–Velickovic bound caps only the generic route that uses bounded independence of size-m CNFs. It does not cap a transfer that exploits this CNF's structure or the modulus structure of the short-exponent law. Accepted.
