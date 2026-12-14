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

# G1 milestone 5: the cluster lemma (multi-prime upper bounds), what is proved and the exact open core

Setting (from m3 §5): exponents a_i = β_i + M*·j_i; head residues β ~ the report's distorted law on (Z/M*)^{K+R}; tail j_i uniform on [0, J), J = E/M* >= E^{1/2}; for a tail prime p, t_p = d_p/gcd(d_p, M*) and g_p = 2^{M*} mod p has order t_p; m = n - Σ_i 2^{a_i}. All moduli used are <= J^{1/2}, so residues of j modulo them are uniform up to relative error O(J^{-1/2}).

## Lemma C1 (chain rule; PROVED)
Order the primes of a squarefree d as p_1 < ... < p_r and put r_k = t_{p_k}/gcd(t_{p_k}, lcm(t_{p_1},...,t_{p_{k-1}})). Conditional on j mod lcm(t_{p_1},...,t_{p_{k-1}}) (and on β), each draw g_{p_k}^{j_i} is uniform on a coset of the subgroup of order r_k. By the refereed subgroup atom lemma (R >= K_A draws), Pr(p_k | m | history) <= 1/p_k + C_A r_k^{-A}. Hence, if r_k >= p_k^{ε0/2} for all k and A >= 4/ε0,
  Pr(d | m) <= Π_k 2/p_k.
## Lemma C2 (asymptotic by conditioning; PROVED)
Fix for each p | d a prime ℓ_p | t_p with ℓ_p >= p^{ε0}. If the ℓ_p (p | d) are pairwise distinct, condition on j modulo the product of all the other prime-power parts; the ℓ_p-components of j are then independent and uniform (CRT), and BGK on subgroups of order ℓ_p >= p^{ε0} gives each conditional probability 1/p + O(p^{-δ(ε0)(R-2)}) uniformly. So Pr(d|m) = Π_{p|d}(1/p)(1 + O(Σ_{p|d} p^{1-δ(R-2)})), i.e. relative error O(Y^{-2}) for R large. No multi-prime exponential sum is needed. Shared ℓ between two primes: the report's two-prime bound gives the same conclusion (projections ℓ >= p^{ε0}).
## What remains (OPEN core, now precise)
Divisors d containing (a) three or more primes with the same large prime ℓ in their rough orders, or (b) a "covered" prime (r_k < p_k^{ε0/2}: its rough order almost divides the lcm of the rough orders of smaller primes in d). Their total sieve weight is small (clique weight Σ_ℓ (Σ_{ℓ|t_p} 1/p)^3 << (log log z)^3 Y^{-2ε0}; sparse dependency, m3 §5), but Brun needs, for these d, an upper bound Pr(d|m) <= C^{ω(d)} g(d). The only general way to get it is multi-prime equidistribution for the subgroup <2^{M*}> modulo a product of primes whose 2-orders have small lcm relative to the product. Lemma M (m4) shows equidistribution genuinely fails at Mersenne moduli 2^t - 1; whether such low-lcm clusters occur among primes <= z with enough weight is tied to the unknown count of small prime factors of 2^{L'} - 1. A crude bound that drops the offending primes loses their 1/p weights and diverges (the cliques {p <= z : ℓ | t_p} have about z/ℓ members).
## Status
Pointwise roughness (log n)^c on cubes is reduced to one explicit statement:
(CL) for some fixed ε0 > 0 and R, uniformly over head residues: Σ over divisors d <= J^{1/2} of P(Y, z) containing a size->=3 ℓ-clique or a covered prime of |Pr(d|m) - g(d)| is o(Π_{Y<p<=z}(1 - 1/p)).
Everything else in the argument (head via the distorted law and its pointwise density bound exp(O(Y^{3/4})), T2 primes via Brun–Titchmarsh mass bounds, independent and pairwise-dependent divisors via C1/C2 and the two-prime bound) is in place at the level of a detailed proof sketch, not yet written as a referee-ready proof. Label: HYPOTHESIS (CL) ⇒ PROVED-sketch roughness (log n)^c. Even with (CL) this is roughness, not primes.

# G1 milestone 6: fixes to referee phase3-G1-m3-m4, and Q2 (short GP sums mod qq')

## Fix (1): sharpened Lemma WF; cap now at level |A|^{1+o(1)} (heuristic)
Lemma WF' (PROVED). A finite, g(d) <= C/d, r_d = #{a in A: d | a} - |A| g(d). Let B be the set of a in A having a divisor d1 d2 with d1 in (D1, 2D1], d2 in (D2, 2D2]. For each a in B fix one such pair (d1(a), d2(a)). Put α ≡ 1 on (D1, 2D1] and β = 1 exactly on {d2(a) : a in B} (so #supp β <= |B|). Then
  Σ_{d1,d2} α_{d1} β_{d2} r_{d1 d2} >= |B| - |A|·Σ_{d1 in (D1,2D1]} Σ_{d2 in supp β} C/(d1 d2) >= |B|·(1 - 1.7·C·|A|/D2). ∎
So for D2 >= 3.4·C·|A| the coefficient-uniform remainder is >= |B|/2. Consequence (heuristically capped): a coefficient-uniform well-factorable remainder bound on a cube at level D = D1 D2 with D2 >= 3.4C|A| needs |B| = o(|A|/log z). Under the random-integer model (Ford's divisor-in-interval density, heuristic) |B| >> |A|(log D)^{-0.086}(log log D)^{-3/2} >> |A|/log z. Status: coefficient-uniform signed-remainder sieves on cubes are heuristically capped at level |A|^{1+o(1)} = (log X)^{k+o(1)}; the cap is proved for ℓ¹ remainders, heuristic for bilinear ones.

## Fix (4): LHL_k statement
Withdrawn as stated: plain Cauchy–Schwarz with LHL_k does not give E_k = o(X), since the average of 𝔖 over S_k - S_k exceeds 1 (k = 2, p = 3 gives 33/32). Correct form: LHL_k must be fed into the local-model-weighted second moment (A02 LOCAL_MODEL) together with almost-all lower bounds for the local model; the analytic input is then the one-sided Hardy–Littlewood bound with coefficient 1 against the actual lacunary difference weights (A02's formulation). The claim "Mersenne-modulus equidistribution is NECESSARY" is dropped. What stands: the open part is the intermediate band of moderately biased binary frequencies; it is a bilinear (Λ⊗Λ) digital twist; neither power-saving minor-arc bounds nor GRH-strength progression bounds suffice there (A02 claim 8's model keeps square-root exponential sums).

## Q2: |Σ_{a<H} e(t 2^a/q + t' 2^a/q')| <= H^{1-η}, q, q' <= A H primes, t, t' ≠ 0
Notation T = ord_q 2, T' = ord_{q'} 2.
- Lemma Q2-mixed (PROVED, given Bourgain's prime-modulus short-orbit theorem: for every ε > 0 there is δ > 0 such that for p prime, θ of order s >= p^ε and p^ε <= K <= s, max_{a≠0} |Σ_{k<K} e_p(a θ^k)| <= K p^{-δ}; complete subgroup sums by BGK). For every ε in (0, 1/4) there is η > 0: if T <= H^{1-2ε} and T' >= T·H^ε then |S| <= H^{1-η} for H large.
  Proof. Write a = r + kT (0 <= r < T, 0 <= k < K_r = ceil((H-r)/T) >= H^{2ε}). Then 2^a ≡ 2^r (mod q) and 2^a ≡ 2^r γ^k (mod q') with γ = 2^T, ord γ = s = T'/gcd(T,T') >= T'/T >= H^ε >= q'^{ε/2} (q' <= AH). So S = Σ_{r<T} e(t2^r/q) Σ_{k<K_r} e(t'2^r γ^k/q'). Split each inner sum into floor(K_r/s) complete periods (BGK: each <= s q'^{-δ}) and one incomplete piece of length < s (Bourgain if its length >= q'^{ε/2}, trivially < q'^{ε/2} otherwise). Hence |S| <= Σ_r (K_r q'^{-δ} + q'^{ε/2}) <= 2H q'^{-δ} + T q'^{ε/2} <= H^{1-η}, using q' >= T' >= H^ε and T q'^{ε/2} <= H^{1-2ε}(AH)^{ε/2}. ∎
  This covers the referee's uncovered middle range H^η <~ d <~ sqrt(AH)·H^{2η}·log H when the other order is >= H^{1-2η}, and every pair with one order <= H^{1-2ε} and the other a factor H^ε larger.
- Lemma Q2-complete (PROVED from the refereed two-prime subgroup bound). If lcm(T,T') <= H^{1-ε} and T >= q^{1/10}, T' >= q'^{1/10}: the summand has period lcm, so S = floor(H/lcm)·Σ_{x in <2> mod qq'} e(tx_q/q + t'x_{q'}/q') + (one partial period, trivially <= lcm <= H^{1-ε}); the complete sum is a subgroup sum in F_q × F_q' with both projections >= p^{1/10}, hence <= lcm·(qq')^{-η0}. So |S| <= H (qq')^{-η0} + H^{1-ε}.
- Case analysis (PROVED reduction). With g = gcd(T,T'), τ = T/g, τ' = T'/g: if min(T,T') <= H^{1-2ε} and the other relative part (τ' or τ) is >= H^ε, Lemma Q2-mixed applies (it only needs ord γ = τ' >= H^ε); if lcm <= H^{1-ε}, Lemma Q2-complete applies; if T <= H^{1-2ε} and τ' < H^ε then lcm = Tτ' < H^{1-ε}. Hence Q2 is reduced EXACTLY to the core case: both orders > H^{1-2ε} and lcm(T,T') > H^{1-ε}.
- Core case (both orders > H^{1-2ε}, lcm > H^{1-ε}): OPEN. Here the inner orbit has length K <= H^{2ε}, too short. CHECKED: completing the sum (Fourier in the exponent, Gauss sums over <2> mod q, q') gives exactly |S| <~ sqrt(qq') log H ≍ A H log H, i.e. Korobov, trivial at this scale. The Hölder/shift (Korobov–Vinogradov) trick reduces Q2 to equidistribution of k-fold sums of a shorter orbit {2^b : b < H^{1/k+}} mod qq', the same problem one level down. What is needed is a sum-product short-orbit estimate modulo a product of two primes ~H with orbit length ~(qq')^{1/2}. Candidate input: Bourgain's arbitrary-modulus results (multilinear sums / short orbits in Z_N with non-concentration on divisors); the orbit pieces {2^b : b < H'} satisfy the non-concentration hypotheses (at most H'/T + 1 elements per residue class mod q). I could not verify the exact hypotheses of the arbitrary-modulus short-orbit statement from the source in this session, so this case stays OPEN (HYPOTHESIS: the arbitrary-modulus analogue of Bourgain's short-orbit theorem for N = qq').

## Multi-prime upper bound (main target): status unchanged, OPEN
Fourier reduces Pr(e | m) <= e^{-1} Σ_{f | e} Φ(f), Φ(f) = Σ_{supp v = f} |Ĥ_f(v)|^R, and Φ(f) <= max_{supp v=f}|Ĥ_f(v)|^{R-2}·f/|H_f|. The bound Pr(e|m) <= C^{ω(e)}/e follows if max_{supp v = f}|Ĥ_f(v)| <= (C|H_f|/f)^{1/(R-2)} for every f | e, i.e. a Bourgain-type bound for <2^{M*}> modulo products of tail primes whose strength is tied to |H_f|/f. Lemma M shows such bounds fail at projections ~log p; at projections >= p^{ε0} it is open. Also required (referee): lcm(t_p : p | e) <= (E/M*)^{1-ε} for completeness of the tail law.

# G1 milestone 7: Q2 is PROVED (Bourgain–Chang), and the cluster lemma reduced to bounded vs unbounded cliques

Sources: Bourgain–Chang, C. R. Acad. Sci. Paris 339 (2004), Thm 2.5 (announcement), and (authors' preprint, fetched via proxy) J. Bourgain, M.-C. Chang, "Exponential sum estimates over subgroups and almost subgroups of Z_q^*, where q is composite with few prime factors", GAFA 16 (2006) 327–366; preprint https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf. Numbering below is the preprint's.
- Def. q = Π p_α^{ν_α} has few prime factors if Σ ν_α < C0.
- Corollary 4.5. q with few prime factors, θ ∈ Z_q^* with ord_p(θ) > q^δ for all p | q. Then for t > q^δ: max_{ξ ∈ Z_q^*} |Σ_{s=1}^t e_q(ξ θ^s)| < t^{1-ε}, ε = ε(δ, C0) > 0.
- Theorem 4.7. q with few prime factors, H < Z_q^*, |H| = q^δ: max_{ξ ∈ Z_q^*} |Σ_{x∈H} e_q(ξx)| < q^{-ε}|H|, ε = ε(δ, C0).
- Remark 4.6 shows the per-prime order hypothesis (4.18) is necessary for incomplete sums (q = p^2, θ = 1 + p).

## Q2: PROVED
Theorem Q2. For every η > 0 there is ε = ε(η) > 0 such that for H large, primes q ≠ q' <= A·H with ord_q 2, ord_{q'} 2 >= H^η, and t ≢ 0 (mod q), t' ≢ 0 (mod q'):
  |Σ_{a<H} e(t 2^a/q + t' 2^a/q')| <= H^{1-ε}.
Proof. Put N = qq' (Σν = 2 < C0 = 3) and ξ = t q' + t' q; ξ ≢ 0 mod q and mod q', so ξ ∈ Z_N^*, and the sum equals Σ_{a<H} e_N(ξ 2^a). Take δ = η/3. Then ord_p(2) >= H^η > (AH)^{2δ} >= N^δ for p ∈ {q, q'} and H large, and t = H > N^δ. Corollary 4.5 with θ = 2 gives |Σ_{s=1}^{H} e_N(ξ 2^s)| < H^{1-ε}; the a = 0 term changes the sum by 1. ∎
Remarks. (i) This covers G3's core case (both orders >= H^{1-2η}) and the referee's middle range (H^η <~ d <~ sqrt(AH)H^{2η}log H) at once; my case analysis of milestone 6 is no longer needed. (ii) The same Corollary with one prime (C0 = 1) is the prime short-orbit input used in Lemma Q2-mixed, which is now citation-backed too. (iii) ε(η) is ineffective-in-practice small; Q2 gives SOME power saving, not saving η. If G3's application needs a saving tied to η, that part is not supplied. (iv) Orders below H^η are genuinely excluded. Two-prime witnesses (referee, unconditional): q = 3, q' = 7 gives |S|/H -> 0.236; q = 3, q' = 5 gives |S|/H -> 0.5 (periodic sums with tiny period). Lemma M is the one-prime analogue (q = 2^T - 1).

## Cluster lemma CL (projections >= p^{ε0}): bounded cliques PROVED-sketch, unbounded cliques OPEN with exact obstruction
Use ℓ_p := largest prime factor of t_p, assumed >= p^{ε0} (primes with P^+(t_p) < p^{ε0} have small reciprocal mass by Brun–Titchmarsh/smooth-number counts). Factorization over cliques holds by DOWNWARD INDUCTION on ℓ (referee fix; plain "independent by CRT" is false as stated). Since ℓ_p = P^+(t_p), the largest clique prime ℓ_max met by d divides no t_{p'} for p' in a smaller clique. Conditional on every component of j except the ℓ_max-component, the events of K_{ℓ_max} depend only on that component, which is uniform and independent of the conditioning (CRT, complete moduli). Factor it out and repeat with the next largest ℓ.
- Bounded cliques (size s <= s0): inside a clique e the conditional law is the R-fold sum of cosets of a cyclic group of order ℓ embedded diagonally in Π_{p|e} F_p^*, with |H| = ℓ >= e^{ε0/s}. Theorem 4.7 / Theorem 4.1 of Bourgain–Chang with C0 = s0, δ = ε0/s0 give Fourier decay e^{-ε}, hence Pr(e | m | rest) = Π_{p|e}(1/p)(1 + O(e^{1-εR})) for R >= R(s0, ε0). Status: PROVED-sketch (composition with Brun not yet written in referee form).
- Unbounded cliques: OPEN. Precise obstruction:
  (a) Uniformity in s fails in principle. Every clique prime is ≡ 1 mod ℓ, hence > ℓ, so e > ℓ^s. The R-fold sums take <= ℓ^R values in Z/e, so for s >= R, Pr(e | m | rest) is either 0 or >= ℓ^{-R} > 1/e·ℓ^{s-R}. An adversarial n can be CRT-arranged to make such cliques "hit" (cluster primes are <= z = L^c, so many fit inside n's L bits).
  (b) Bourgain–Chang's ε depends on C0 = number of prime factors, so it gives nothing uniform in s.
  (c) What Brun needs is the factorial moment E[binom(N_ℓ(m), s)], N_ℓ(m) = #{p in K_ℓ, p <= z : p | m}, to be about (E N_ℓ)^s/s! for s up to log D/log Y (unbounded). Every bound from bounded-order information plus N_ℓ <= log m/log ℓ loses (L/log Y)^{s - s0}, which is exp((log E)^2/log log E) at s ~ log D/log Y. Bonferroni truncation needs order T ~ e·log(log z/log Y) -> ∞ with fixed budget K, which bounded-C0 results cannot supply.
  (d) The weight of size->=s cliques is tiny, Σ_ℓ (Σ_{K_ℓ} 1/p)^s << (log log z)^s Y^{-ε0(s-1)}, but no available bound on Pr(d|m) for such d keeps their 1/p weights.
So CL holds for cliques of bounded size and is OPEN exactly at "factorial moments of clique-prime divisor counts of unbounded order with a fixed number of draws". Since adversarial hits of large cliques create POSITIVE correlation among bad events (which helps avoidance), a non-Brun lower-bound argument exploiting positive correlation (Janson/FKG-type) is the natural next try; none is available for these non-monotone events.

# G1 milestone 8: a cluster bound uniform in the number of primes (Gauss sums), and the residual obstruction

Setting as in milestone 5/7: conditional on head residues β, m = n - Σ_{i<=R} c_i g^{j_i} with c_i = 2^{β_i} units, g = 2^{M*}, j_i uniform; for squarefree f <= D <= J^{1/2} the residues g^{j_i} mod f are uniform on G'_f = <g> mod f, |G'_f| = lcm(t_p : p | f).

Lemma G (PROVED). For squarefree f,
  Pr(f | m | β) = 1/f + θ·(1/f)·Σ_{1<f'|f} φ(f')·(sqrt(f')/|G'_{f'}|)^R,  |θ| <= 1.
In particular, if lcm(t_p : p ∈ S) >= (Π_{p∈S} p)^{1/2+κ} for every nonempty S ⊂ {p | f} and Rκ >= 2, then
  Pr(f | m | β) = (1/f)·(1 + O(Σ_{1<f'|f} f'^{1-Rκ})) and Pr(f|m|β) <= 2^{ω(f)}/f,
UNIFORMLY in ω(f).
Proof. Fourier on Z/f: Pr = f^{-1} Σ_v e(-vn/f) Π_i Ĝ'(v c_i). Hölder over i, plus v ↦ v c_i permuting each support class, gives |Pr - 1/f| <= f^{-1} Σ_{v≠0} |Ĝ'_f(v)|^R. Group v by support f' | f; on it Ĝ'_f(v) = Ĝ'_{f'}(v'), v' a unit mod f'. Gauss-sum bound for subgroups modulo a squarefree f': expand 1_G in the φ(f')/|G| characters trivial on G; each Gauss sum has |τ(χ)| = Π_{p: χ_p ≠ 1} sqrt(p) <= sqrt(f'). Hence |Σ_{x∈G} e(v'x/f')| <= sqrt(f') and |Ĝ'_{f'}(v')| <= sqrt(f')/|G'_{f'}|. ∎
Scope. Lemma G needs no sum-product input and no bound on the number of prime factors. It covers every configuration whose rough 2-orders have lcm at least (product)^{1/2+κ} on all sub-products. Single primes (BGK) and bounded clusters (Bourgain–Chang, C0 bounded) cover the rest at bounded size.

Residual obstruction (OPEN, now sharper). Brun still needs control of divisors d containing an UNBOUNDED "Gauss-bad" configuration: a set S of tail primes with lcm(t_p : p ∈ S) < (Π_S p)^{1/2+κ}. That happens if (i) many primes in d have small rough order (t_p < p^{1/2+κ}), or (ii) many share large common order factors (cliques with common factor >= p^{κ}).
- (ii): weight << ((log log z)^2 Y^{-κ})^{s-1} for size s; tiny.
- (i): unconditionally the primes with ord_p(2) < p^{1/2+κ} may have positive relative density (Erdős–Murty only give ord_p(2) > p^{1/2+o(1)} for almost all p; Baker–Harman's ord_p(2) >= p^{0.677} holds for a positive proportion only). Under GRH (reported as a theorem; not verified by me), Kummer–Chebotarev counting makes the index >= p^{1/2-κ} primes a set of tiny reciprocal mass, so (i) also has tiny weight.
- In both cases the final step needs, for d containing a Gauss-bad configuration of size > s0, a bound Pr(d|m) <~ C^{ω(d)} g(d). The only crude bounds available lose a factor ω(m) <= L/log Y per extra prime (factorial moments of unbounded order), which overwhelms the tiny weights. A bootstrap would close this if the Gauss-bad primes could be split off as a "head" event of bounded complexity.
Status: CL is PROVED for Gauss-good configurations of any size (Lemma G) and for bounded configurations (Bourgain–Chang). It is OPEN only for unbounded Gauss-bad configurations, whose sieve weight is tiny (under GRH, also for type (i)) but which no available bound controls.

# G1 milestone 9: CL via clique super-units (replaces the Janson/FKG idea); one residual class

Setting as before (tail law given head residues β; j uniform; complete orbits for moduli <= J^{1/2}). For a tail prime p let ℓ_p = P^+(t_p). Class A: ℓ_p >= p^{ε0}. Class B: ℓ_p < p^{ε0}. Cliques K_ℓ = {p in class A : ℓ_p = ℓ}. A clique prime satisfies ℓ < p <= ℓ^{1/ε0}.

## Construction (sieve over units instead of primes)
- Super-units: for ℓ <= z_ℓ := D^{1/s}, the event B_ℓ = ∪_{p ∈ K_ℓ} {p | m}.
- Prime units: each class-A prime p with ℓ_p > z_ℓ, the event {p | m}.
- Brun's fundamental lemma over units, level D measured by unit size (ℓ for a super-unit, p for a prime unit). Unit densities: Σ_{w < unit <= w'} g ≈ log(log w'/log w), dimension ~1.
- Completeness: a product of r super-units with ≤ k+1 primes taken from each clique involves primes of total size ≤ (Π ℓ_i)^{(k+1)/ε0} <= D^{(k+1)/ε0}. So D = J^{ε0/(2(k+1))} keeps every needed modulus complete.

## Key facts (PROVED, sketch level)
1. Clique events factor by downward induction on ℓ: ℓ_p = P^+(t_p), so the ℓ-component of the largest clique in d appears in no smaller clique's t's; condition on all other components, factor that clique out, and repeat. Within a clique the conditional law is the R-fold sum of cosets of a diagonal cyclic group of order ℓ >= p^{ε0}.
2. Bounded within-clique correlations: for S ⊂ K_ℓ with |S| <= k+1, Pr(∩_{p∈S}{p|m} | others) = Π_{p∈S}(1/p)·(1 + O((ΠS)^{-ε'R})) uniformly in the others. Source: Bourgain–Chang Thm 4.1/4.7 with C0 = k+1 bounded.
3. Bonferroni of fixed order k INSIDE each clique: Pr(B_ℓ | others) = Pr(B_ℓ) + O(μ_ℓ^{k+1}/(k+1)!) + O(μ_ℓ·err) uniformly in the others, where μ_ℓ = Σ_{p∈K_ℓ} 1/p << (log log z)/ℓ. So remainders over super-unit products have relative error Σ_{ℓ|d} μ_ℓ^k, and Brun's error is << V^{-1} Σ_ℓ μ_ℓ^{k+1} << V^{-1}(log log z)^{k+1} Y^{-ε0 k}. This is o(V) (V ≍ log Y/log z) once k > 2/ε0 + 1, a FIXED k. A first-order (pair-only) version fails: relative error μ_ℓ is not << V^2.
4. Prime units: two prime units in the same large clique are both > z_ℓ = D^{1/s}, so a unit product d <= D contains at most s of them. Bounded size, so fact 2 applies with C0 <= s.
5. Mixed products factor through fact 1 (the same downward induction, prime units included as singleton cliques).
Net: the sieve over units reaches roughness z = D^{1/s} = E^{c(ε0,k,s)} for the class-A primes with a FIXED number R of tail draws. No moments of unbounded order are needed; the unbounded-clique obstruction of milestone 7 disappears.

## Residual gap (OPEN): class B, primes whose rough 2-order is p^{ε0}-smooth
Their reciprocal mass in (Y, z] is about ρ(1/ε0)·log(log z/log Y), with ρ Dickman's function. That is small for each fixed ε0 but grows like log log E, so a union bound fails as E -> ∞. They cannot be super-units: their cliques contain primes up to z, not up to ℓ^{1/ε0}, so completeness fails for unbounded unit products. As prime units they can form unbounded dependent clusters through shared small factors in (T, p^{ε0}). Lemma G (Gauss) handles their large-lcm configurations uniformly; heavily overlapping ones remain.
Two weaker conclusions are immediate:
- (a) With ε0 -> 0 so slowly that ρ(1/ε0) log log E <= 1/4, the argument gives roughness E^{c} with a budget K + R(ε0) growing like an inverse-BGK function of log log log log n (unbounded, absurdly slow).
- (b) With fixed budget it gives roughness only (log log n)^{C(ε0)}, weaker than the proved exp(c sqrt(log log n)).
So the pointwise roughness (log n)^c with FIXED budget is now reduced to one class: primes p <= (log n)^c with p^{ε0}-smooth rough 2-order. Labels: facts 1-5 PROVED at sketch level (referee-ready write-up not done); residual OPEN.

# G1 milestone 10: class B (rough 2-order p^{ε0}-smooth), test of routes (a), (b), (c)

Class-B mass: M_B = Σ_{p in (Y,z], class B} 1/p ≍ ρ(1/ε0)·log(log z/log Y). Class B is essentially {p : P^+(p-1) < p^{ε0}}; its density among primes is <~ ρ(1/ε0) (shifted-prime smoothness, upper bound via Brun–Titchmarsh). With z = E^c and Y ≍ log E, M_B grows like ρ(1/ε0)·log log E.

(c) Two-stage sieve (class A by units, then a union bound for class B over the survivors). DOES NOT CLOSE. Over the survivors, class-B divisibility is still about independent of class-A roughness, so the union-bound loss is V_A·M_B·(1+o(1)). This closes iff M_B <= 1/2, i.e. log z <= log Y·exp(1/(2ρ(1/ε0))). With a fixed budget that yields roughness z = (log log n)^{C(ε0)}, C(ε0) = exp(1/(2ρ(1/ε0))) / O(1), which is astronomically large but fixed. That never beats the proved exp(c sqrt(log log n)) asymptotically. Replacing the union bound by a truncated Brun sieve over class B needs order T ~ e·M_B -> ∞ correlations among class-B primes. Big same-rough-order clusters among them are Gauss-bad (Lemma G degenerates: lcm = t only), and Bourgain–Chang's ε depends on C0 = T. So the budget must grow with T.

(a) Letting ε0 shrink with scale. DOES NOT CLOSE with a fixed budget. Each sieved prime needs Fourier error p^{-δ(ε0)R} with δ(ε0)·R >= 2, so R >= 2/δ(ε0). Keeping M_B <= 1/2 forces ρ(1/ε0) <= 1/(2 log log E), i.e. 1/ε0 ≍ log log log E/log log log log E. So R -> ∞, extremely slowly (inverse of the sum-product exponent at that ε0). Tracking ε(δ, C0) explicitly cannot help: every known δ ↦ ε is at least exponentially small in 1/δ. Conclusion: roughness E^c with a budget growing like an inverse sum-product function of log log log log n.

(b) Treating class B in the complete model (head). DOES NOT CLOSE. The head modulus must stay <= E^{1/2}, so it can contain only primes up to W ≍ log E (with bounded powers). Class-B primes have rough-order prime factors anywhere in (T, p^{ε0}) with p^{ε0} up to E^{cε0} >> log E. Only the subset with (log E)-smooth rough order fits, and that subset has density ρ(c log E/log log E), which is negligible. The bulk does not.

Verdict: none of (a), (b), (c) closes with a fixed budget. The obstruction is structural: a fixed number of draws gives each prime a usable random component only of size >= p^{ε*} (ε* fixed by sum-product), and primes with no such single component carry mass ~ρ(1/ε*)·log log E, unbounded. Closing class B needs one of:
- (i) decoupling for primes whose randomness is spread over many medium components, uniformly in the cluster size (the factorial-moment problem for Gauss-bad configurations); or
- (ii) a sum-product bound for subgroups of size p^{δ} with ε(δ) not decaying as δ -> 0 at the needed rate, which is false in general.
Status: OPEN; honest best fixed-budget pointwise roughness from this line remains the prior report's exp(c sqrt(log log n)), with the class-A part now at E^c.
