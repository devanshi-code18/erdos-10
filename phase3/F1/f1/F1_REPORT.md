# Erdős #10, phase 3, F1 (core gap at fixed k): report v4

v2 applied the referee fixes from phase3-F1-m1. v3 added Theorem 4 (explicit densities using GRH) and the two-code checks. v4 fixes T2: the model now uses Q_c ≈ √X·e^{−cL^{1−1/k}}, (ii) and (iii) are proved by the large sieve for any 4Q² ≤ X, and the smaller Q = X^{1/4−δ} is kept only for T3 and T4. Cor 4a now reads M ≤ 480.

Labels: PROVED (hand proof; needs referee), CHECKED, HYPOTHESIS, DEAD END. RH/GRH: the coordinator reports that both are proved (Alpöge, Lean, Nov 2026). I verified only the Lean FRO page for RH. Every use of GRH below is marked.

## Notation
- Odd target n ∈ (X, 2X]. L = ⌊log₂(X/(4k))⌋. Shifts s(a) = Σ_{i≤k} 2^{a_i}, with a ∈ [1,L]^k ordered and repeats allowed. N = L^k.
- An odd n is p + (≤ k powers) with p odd iff n − p is even of binary weight ≤ k, iff n − p = s(a) for some a in a range like this. The prime 2 and prime powers affect O(L^k) and O(√X L^{k+1}) targets.
- R(n) = Σ_a Λ(n − s(a)). P_z = ∏_{3≤p≤z} p. Λ_z(m) = 2(P_z/φ(P_z))·1[(m, 2P_z) = 1]. R_z(n) = Σ_a Λ_z(n − s(a)).
- Profinite local density: D_z(r) = E_{a∈Ẑ^k}[(P_z/φ(P_z))·1[(r − s(a), P_z) = 1]], with r ∈ Ẑ uniform.
- U(α) = Σ_{a=1}^L e(2^a α). G(α) = Σ_a e(−s(a)α), so G = Ū^k exactly. H(η) = {α : |G(α)| ≥ ηN} = {|U| ≥ η^{1/k}L}.
- Singular series: 𝔖(h) = 2C₂ Σ_{q|h, q odd squarefree} g(q), with g(q) = ∏_{p|q} 1/(p−2). Also 𝔖_z(h) = 2C₂^{(z)} Σ_{q|h, P⁺(q)≤z} g(q).

## Lemma 1 (collision bound) — PROVED
For odd squarefree q ≥ 3 and s = s(a), s' = s(a') independent and uniform: P(q | s − s') ≤ C_k·min(L, log₂ q)^{−k}.

*Proof.* Put B = ⌊log₂(q/(2k))⌋ and cut [1, L] into blocks of length between B/2 and B. Convexity (Hölder) of t ↦ |φ(t)|^{2k} bounds (1/q)Σ_t|φ(t)|^{2k} by the block average of the same quantity. Inside a block, divide out the leading power of 2 (q is odd). The two k-term sums are then < q/2, so congruence means equality. Equality has probability ≤ C_k/ℓ^k for block length ℓ, since a given sum has O_k(1) ordered representations. If L < B, use the single block [1, L]. ∎

The same bound holds in the profinite limit, uniformly in L.

Consequences, for k ≥ 2:
- E𝔖(s − s') = O(1).
- The tail τ_k(z) := Σ_{P⁺(q)>z} g(q)·min(L, log q)^{−k} + O(1/z) tends to 0 as z → ∞, uniformly in L. This uses Σ_{q≤Y} g(q) = c·log Y + O(1) and the convergence of Σ g(q)(log q)^{−k}.

## Theorem 1 (under uniform Hardy–Littlewood, local data decides the density) — PROVED
Hypothesis UHL⁺ (only this averaged, one-sided form is used): for k-shifts,
Σ_{s≠s'} Σ_{m∈I} Λ(m)Λ(m + s − s') ≤ (1 + o(1))·X·Σ_{s≠s'} 𝔖(s − s'), with I the relevant intervals of length X.
This follows from the usual uniform HL with error o(X) for 0 < |h| ≤ X.

Fix k ≥ 2. Write F_k^{odd}(X) for the odd n ∈ (X, 2X] that are not p + (≤ k powers).
- (a) Unconditional: lower density of F_k^{odd} ≥ π_cov(k) := sup_y P(D_y = 0). This is the measure of n killed by a finite covering, i.e. every n − s has a prime factor ≤ y.
- (b) Under UHL⁺: upper density of F_k^{odd} ≤ P(D_∞ = 0). Here D_∞ = lim D_z exists a.s. and in L².
- (c) P(D_∞^{(k+1)} = 0) ≤ P(D_∞^{(k)} = 0), and π_cov(k) ≤ P(D_∞^{(k)} = 0).
- (d) For total budget k ≥ 3 (all n), the density of failures is at most ½[P(D_∞^{(k)} = 0) + P(D_∞^{(k−1)} = 0)] under UHL⁺. Even n reduce to n − 1 with budget k − 1.

*Proof.*

Step 1, variance. Σ_n(R − R_z)² = Σ_{a,a'}(A − 2B + C), where:
- A = Σ Λ(n−s)Λ(n−s') ≤ (𝔖(h) + o(1))X for h = s − s' ≠ 0, by UHL⁺ on average.
- B = Σ Λ(n−s)Λ_z(n−s') = X·𝔖_z(h) + o(X), by Siegel–Walfisz mod P_z. The count is ∏_p(p − ν_p(h)) reduced classes.
- C = X·𝔖_z(h) + O(P_z²).
- The diagonal s = s' has O_k(N) pairs, each O(X log X).

So Σ(R − R_z)² ≤ X·Σ_{a,a'}(𝔖 − 𝔖_z)(s − s') + O(NX log X) + o(XN²). Also |𝔖 − 𝔖_z|(h) ≤ O(1/z)𝔖(h) + 2C₂Σ_{q|h, P⁺(q)>z} g(q). Lemma 1 then gives Var_z ≤ XN²(τ_k(z) + o(1)), using N ≫ log X for k ≥ 2.

Step 2, Chebyshev. #{R(n) = 0} ≤ #{R_z(n) < 2εN} + Var_z/(ε²N²). Also R_z(n)/(2N) − D_z(n mod P_z) = O(kT_z/L) → 0, and n is equidistributed mod P_z. Hence
limsup |F_k^{odd}|/(X/2) ≤ P(D_z < 3ε) + 2τ_k(z)/ε².

Step 3, martingale. For each fixed a, averaging the factor at a new prime p over r mod p gives 1, independently over p (CRT). So E[D_{z'} | r mod P_z] = D_z. Also E D_z² = ½E𝔖_z(s − s') = O(1) by Lemma 1. So D_z → D_∞ a.s. and in L². Let z → ∞, then ε → 0.

(a): if D_y(r) = 0, every exactly-k sum is ≡ n mod some p ≤ y. Sums of j < k powers are ≡ exactly-k sums mod P_y, because 2^c ≡ 2·2^{c+T−1}. So every remainder of n ≡ r has a factor ≤ y and exceeds y.

(c): D_z^{(k+1)}(r) = E_c D_z^{(k)}(r − 2^c) exactly, and this passes to the limit in L¹. If the left side is 0, then D^{(k)}(r − 2^c) = 0 for almost every c. Average over r. ∎

**What this does and does not give.** Under HL, P(D_∞^{(k)} = 0) = 0 ⇒ density 1 at budget k. Only this direction is proved (referee). The converse fails to follow because density 1 only forces π_cov(k) = 0. Since π_cov(k) ≤ P(D_∞^{(k)} = 0):
- density 1 at total budget 3 needs, in particular, *no finite covering for two powers*. That is open; A06 checked it only through 37.
- density 1 at budget 4 needs no finite covering for three powers, which is uniform congruence avoidance with K = 3. That is proved only through 10⁴ and for prime-power orders.

So no explicit small-budget conditional theorem is available without the explicit uniform congruence lemma. The same lemma is equivalent to "positive density in every residue class with explicit k": a class r mod M is hit only if some s makes r − s coprime to M.

DEAD END noted. A short-window trick (exponents x + b_i with b_i < w and K·2^w < p) makes sums injective mod sparse primes. It gives hit probability (log p)^{−K}. The union over ~d primes of order d needs d^{−2−ε}, so explicit K still needs BGK-strength bounds for p ≥ d⁴.

## Theorem 2 (the exact Fourier criterion and the critical cancellation scale) — PROVED
Bound (referee: ≤, not =). Take t = (Λ − Λ_z)·1_{I'} with I' = [3X/4, 2X], which contains every n − s(a) for n ∈ (X,2X]. Let T = S − S_z be its exponential sum. Then
Var_z = Σ_{n∈(X,2X]}(R − R_z)² ≤ ∫₀¹|T|²|G|² = N²∫₀¹ 2η·μ_T(H(η)) dη, where μ_T(E) = ∫_E |T|².
This is the layer-cake formula with |G|² = N²η² and Parseval.

Lemma 2 (level sets) — PROVED: meas{|U| ≥ λL} ≤ 4·exp(−λ²L/(4π²)) for all λ.
*Proof.* Write α = Σ_i d_i 2^{−i} with iid bits d_i. Changing d_i moves e(2^jα) for j < i by ≤ 2π·2^{−(i−j)}, so the total change is ≤ 2π. Also E U = 0. Apply McDiarmid to Re U and Im U at level λL/√2. ∎
Hence meas H(η) ≤ 4·exp(−η^{2/k}L/(4π²)).

**Models (v4, referee fix).** For any Q with 4Q² ≤ X put Λ_Q(m) := 2·1[m odd]·Σ_{q≤Q, q odd} μ(q)c_q(m)/φ(q) and S_Q(α) := Σ_{m∈I'} Λ_Q(m)e(mα) (all arcs, no localisation). Λ_z is the same sum over q | P_z, which equals 2(P_z/φ(P_z))·1[(m,2P_z)=1]. Theorem 2 uses Q close to √X:
Q_c := √X·exp(−(c/2)·L^{1−1/k}).
With this choice the main terms X/φ(q₀) of the missing denominators q₀ > Q_c are ≤ √X·exp((c/2)L^{1−1/k})·O(log log X), inside the allowance in (i) below, so (i) is not vacuous. Heuristically (Λ − Λ_Q behaving like noise) it is the expected size. Theorems 3 and 4 keep Q = X^{1/4−δ}. (In v3 the single choice Q = X^{1/4−δ} made 2(a) vacuous and 2(b) trivial; referee.)

**Lemma 3 (large sieve; valid whenever 4Q² ≤ X).**
- (ii) ‖Λ_Q·1_{I'}‖² ≪ X·log Q.
- (iii) Σ_{n∈(X,2X]} |R_Q(n) − R_z(n)|² ≤ XN²·ε_k(z), with ε_k(z) → 0 as z → ∞ uniformly in X and in Q, for k ≥ 2.

*Proof.* Write 2·1[m odd]·c_q(m) = Σ_b^* [e(bm/q) − e(m(b/q + ½))]. The frequencies b/q and b/q + ½ (q odd ≤ Q) have denominators ≤ 2Q, so they are (4Q²)^{−1}-spaced. The dual large sieve gives Σ_{n∈J}|Σ_r y_r e(nα_r)|² ≤ (|J| + 4Q²)Σ|y_r|². This gives (ii) as ≤ (1.25X + 4Q²)·2Σ_{q≤Q} 1/φ(q).
For (iii), let 𝒬 be the odd squarefree q ≤ Q with q ∤ P_z. For n ∈ (X,2X] every n − s(a) lies in I', and e(s/2) = 1 because s is even. So
R_Q(n) − R_z(n) = Σ_{q∈𝒬}(μ(q)/φ(q))Σ_b^* G_q(b)·[e(bn/q) − e(n(b/q+½))], with G_q(b) = Σ_a e(−b·s(a)/q).
The large sieve and Σ_b^*|G_q(b)|² ≤ Σ_{b mod q}|G_q(b)|² = q·N²·P(q | s − s') give
Σ_n|R_Q − R_z|² ≤ 2(X + 4Q²)N²·Σ_{q∈𝒬} (q/φ(q)²)·P(q | s − s') ≤ 4XN²·Σ_{q odd sf, P⁺(q)>z} (q/φ(q)²)·C_k·min(L, log₂q)^{−k}.
Every q ≤ Q < 2^L, so the min is ≍ log q, and Σ_q (q/φ(q))²·q^{−1}(log q)^{−k} < ∞ for k ≥ 2. The tail over q > z tends to 0. ∎

Referee's exact constants in Lemma 1: C_2 = 2.25, C_3 = 7.07.

**(a) Sufficiency.** Take Q = Q_c and suppose that for all α
(i) |S(α) − S_{Q_c}(α)| ≤ √X·exp(c·L^{1−1/k}).
Let t = (Λ − Λ_{Q_c})·1_{I'}, so ‖t‖² ≤ C₀·X·log X by (ii). Split the integral at η₁ = (θ/log X)^{1/2} with θ^{1/k} = 8π²c(1+δ)(ln 2)^{1/k}, and use Lemma 2. Then
Var(R − R_{Q_c}) ≤ N²[η₁²·C₀X log X + 4X·exp(L^{1−1/k}(2c − θ^{1/k}(ln 2)^{−1/k}/(4π²)))] ≤ XN²(O((8π²c)^k) + o(1)).
With Lemma 3(iii): Var(R − R_z) ≤ 2Var(R − R_{Q_c}) + 2XN²ε_k(z). Steps 2–3 of Theorem 1 then give: upper density of F_k^{odd} ≤ P(D_∞ ≤ ε) + O_k((8π²c)^k/ε²) for every ε > 0. In particular, if (i) holds with c = c(X) → 0, the upper density is ≤ P(D_∞ = 0).

**(b) Necessity, for any model with bounded weights on the primes and the same local data.** Suppose the lower density of F_k^{odd} exceeds P(D_∞ = 0) + δ. Choose ε, z with P(D_∞ < 2ε) < δ/2 and ε_k(z) small, and put δ' = δ/2.
- Then Var(R − R_z) ≥ δ'ε²XN².
- Let c_δ := (δ'ε²/(64·C₀·ln 2))^{1/k}/(8π²) and Q_δ := √X·exp(−(c_δ/2)L^{1−1/k}).
- By Lemma 3, Var(R − R_{Q_δ}) ≥ δ'ε²XN²/4.
- Splitting at η₁² = δ'ε²/(16·C₀·log X) gives μ_T(H(η₁)) ≥ δ'ε²X/8. Lemma 2 then gives
**sup_α |S − S_{Q_δ}| ≥ √X·exp(c_δ·L^{1−1/k})·(δ'ε²/32)^{1/2}.**
This is not trivial: the unavoidable floor from missing main terms is X/Q_δ ≈ √X·exp((c_δ/2)L^{1−1/k}), and the bound exceeds it by the factor exp((c_δ/2)L^{1−1/k}).

So the critical scale for pointwise cancellation against the near-√X model is √X·exp(Θ((log X)^{1−1/k})). It is sub-polynomial and super-polylogarithmic. Any polylog loss suffices for every fixed k ≥ 2, so there is no finite log power c*. A loss of X^ε (Montgomery-type) is NOT enough, matching A02's masking barrier (x^{1/2+ξ} errors with positive exceptional density). For k = 1 the scale degenerates (η₁²L = O(1)), consistent with Romanoff/covering.

**L² form (weakest).** ∫2ημ_T(H(η))dη = o(X) ⇒ Var = o(XN²); only ⇐ for the variance is claimed, against ∫|T|² ≍ X log X. One needs only a (log X)^{1+}-saving over Parseval for the primes' Fourier mass on the binary-structured sets H(η), η ≥ (log X)^{−1/2}/ω. By duality this is a Hardy–Littlewood average Σ_h K_{H(η)}(h)·(Σ_m Λ(m)Λ(m+h) − 𝔖(h)X) = o(X). The kernel K_H = 1̂_H lives on binary-structured shifts, i.e. A02's "Hamming-weighted pair correlations", now with an exact kernel.

**Pointwise coverage by known bounds, quantified.** I(λ) is the large-deviation rate in bits: meas{|U| ≥ λL} ≤ 2^{−L·I(λ)+o(L)}. These are Chernoff upper bounds from a 10-digit transfer operator with Collatz–Wielandt eigenvalue bounds and 16 directions; script ld2.py, CHECKED with one code.

| λ = \|U\|/L | 0.2 | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 | 0.8 | 0.85 | 0.9 | 0.95 |
|---|---|---|---|---|---|---|---|---|---|---|
| I(λ) ≥ | 0.044 | 0.096 | 0.163 | 0.245 | 0.342 | 0.455 | 0.584 | 0.657 | 0.736 | 0.825 |

A level λ is controlled pointwise by a bound sup|T| ≤ X^{β} iff X^{2β}·X^{−I(λ)} = o(X), i.e. I(λ) > 2β − 1.
- Vaughan (β = 4/5 + o(1)) controls λ ≳ 0.81.
- GRH (β = 3/4 + δ, with model Λ_Q, Q = X^{1/4−δ}) controls λ ≳ 0.74.
- The criterion needs all λ ≥ (log X)^{−1/(2k)}. For small λ, I(λ) ≈ 1.1λ², so the requirement becomes √X·X^{O(λ²)}.
- Unconditional and GRH knowledge therefore cover only the top band. In G-terms that is |G| ≥ 0.81^k·N (Vaughan) or 0.74^k·N (GRH).
- Averaging over arcs instead of using pointwise bounds does not help. Large values of S sit near a/q with q ≤ X²/V², and the measure of large-|U| frequencies there, Σ_{q≤√X} P_a(|U(a/q)| ≥ λL) ≈ X^{1/2−I(λ)}, needs I > 1/2 again: DEAD END for that route.

## Theorem 3 (what GRH gives) — PROVED, using GRH
1. Pointwise. The Hardy–Littlewood GRH estimate (explicit formula plus stationary phase, |τ(χ)| ≤ √q) gives S(a/q+β) = (μ(q)/φ(q))v(β) + O(√(qX)(1+|β|X)^{1/2}log²X). Take S_Q with Q = X^{1/4−δ} (all arcs; T3 and T4 use this smaller Q, T2 uses Q_c) and Dirichlet-approximate α = a₀/q₀ + β with q₀ ≤ √X and |β| ≤ 1/(q₀√X).
   - Every other a/q with q ≤ Q satisfies ||α − a/q|| ≥ 1/(2qq₀). So the remaining S_Q terms total ≪ Σ_{q≤Q}(q/φ(q))(q₀ + log q) ≪ Q√X = X^{3/4−δ}.
   - If q₀ ≤ Q, the a₀/q₀ term cancels the main term of S, leaving the GRH error X^{3/4}log²X.
   - If q₀ > Q, the uncancelled main term is ≤ X/φ(q₀) ≪ X^{3/4+δ+o(1)}.
   - So sup_α|S − S_Q| ≪ X^{3/4+δ+o(1)}, with this S_Q (Q = X^{1/4−δ}).
   - That is short of the critical √X·exp(o((log X)^{1−1/k})) by X^{1/4−o(1)}.
   - The approximation is good only for α within O(1/X) of a rational with q ≤ X^{o(1)}.
   - Generic points of H(η) have aperiodic binary structure, and the dyadic ones (a long final run) are a negligible part of H(η).
   - Unconditionally (Vaughan) the bound is X^{4/5}. GRH buys 1/20 of the exponent, not the missing 1/4.
2. GRH (as a statement about zero locations) cannot give any rate. Run A02's masking (MASKING.md §1–4, §6) with scale-dependent α₀(N), c₀(N) → 0 arbitrarily slowly; the referee checked that this goes through.
   - Ball sizes are X^{o(1)}, so the additive and character deviations are X^{1/2+o(1)}.
   - The weighted L-functions L_b = L·exp(F), with F holomorphic on Re s > ½. So L_b has exactly the zeros of L there, and GRH-as-zero-locations transfers. Error-term precision such as √x·log²x does not transfer (referee).
   - Yet E_k ≥ X·2^{−k}·μ_k·c₀^{O(k)} for all large X (corrected from (c₀/2)^k·μ_k).
   - Hence for every ρ(X) → 0 there is a GRH-preserving reweighting of the actual primes with E_k(X) ≥ ρ(X)X.
   - Status: PROVED (referee checked the scale-dependent parameters).
3. The missing input is therefore not a zero statement (this agrees with G2's zero-invariance lemma). It is the kernel-weighted pair-correlation average in Theorem 2's L² form. Equivalently: square-root cancellation, up to exp(o((log X)^{1−1/k})), of the prime exponential sum on the binary-structured frequencies |U(α)| ≥ (log X)^{−1/(2k)}L.
   - Per Lemma 2 the required loss at level |U| = λL can grow like √X·exp(cλ²L). The binding levels are therefore small λ, i.e. essentially generic-but-correlated frequencies. They are not the dyadic rationals, which are already covered (I ≈ 1 there).
   - Digit-restricted prime results (Maynard; Mauduit–Rivat; Bourgain's prescribed bits) control prime counts in cylinder sets, which are L¹-type statements dual to dyadic grids. None gives this weighted L² statement at fixed k. Bourgain's cL prescribed bits corresponds to frequency sets of measure X^{−1+O(c)}, which is the λ ≈ 1 end.


## Theorem 4 (explicit fixed-budget densities for primes, using GRH) — PROVED, needs referee
Using GRH: for every k ≥ 10,
limsup_X #{odd n ∈ (X,2X] : n ≠ p + (≤ k powers of 2)}/(X/2) ≤ 1 − (√C_k + √(v_k/2))^{−2}, with v_k = 0.75^{2k−2}·κ and κ ≤ 11.22.
Here C_k ≤ C_10 ≤ 1.0010979 is A02's certified constant (SMALL_K.md; C_h decreases in h because |η/d| ≤ 1). For 6 ≤ k ≤ 9 use C_5 ≤ 1.0031313.

| k | 6 | 8 | 10 | 12 | 15 | 20 | 25 | 30 | 40 |
|---|---|---|---|---|---|---|---|---|---|
| bound on odd-exception density | 0.591 | 0.424 | 0.280 | 0.174 | 0.080 | 0.021 | 0.0058 | 0.0022 | 0.0012 |

**Corollary 4a (residue classes, explicit).** At total budget 31 (with C_k ≤ C_10 and B_30, B_31 ≤ 0.0022), the failure density among all n is ≤ 0.0022. So every residue class r mod M with M ≤ 480 (referee) has lower density ≥ 1/M − B > 0, where B < 1/480 of n = p + (≤ 31 powers of 2), using GRH. For general M this still needs the explicit uniform congruence lemma (Theorem 1 discussion). Slack: the C_10 bound contributes 0.0011 of the 0.0022. The true C_k are far closer to 1 (the q=3 term is ~4^{−k}), but a rigorous large-k tail is not done.

For all n at total budget k, the density is ≤ ½(B_k + B_{k−1}), since even n reduce to n − 1 at budget k − 1. Comparison: the best unconditional explicit bound is 0.7503 at k = 10 (A02), and A02's e^{−k/200} has an uncomputed constant.

*Proof.* Use t = (Λ − Λ_Q)1_{I'}, R_Q = Σ_a Λ_Q(n − s(a)), and Cauchy–Schwarz:
#{odd n : R > 0} ≥ (ΣR)²/ΣR² ≥ (ΣR)²/(‖R_Q‖ + ‖R − R_Q‖)².
- ΣR = NX(1+o(1)) by the PNT.
- ‖R_Q‖² = X·Σ_{a,a'}𝔖_Q(s−s') + O(N²Q⁴) = 2C_k·XN²(1+o(1)). This uses Ramanujan orthogonality over odd n ∈ (X,2X]: Σ_n c_q(n−s)c_{q'}(n−s') = (X/2)·1[q=q']·c_q(s−s') + O(qq'φ(q)φ(q')), because ||b/q + b'/q'|| ≥ 1/(qq') off the diagonal; the error O(N²Q⁴) = o(XN²) at Q = X^{1/4−δ}. It also uses E𝔖_Q(D) → E𝔖(D) = 2C_k, by |c_q(h)| ≤ Σ_{d|(q,h)} d and Lemma 1.
- ‖R − R_Q‖² ≤ ∫|T|²|U|^{2k}. Split it at |U| = 0.75L:
  - High part: ≤ N²·meas{|U| ≥ 0.75L}·sup|T|². The transfer-operator Chernoff bound gives meas ≤ 2^{−0.517L+O(1)} (ld2.py). Theorem 3(1) gives sup|T|² ≪ X^{3/2+2δ+o(1)}. This is o(XN²) for δ < 0.008.
  - Low part: ≤ (0.75L)^{2k−2}·∫|T|²|U|², with ∫|T|²|U|² = Σ_{a,b}Σ_m t(m)t(m + 2^a − 2^b).
    - For a ≠ b: the factor-4 uniform prime-pair sieve (A02 SMALL_K (3), effective, uniform in h) gives Σ ΛΛ(·+h) ≤ (4+o(1))|J|𝔖(h). The cross terms ΣΛΛ_Q(·+h) = |J|𝔖_Q(h) + O(Q^{3/2}√X log²X) under GRH. The term ΣΛ_QΛ_Q(·+h) = |J|𝔖_Q(h) + O(Q⁴).
    - Here |J| ∈ [X, 1.25X] and Σ_{a≠b}|𝔖 − 𝔖_Q| = o(L²) (Romanoff-type convergence). So the off-diagonal is ≤ 3.75X·Σ_{a≠b}𝔖(2^a−2^b) + o(XL²) ≤ 3.75·c_R·XL².
    - Diagonal: Σ t² = |I'|(log X − log Q + O(1)) ≤ 1.25X·(3/4+δ)·log X, i.e. ≤ 0.65·XL² in total.
    - c_R := limsup E_{a≠b}𝔖(2^a−2^b) ≤ 2C₂·Σ_{q odd sf} g(q)/ord_q(2), using P(d | a−b, a≠b) ≤ 1/d. That sum is computed exactly over ord_q(2) ≤ 60 from factorisations of 2^d − 1. The tail is ≤ ∫_{60}^∞ B(x)x^{−2}dx with B(x) = Σ_{ord_q≤x} g(q) ≤ 1.37(2 log x − 0.9) (smallest-primes Mertens bound). Result: c_R ≤ 2.818 (cR.py).
    - So κ ≤ 3.75·2.818 + 0.65 ≤ 11.22.
- Combine: the fraction ≥ 2/(√(2C_k) + √v_k)². ∎

The inputs are GRH (the H–L estimate and primes in APs mod q ≤ Q), A02's uniform factor-4 sieve and certified C_h, and two CHECKED computations, each with two codes:
- I(0.75) ≥ 0.517 (ld2.py: 10-digit window, Collatz–Wielandt, 16 directions) and ≥ 0.528 (check3.py: 12-digit window, row-sum norm of M^2500, 24 directions).
- The c_R partial sum 1.9219629885 for ord ≤ 60 is reproduced exactly by DFS over primes (cR.py) and by Möbius inversion F(d) = ∏_{p|2^d−1}(1+1/(p−2)) (check2.py). The constants 0.75, 11.22 and C_10 are not optimised. Below k ≈ 6 the factor-4 sieve route (A02, 0.754) is better.

## Data — CHECKED (two independent Monte Carlo codes: localdens.py (pure Python, per-sample) and ld_np.py (numpy, vectorised, different RNG))
Profinite local densities, z = 200, 2000 random odd n, 3000 exponent samples each:

| k | mean | min | 0.1% | 1% | 5% | 10% | median |
|---|---|---|---|---|---|---|---|
| 2 | 1.003 | 0.197 | 0.237 | 0.407 | 0.534 | 0.715 | 1.027 |
| 3 | 0.997 | 0.677 | 0.723 | 0.752 | 0.815 | 0.849 | 0.987 |

Code 2 (ld_np.py), D_z values:

| run | mean | min | 0.1% | 1% | 5% | 10% | median |
|---|---|---|---|---|---|---|---|
| k=2, z=200, 20000 n | 1.001 | 0.183 | 0.215 | 0.404 | 0.515 | 0.707 | 1.030 |
| k=3, z=200, 20000 n | 0.998 | 0.696 | 0.733 | 0.770 | 0.829 | 0.858 | 0.988 |
| k=2, z=1000, 5000 n | 0.998 | 0.190 | 0.212 | 0.404 | 0.504 | 0.703 | 1.024 |
| k=3, z=1000, 5000 n | 1.000 | 0.713 | 0.728 | 0.766 | 0.823 | 0.854 | 0.984 |
| k=2, n ≡ 0 mod 255 | 0.255 | 0.161 | 0.169 | 0.195 | 0.208 | 0.217 | 0.254 |
| k=2, n ≡ 0 mod 65535 | 0.248 | 0.147 | 0.172 | 0.191 | 0.204 | 0.211 | 0.246 |
| k=3, n ≡ 0 mod 65535 | 1.025 | 0.855 | 0.867 | 0.893 | 0.922 | 0.945 | 1.033 |

- The two codes agree, and the tables are stable from z = 200 to z = 1000.
- The Fermat classes cut D_2 by a factor of ~4: the 2-shifts with v_2(b−a) < 3 are killed, leaving 1/8, times local boosts. They leave D_3 unharmed, consistent with A12 R6.
- The k = 3 minima (~0.70) match A10's local minimum of ≥ 0.68. Fermat-engine classes (n ≡ 0 mod 65535, probability 1.5e−5) are not sampled. They are where D_2 is smallest.

## Honest summary
- No o(X) bound at fixed k for primes was obtained.
- New: (i) under uniform HL the fixed-budget density is exactly a local quantity. It lies between the finite-covering measure and P(D_∞ = 0), and the minimal HL-budget question reduces to open covering questions for two and three powers.
- (ii) The exact critical cancellation scale √X·exp(Θ((log X)^{1−1/k})), proved in both directions. Polylog losses suffice, X^ε losses do not.
- (iii) GRH gives X^{3/4} pointwise and provably no rate. The missing input is a kernel-weighted pair-correlation average on binary-structured shifts.
- (iv) NEW explicit fixed-budget densities for actual primes using GRH: at most 2.1% of odd n fail at budget 20, 0.22% at budget 30 (Theorem 4). The previous best explicit figure was 75%.
