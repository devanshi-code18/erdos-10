# Referee verdicts, G2 milestone 2 (Dec 13, private)

## Scope note (applies to all items)
The bundle treats RH and GRH for Dirichlet L-functions as theorems (Alpöge's Lean proof). I did not check that claim. Every verdict below is a verdict on the implication from RH/GRH. Anything called "unconditional" rests entirely on that external status.

## (1) Zero-invariance lemma, Theorem 1, Cor. 2, Cor. 3: SOUND
- **Lemma 1:** correct; partial summation gives convergence of the sums over D for σ > β.
- **Lemma 2:**
  - Each local factor has the form Π_{i ≤ r_p} (1 − α p^{−f s}) with r_p ≤ d_τ and |α| ≤ 1.
    - Dirichlet: f = 1.
    - Unitary Hecke: at most [K:Q] primes 𝔭 above p, with N𝔭 = p^f.
    - Artin: eigenvalues of Frob_p on V^{I_p} are roots of unity, so f = 1 and r_p ≤ dim ρ.
  - So Σ_{p ∈ D} d_τ p^{−σ0} < ∞ gives absolute, uniform convergence on Re s ≥ σ0.
  - No factor vanishes, since |z| ≤ p^{−σ0} ≤ 2^{−σ0} < 1.
  - The bounds on log|E_D| and on E_D′/E_D depend only on (σ0, D, d_τ). They do not depend on the modulus or conductor, or on Im s.
- **Theorem 1:**
  - L_Q = L·E_D holds termwise on Re s > 1; L is meromorphic everywhere (Brauer induction in the Artin case).
  - Multiplying by a holomorphic, nonvanishing, bounded factor preserves zeros and poles with multiplicity, and gives |L_Q| ≍ |L|.
- **Cor. 2:**
  - A10 Y1(b) with a slowly growing w (w(x) log log x = o(log x)) gives D(x) ≤ (3 log2 x)^{w+1} = x^{o(1)}, so β_D = 0, and P∖D satisfies NO.
  - By Theorem 1 the family (L_{P∖D}(s,τ))_τ is β′-equivalent to (L(s,τ))_τ for every β′ > 0. Hence Φ(P∖D) ⟺ Φ(P).
  - The extension to (log x)^{w}-robust inputs is valid: take w as the minimum of the two growth functions; Y1(b) works for every nondecreasing w → ∞.
- **Cor. 3:**
  - Y1(f) re-derived. Deleted p ≤ x satisfy: if N_j > b, the low b bits of n_j − p have weight ≤ cb, so at most 2^{H2(c) b} choices. Only O(log log x) values of j contribute. So D(x) ≤ x^{H2(c)+o(1)}.
  - Theorem 1 with exponent β1 ∈ (H2(c), β) gives equivalence on Re s > β.
  - My own computation: H2^{-1}(1/2) = 0.1100278644. The corollary holds as stated.
- **Minor point:** with β1 < 1/2 the critical line itself lies inside the invariance half-plane, so critical-line data (pair correlation, LI, moments) are preserved too. This is consistent with the table.

## (2) Prop. N: SOUND (exactly neutral); one wording nit
- **Bit additivity:** n − p = ys + q r′ + t gives s_2(n−p) = s_2(s) + s_2(r′) + s_2(t).
- **Poor-pair count under GRH:**
  - Σ_a ∫|Δ(x;q,a)|² = φ(q)^{−1} Σ_χ ∫|Δ_χ|² ≪ y X log²(qX).
  - Chebyshev over a set of measure ≥ y/2 then gives ≪ X q² log²/y² poor pairs.
  - Restricting to the sparse candidate classes cannot improve on this from second moments: by Cauchy–Schwarz a single class is already only bounded by the total.
- **Feasibility condition:** (1−θ)H(u) + κH(γ) > 1 − 2θ + 2κ.
- **Concavity reduction (checked):**
  - Concavity gives (1−θ)H(u) + κH(γ) ≤ M·H(β/M), with M = 1 − θ′, θ′ = θ − κ, β = u(1−θ) + γκ.
  - Under that substitution the right side becomes 1 − 2θ′ and the cost becomes β + θ′/2.
  - So every tuple reduces to an RH-problem tuple with the same cost, and the infimum is c_RH.
- **Own grid check (θ ≤ 0.6, all κ < θ, γ ∈ [0, 1/2]):** the minimum is 0.236838.
- **Wording nit:** "optimum at κ → 0" is not the whole picture. The optimum is degenerate: equality in the concavity step holds whenever γ = u. Every κ with θ − κ = θ_RH and γ = u attains c_RH; my grid's minimiser was (θ, κ, u, γ) = (0.44, 0.048, 0.067, 0.067). "Exactly neutral" is the correct statement.
- **Sensitivity table (hypothetical λ, θ ≤ 0.6), recomputed:**
  - λ = 1.5: 0.1864 (theirs 0.186).
  - λ = 1: 0.0821 (theirs ≤ 0.092).
  - λ = 0.5: 0.0164 (theirs ≤ 0.032).
  - Their figures are valid upper bounds but loose; λ = 2 is the GRH value.

## (3) RH constant and "GRH mod 2^j adds nothing": SOUND
- **Own optimisation** (golden-section search, plus a direct θ-scan): c_RH = 0.2368377599 at c′ = 0.0669873, θ = 0.3922528. This matches 0.2368378 (c′ = 0.066987, θ = 0.392253). A04's printed 0.236841 is a valid, marginally conservative value. The transfer to 1 − c_RH = 76.316% ones is consistent.
- **"GRH mod 2^j adds nothing":** this holds relative to the inputs considered. With class-averaged GRH second moments it is Prop. N (exact neutrality). With pointwise GRH (least prime in an AP) the result is 1/4.
- It is not a theorem that no use of GRH mod 2^j can help. The bundle itself shows that beating the second-moment count (λ < 2) would.
