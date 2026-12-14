# Referee verdicts: G2 milestone 8, CLIQUE.md §5–6 (13 Dec 2026)

Summary:
- (1) PS for β-sieve weights: SOUND. One line should be added: Iwaniec–Kowalski (IK) Lemma 6.3 is one-sided, and the two-sided form needs a short justification.
- (2) Clique-mass dead end: SOUND argument, but the cited input is wrong. Baker–Harman's 0.2961 is NOT a positive-proportion result. Friedlander's positive-proportion theorem (exponent 1/(2√e)+ε ≈ 0.3033) does suffice, and with that citation the claim holds. Data reproduced exactly.

## (1) Lemma PS via IK Lemma 6.3: SOUND
Input. IK Lemma 6.3 (Fundamental Lemma), as I know it (I could not open the book here). Fix κ > 0, z ≥ 2, D = z^s with s ≥ 9κ+1. There are weights λ^± of level D, supported on d | P(z) and depending only on κ, z, D, such that for every multiplicative g with 0 ≤ g(p) < 1 and ∏_{w≤p<z}(1−g(p))^{−1} ≤ K(log z/log w)^κ for all 2 ≤ w < z:
- Σλ⁺_d g(d) ≤ (1 + e^{9κ−s}K^{10})V(z)
- Σλ⁻_d g(d) ≥ (1 − e^{9κ−s}K^{10})V(z)

Checks:
- **Two-sided form.** The IK statement is one-sided. The matching sides (Σλ⁺g ≥ V, Σλ⁻g ≤ V) hold for every 0 ≤ g ≤ 1. Take N a random squarefree number with primes p < z included independently with probability g(p). Then E[1_{d|N}] = g(d), so Σλ_d g(d) = E Σ_{d|N} λ_d, and the sieve majorant/minorant property gives ≥ or ≤ Pr(N = 1) = V. So |Σλ^± g − V| ≤ e^{9κ−s}K^{10}V. This line should be stated.
- **Step 1.** For t ∈ [0,1/2], g_t is multiplicative with 0 ≤ g_t(p) < 1. Its dimension constant is ∏_{w≤p<z}(1−g_t(p))^{−1} ≤ [∏(1−g)^{−1}]·∏_{p|d'}(1−g(p))·2^ω ≤ 2^ω K(log z/log w)^κ. So K' = 2^ω K. Correct.
- **Step 2.** Writing d = f·e with f = (d, d'), G(t) = Σ_{f|d'} t^{ω(f)} Σ_{e|P/d'} λ_{fe} g(e). This has degree ≤ ω, and its t^ω coefficient is exactly the PS sum (the level cutoff d'e ≤ D is built into λ). Correct.
- **Step 3.** V_t = V·∏_{p|d'}(1−t)/(1−g(p)) = V_0(1−t)^ω. Hence |G(t) − V_0(1−t)^ω| ≤ e^{9κ−s}K^{10}2^{10ω}V_t ≤ ε V_0. Correct.
- **Step 4 (Chebyshev).** A polynomial of degree ≤ n bounded by ε on [−1,1] has leading coefficient ≤ 2^{n−1}ε. Substituting t = (u+1)/4 maps [0,1/2] to [−1,1] and multiplies the t^n coefficient by 4^{−n}. So |a_n| ≤ 4^n·2^{n−1}ε = 8^nε/2. Correct.
- **Step 5.** The t^ω coefficient of V_0(1−t)^ω is (−1)^ω V_0 = μ(d')V_0. With 8·2^{10} = 2^{13}, the result is Σ_e λ_{d'e} g(e) = μ(d')(V/V_{d'})(1 + O_κ(e^{−s}K^{10}8192^{ω(d')})). Correct, uniformly in d' | P(z).
- **Scope.** PS is a statement about the weights for an arbitrary multiplicative g. In F3's use, g is the cell density ν. The constant K is bounded only if Σ_q ν(q) behaves like Σ 1/q on the sifting range. That fails for the head-entangled primes from my NC_K verdict (cell densities ≥ 2^{−K}). This is not a defect of PS, but PS does not remove that gap. The 8192^{ω} loss is harmless against |S(d')| ≤ d'^{1−ε₃K} once ε₃K > 1.

## (2) Clique-mass dead end: argument SOUND; input citation must change
Input check (sources read):
- **Baker–Harman, Acta Arith. 83 (1998), Theorem 1** (read from the ICM copy): Σ_{a<p≤x, P⁺(p−a)≤y} 1 > x/(log x)^{C₁} for y ≥ x^{0.2961}. That is a log-power loss, not ≫ π(x). Lichtman (arXiv 2211.09641, Thm 1.1; β > 0.2844) is also stated only with x/(log x)^C.
- **Friedlander (1989)** gives the positive proportion π_a(x, x^θ) ≫ π(x) for θ > 1/(2√e) = 0.3033 (u ≤ 2√e = 3.297). This is stated in the survey arXiv 0810.2067 §7, which also says the Baker–Harman bound has a logarithmic loss.
- So "#{q ≤ x : P⁺(q−1) ≤ x^θ} ≥ c₀π(x), known with θ = 0.2961 (Baker–Harman)" is FALSE as cited. The same goes for "a positive proportion of q ≤ x have ord_q 2 | lcm(1..x^{0.2961})".
- **It matters.** With only x/(log x)^C, the per-scale reciprocal mass in step 3 is ≫ (log x)^{−C}. Summed over x = K₀^j this gives Σ j^{−C}, which converges for C > 1. So Baker–Harman alone does not prove the claim.
- **Fix: use Friedlander, θ = 1/(2√e) + ε.** Then 1/θ < 3.3 < 4, so the scales up to (δ log D/2)^{1/θ} still lie below z ≥ (log D)^4, and the proof goes through unchanged.

Proof steps (with θ from Friedlander):
- **Step 1.** P⁺(q−1) ≤ m with no prime-power factor ℓ^j > m (j ≥ 2) implies q−1 | lcm(1..m) = T, so ord_q 2 | T.
  - Removing primes with some ℓ^j ‖ q−1, ℓ^j > m, j ≥ 2: ≪ x·m^{−1/2} integers (≪ π(x)m^{−1/2} primes by Brun–Titchmarsh).
  - Removing primes with ord_q 2 < q^{1/10} or ≤ Z₀: they divide ∏_{d≤y}(2^d − 1), so ≪ y² = x^{1/5} of them.
  - The window (x/K₀, x] with K₀ > 4/c₀ keeps ≥ c₀π(x)/2 primes; log-mass ≫ x. Correct.
- **Step 2.** If P_gen ∩ Q_x had log-mass > log T/δ + log x, adding its primes one at a time (each ≤ x) reaches some d ∈ (T^{1/δ}, T^{1/δ}x]. Then |⟨2^{M'}⟩ mod d| ≤ lcm of orders ≤ T < d^δ, and d ≤ D once (x^θ/δ)(1+o(1)) + log x ≤ log D. This contradicts concentration-freeness. Correct. Passing to the cell subgroup only shrinks it.
- **Step 3.** The excluded part has log-mass ≤ 2m/δ = o(x/log x · log x), so #(P_clq ∩ Q_x) ≥ c₀π(x)/4 and the reciprocal mass is ≫ 1/log x. Correct.
- **Step 4.** Disjoint windows x = K₀^j, x₀(δ) ≤ x ≤ (δ log D/2)^{1/θ}, give mass ≫ Σ_{j≤J} 1/j with J ≍ θ^{−1}·log log D/log K₀. So mass ≫ log log log D/log K₀ − O_{δ,Z₀}(1) → ∞. Correct.

Data spot-check (own code). For all odd primes q ≤ 10^7 with 2^T ≡ 1 mod q, T = lcm(1..m):

| m | #q | Σ log q / log T |
|---|---|---|
| 12 | 103 | 86.2 |
| 16 | 239 | 177.1 |
| 20 | 631 | 371.2 |
| 24 | 939 | 495.0 |
| 30 | 1987 | 870.3 |

This matches G2's 86, 177, 371, 495, 870. All these primes are dense (ord_q 2 ≥ q^{1/10}). So concentration (|⟨2⟩ mod d| ≤ d^{1/86}) already occurs at δ ≈ 0.012.

Consequence for F3's NC_K. With fixed δ and a fixed head, no concentration-free split leaves clique mass < 1/2, so the mass route of CLIQUE.md §3 is closed. Also, any P containing a positive proportion of the primes in some window has common-period cliques of unbounded size (≫ x^θ/(δ log x) members). So NC_K(s0)'s hypothesis excludes exactly the dense natural prime sets. The open input is decay for concentrated moduli (G1's CL). This agrees with my NC_K verdict (an internal note), where the head-entangled primes are a bounded-scale instance of the same phenomenon.
