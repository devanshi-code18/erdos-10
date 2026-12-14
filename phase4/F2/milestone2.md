# F2 phase 4: Theorem A′ (window r* < 1/5), the complex-tilt corollary, and the Maynard assessment

## Lemma G (PROVED given GRH): sharper major-arc bound
For a Dirichlet character χ mod q ≤ x and real β:
Σ_{n≤x} Λ(n)χ(n)e(βn) = δ_χ V(β) + O(x^{1/2}(1+|β|x)^{1/2} log²(qx)),  V(β) = Σ_{n≤x} e(βn).
Consequently S(a/q+β) = μ(q)φ(q)^{−1}V(β) + O(q^{1/2}x^{1/2}(1+|β|x)^{1/2}log²(qx)), by the character expansion with |τ(χ)| ≤ √q.

Proof.
- Truncated explicit formula, uniform in q: ψ(t,χ) = δ_χ t − Σ_{|γ|≤T} t^ρ/ρ + O((t/T) log²(qtT) + log(qt)), with T = x.
- Stieltjes integration: ∫_1^x e(βt) d(ψ − δt) = −Σ_{|γ|≤x} I(ρ) + O((1+|β|x) log²(qx)), where I(ρ) = ∫_1^x t^{iγ−1/2} e(βt) dt (GRH: ρ = 1/2 + iγ). The truncation term is integrated by parts.
- Split [1, x] into dyadic pieces [Y, 2Y]. The phase is f(t) = γ log t + 2πβt, with f′ = (γ + 2πβt)/t and |f″| = |γ|/t².
  - If |γ + 2πβt| ≥ Δ on the piece, the first-derivative test (t^{−1/2} monotone) gives ≪ Y^{1/2}/Δ.
  - Zeros with γ ∈ [−4π|β|Y − 1, −2π|β|Y + 1] (the stationary range; ≪ (1+|β|Y) log(qY) of them) satisfy the second-derivative test with |f″| ≍ |β|/Y. Each contributes ≪ min(Y^{−1/2}(Y/|β|)^{1/2}, Y^{1/2}) = min(|β|^{−1/2}, Y^{1/2}), so together ≪ |β|^{1/2} Y log(qY) + Y^{1/2} log(qY).
  - For every other zero, with Δ = dist(γ, stationary range) ≥ 1, the first-derivative test gives ≪ Y^{1/2}/Δ. Summing with zero density ≪ log(q(|γ|+2)) per unit height gives ≪ Y^{1/2} log²(qx).
- Summing over dyadic Y ≤ x gives ≪ (|β|^{1/2} x + x^{1/2}) log²(qx) ≪ x^{1/2}(1+|β|x)^{1/2} log²(qx). ∎

## Theorem A′ (PROVED given GRH; window CHECKED)
Theorem A holds whenever r*(q) < 1/5. Certified window: q ∈ [0.46677, 0.53323] (dyadic majorant m = 14).
Proof: as for Theorem A, with Q = N^{2/5} and Q′ = N^{3/5}.
- Major arcs (q ≤ Q, |β| ≤ 1/(qQ′)): Lemma G gives √(qN)(1 + N/(qQ′))^{1/2} L² ≤ (√(qN) + N/√Q′) L² ≪ N^{7/10} L².
- Minor arcs: Vinogradov–Vaughan gives N/√Q + N^{4/5} + √(NQ′) ≪ N^{4/5}.
- Model: nearest-fraction bound Q′ + Q²L ≪ N^{4/5} L. The separation condition Q < Q′/2 holds.
So sup|S − S_Q| ≪ N^{4/5} L^4. Step 3 is unchanged for q′ ≤ N^{2/5}, since 2^{b1} ≍ D0² ≤ N^{4/5}. ∎

## Complex tilts at the CLT scale (PROVED given GRH)
Let z = ρe^{iφ} with ρ/(1+ρ) = q in the window and |φ| ≤ C/√L. Then |1 + z e(t)| = |1 + ρ e(t + φ/2π)|, so the per-bit factors are shifts of the real ones by φ/2π, and |g(t+φ′)| ≤ |g(t)| + q|φ|.
- Certificate perturbation: M′h ≤ (λ + 2q|φ|κ)h with κ = max h/min h. So λ(z)^L ≤ λ^L e^{O(κC√L)} = N^{r*+o(1)}.
- Step 3: the big positions keep |g| ≤ sup_{‖t‖≥1/5}|g| < 1. The Gallagher part is unchanged up to N^{o(1)}.
- The main term 2z(1+z)^{L−1} has modulus ≍_C (1+ρ)^L.
Hence Σ_{p<2^L} (log p) z^{s_2(p)} = (2z/(1+z))(1+z)^L (1 + O_{C,A}(L^{−A})), uniformly for |φ| ≤ C/√L.

**Corollary (tilted CLT, PROVED).** Let μ_L = Lq and σ_L² = Lq(1−q). For q in the window and any fixed a < b:
Σ_{p<2^L, μ_L + aσ_L ≤ s_2(p) ≤ μ_L + bσ_L} (log p) z^{s_2(p)} = (2z/(1+z))(1+z)^L (Φ(b) − Φ(a) + o(1)).
Proof: Lévy continuity, using the characteristic function above. This is a true asymptotic for tilt-weighted counts at resolution √L, at linear deviation from L/2.

**What it does not give (precise obstruction).** Unweighted counts #{p : s_2(p) ∈ window} need un-tilting by z^{−s_2}, which varies by e^{±c√L} across a √L-window. So they need the characteristic function at |φ| ≍ 1 (local resolution O(1/|log z|)). For fixed φ the main term shrinks by N^{−c(ρ)φ²}, c ≈ 0.18. Steps 1–2 survive if r*(z) + cφ² < 1/5. But Step 3's tail is only bounded by:
- pointwise ρ^{L/log q′}, which is enough for q′ ≤ K(φ) = 2^{O(1/φ²)};
- Gallagher D0^{2r*−1}, which is enough for q′ ≥ N^{cφ²/(1−2r*)}.
In between there is a gap of moduli where neither bound beats N^{−cφ²}. Closing it needs a power-saving tilted level of distribution for moduli in [K, N^{δ}]; the numerics (phase 4 `typeI_near_half.py`) show S(D) ≈ x^{−0.44…−0.8}. So the exact-k local law stays HYPOTHESIS; the exponent-level count (Theorem A, consequence 1) stands.

## Maynard's large-sieve Type II for tilts (assessment)
- Maynard (arXiv 1604.01041) gets Type II in N ∈ [X^{0.36}, X^{0.425}] from:
  - Fourier ℓ¹ bound X^{27/77} ≈ X^{0.351} (plus moment refinements);
  - L^∞ / large-sieve / hybrid bounds Σ_{q~Q} Σ_a sup_{|η|<E} |F(a/q+η)| ≪ (Q²E)^{ℓ¹ exponent};
  - the geometry of numbers for the exceptional minor arcs.
  His remark (§ "many digits") is that an ℓ¹ exponent ≤ 1/4 − δ gives Type II on [X^{5/16}, X^{1/2}] ∪ [X^{1/2}, X^{11/16}], which yields an asymptotic with no GRH.
- Each input depends only on the product structure F(θ) = Π_j g(2^jθ) and its ℓ¹, ℓ^∞ and hybrid bounds:
  - ℓ¹: certified r*(q);
  - hybrid: Gallagher + transfer operator, as in Step 3 above;
  - ℓ^∞ at non-dyadic rationals: the "big position" lemma.
  So the transfer to tilts is plausible line by line. This is HYPOTHESIS until written: Maynard's moment comparison uses digit-set specifics (the Markov process), which for tilts is again a transfer operator.
- If the transfer holds: an asymptotic for r*(q) < 1/4, i.e. q ∈ [0.44821, 0.55179] (CHECKED), with no GRH, plus a Harman lower bound in a somewhat wider range.
- **Precise obstruction at the Erdős #10 frontier.** At q = 0.2368 the ℓ¹ rate is ≈ 0.633 numerically (certified upper bound 0.6386; the true rate is > 1/2, since r* < 1/2 fails already at q = 0.32043). Every Type II method in the current toolbox — Mauduit–Rivat/Spiegelhofer chains (killed by the autocorrelation (1+ε²)^{L − log2 r} of tilts), circle method sup × ℓ¹, Maynard's large sieve + hybrid — loses the Fourier ℓ¹ norm of the digit weight against at most square-root cancellation. So all of them need r* < 1/2, i.e. q ∈ (0.3204, 0.6796) (r* < 1/2 holds for q ≤ 0.67957). The frontier q < 0.2368 is 0.08 beyond that wall. Beating 76.316% ones by digit methods therefore needs a Type II estimate that does not pass through the Fourier ℓ¹ norm of the tilt: e.g. a bilinear decorrelation that uses the multiplicative structure of the tilt along dilations directly (phase 3 §0.8 item 7). No such technique exists.
