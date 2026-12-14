# Erdős #10 phase 4, agent F2: a prime number theorem for tilted binary digit weights (final, referee version)

Private. PROVED = hand proof given GRH for Dirichlet L-functions (Alpöge 2026, Lean-verified) and Vinogradov–Vaughan. The window constants are certified in exact integer/rational arithmetic (`p4/exact_cert.py`):
- r*(q) < 1/5 on [0.46677, 0.53323]: LAM = 1.1486, LAM^5 < 2;
- r*(q) < 1/6 on [0.47713, 0.52287];
- r*(q) < 1/4 on [0.44821, 0.55179].
Monotonicity: 4q(1−q) decreases as |q − 1/2| grows, so |g_q| increases pointwise, and a certificate at the endpoint q covers all of [1−q, q]. The same monotonicity gives uniformity of every constant over the window.

**Main result: Theorem A′** = Theorem A below with the threshold 1/6 replaced by 1/5 (Lemma G, second part). Window q ∈ [0.46677, 0.53323]; for every A,
  Σ_{p<2^L} (log p) z^{s_2(p)} = (2z/(1+z))(1+z)^L (1 + O_A(L^{−A})),  z = q/(1−q),
uniformly for q in the window and for z = ρe^{iφ} with |φ| ≤ C/√L.

## Consequence 1, proof (PROVED)
For λ ∈ (1/2, 0.53323] put z = λ/(1−λ) > 1 and T = C1·√(L log L). For λ ∈ [0.46677, 1/2) the argument is mirrored.
- **Upper bound.** #{p < 2^L : s_2(p) ≥ λL} ≤ z^{−λL} Σ_{2^{L−1}≤p<2^L} z^{s_2(p)} + 2^{L−1} ≪ z^{−λL}(1+z)^L/L + 2^{L−1} ≪ 2^{L·H(λ)}. Here z^{−λ}(1+z) = 2^{H(λ)}, and the lower half-range contributes ≤ 2^{L−1} ≤ 2^{LH(λ)}.
- **Lower bound.**
  - Let ν be the probability measure on primes p < 2^L proportional to (log p) z^{s_2(p)}.
  - Apply Theorem A′ at z and at z e^{±η}, uniformly. Since log((1+ze^η)/(1+z)) = λη + λ(1−λ)η²/2 + O(η³):
    ν(s_2 − λL ≥ t) ≤ e^{−ηt + Lλ(1−λ)η²/2 + O(Lη³)}(1 + O(L^{−A})).
  - With t = T and η = T/(Lλ(1−λ)) this is ≤ L^{−2} for C1 large. The lower tail is the same with e^{−η}. So ν(|s_2 − λL| ≤ T) ≥ 1/2.
  - Hence #{p : |s_2(p) − λL| ≤ T} ≥ (1/2)·z^{−λL−T}·Σ_p (log p) z^{s_2(p)}/(L log 2) = 2^{L·H(λ) − O(√(L log L))}.
  - Shifting λ by T/L gives #{p < 2^L : s_2(p) ≥ λL} ≥ 2^{L·H(λ) − O(√(L log L))}.
∎

## Relation to the coordinator's (I)
Theorem A′ needs only a weighted tilted level of distribution: Σ_{q′≤N^{2/5}} φ(q′)^{−1} Σ_b |ŵ(b/q′)| ≪ L^{−A}. This is proved in Step 3 (pointwise decay + Gallagher/Bernstein + the transfer-operator ℓ¹ bound). The unweighted level x^{0.647} that would be needed for the 76.316% frontier is not proved. Numerics: Σ_{d≤D} |R_d|/d ≈ x^{−0.44…−0.8} for D ≤ x^{0.45} (L = 28).


---

# F2 phase 4, Theorem A: a prime number theorem for tilted binary digit weights in a fixed window around 1/2

Status: PROVED, assuming GRH for Dirichlet L-functions (Alpöge 2026, Lean-verified). The window constant comes from a floating-point eigenvector certificate (CHECKED; reproducible with `p4/tilt_rate_cert.py`; an exact-arithmetic recheck is easy).

## Statement
For 0 < q < 1 put z = q/(1−q), N = 2^L, and

  w_q(n) = Π_{j<L} (2q)^{n_j} (2(1−q))^{1−n_j}   (n < N, binary digits n_j; mean 1 over [0, N)).

Let g(t) = (1−q) + q·e(t). Let r*(q) be any number with sup_{v∈[0,1)} B_b(v) ≤ C_q·2^{r*(q) b} for all b, where

  B_b(v) = Σ_{k mod 2^b} Π_{i=1}^{b} |g((k+v)/2^i)|.

**Theorem A.** If r*(q) < 1/6, then for every A > 0

  Σ_{n<N} Λ(n) w_q(n) = 2q·N·(1 + O_{q,A}(L^{−A})),

equivalently Σ_{p<2^L} (log p) z^{s_2(p)} = (2z/(1+z))(1+z)^L (1 + O_{q,A}(L^{−A})). The proof gives a power saving in every step except the major-arc model tail (Step 3), which saves only L^{−A}.

**Admissible window (CHECKED).** r*(q) < 1/6 for all q ∈ [0.47713, 0.52287]: the certified rate is ≤ 0.1666 at q = 0.52287 and ≤ 0.1562 at q = 0.52. The rate is symmetric under q ↔ 1 − q, since |g| is.

## Proof
Notation: S(θ) = Σ_{n<N} Λ(n)e(nθ), ŵ(θ) = N^{−1}Σ_{n<N} w_q(n)e(nθ) = Π_{j<L} g(2^jθ) (exact, because n runs over all L-bit strings).

**Step 0 (ℓ¹ bound).** Σ_{h mod N} |ŵ(h/N)| = B_L(0) ≤ C_q N^{r*}. To see this, substitute k = h and i = L − j. For any b, ∫_0^1 |F_b(θ)| dθ = 2^{−b}∫_0^1 B_b(u) du ≤ C_q 2^{(r*−1)b}, where F_b(θ) = Π_{j<b} g(2^jθ) (put θ = (k+u)/2^b).
Certificate for r*: B_b = 𝓛^b 1 with (𝓛f)(v) = Σ_{k0∈{0,1}} |g((k0+v)/2)| f((k0+v)/2). Partition [0,1) into 2^m dyadic intervals I_i. Then (k0 + I_i)/2 lies in a single I_j. Let M be the matrix with M_{ij} = rigorous sup of |g| on (k0 + I_i)/2; use ||g(t)| − |g(s)|| ≤ 2πq|t − s|. By monotonicity B_b(v) ≤ (M^b 1)_i for v ∈ I_i. If Mh ≤ λh for a positive vector h, then sup B_b ≤ (max h/min h)λ^b, so one may take r* = log2 λ. With m = 14 this is the CHECKED window above.

**Step 1 (minor/major arcs; GRH + Vinogradov).** Let Q = N^{1/3}, Q' = N^{2/3}, and Λ_Q(n) = Σ_{q≤Q} μ(q)φ(q)^{−1} c_q(n), with S_Q(θ) = Σ_{n<N} Λ_Q(n)e(nθ). Then sup_θ |S(θ) − S_Q(θ)| ≪ N^{5/6} L^4.
- Dirichlet: θ = a/q0 + β with q0 ≤ Q' and |β| ≤ 1/(q0Q').
- q0 ≤ Q. GRH gives S(θ) = μ(q0)φ(q0)^{−1}V(β) + O(q0^{1/2}N^{1/2}(1+|β|N)L²), where V(β) = Σ_{n<N} e(βn). This comes from the character expansion, |τ(χ)| ≤ √q0, and partial summation with ψ(t,χ) − δ_χ t ≪ t^{1/2}L². The error is ≤ (√(q0N) + N^{5/6}/√q0)L² ≪ N^{5/6}L².
  - In S_Q, the fraction −a/q0 reproduces μ(q0)φ(q0)^{−1}V(β). Every other fraction b/q (q ≤ Q) has ‖θ + b/q‖ ≥ 1/(2qq0). Ordering the Farey fractions of level Q by distance from θ, the k-th is at distance ≥ (k−1)/(2Q²). So the remaining terms total ≪ Q·q0 + Q²L ≪ N^{2/3}L.
- Q < q0 ≤ Q'. Vinogradov–Vaughan gives S(θ) ≪ (N q0^{−1/2} + N^{4/5} + (Nq0)^{1/2})L^4 ≪ N^{5/6}L^4.
  - No fraction b/q with q ≤ Q lies within 1/(2qQ') of θ. Otherwise 1/(qq0) ≤ |b/q − a/q0| ≤ 1/(2qQ') + 1/(q0Q'), which forces Q' ≤ q0/2 + q < Q'. So the nearest-fraction argument gives S_Q(θ) ≪ Q' + Q²L ≪ N^{2/3}L.

**Step 2.** Σ_{n<N}(Λ − Λ_Q)(n)w_q(n) = Σ_{h mod N} ŵ(−h/N)·(S − S_Q)(h/N). By Steps 0 and 1 this is ≪ N^{5/6+r*}L^4, which is ≪ N^{1−δ} because r* < 1/6.

**Step 3 (model term).** Σ_{n<N} Λ_Q(n)w_q(n) = N Σ_{q'≤Q} μ(q')φ(q')^{−1} Σ_{b mod q', (b,q')=1} ŵ(b/q').
- q' = 1 gives N. q' = 2 gives −N·ŵ(1/2) = −N(1−2q). Together: 2qN.
- For squarefree q' ≥ 3 the odd part q_o of q' is ≥ 3.
  - Pointwise: if ‖t‖ < 1/4 then ‖2t‖ = 2‖t‖, and every iterate 2^jθ (j ≥ 1) has odd denominator q_o, so ‖2^jθ‖ ≥ 1/q_o. Hence each block of ⌈log2 q_o⌉ + 1 consecutive j contains a j with ‖2^jθ‖ ≥ 1/4, where |g| ≤ ρ4 := (q² + (1−q)²)^{1/2} < 1. So |ŵ(b/q')| ≤ ρ4^{⌊(L−1)/(log2 q' + 2)⌋}. For q' ≤ D1 = L^{A'} the total is ≤ D1·ρ4^{L/(A' log2 L + 3)} = O(L^{−A}).
  - Gallagher: for dyadic D0 ∈ [D1, Q], the reduced fractions b/q' with q' ∈ (D0, 2D0] are (4D0²)^{−1}-spaced. Take 2^{b1} ∈ [4D0², 8D0²]. Then |ŵ| ≤ |F_{b1}|. Gallagher's lemma Σ|F(θ_i)| ≤ δ^{−1}∫|F| + ½∫|F'| and Bernstein ‖F'‖_1 ≤ 2π2^{b1}‖F‖_1 give Σ |ŵ(b/q')| ≪ D0²·2^{(r*−1)b1} ≪ D0^{2r*}. With 1/φ(q') ≪ log log D0/D0 the dyadic block contributes ≪ D0^{2r*−1+o(1)}. Summing over D0 ≥ D1 gives ≪ L^{−A'(1−2r*)+o(1)}. Choose A' large.
- Prime powers p^k (k ≥ 2) contribute ≤ max w·N^{1/2}L = N^{1/2+log2(2max(q,1−q))}L, negligible.
∎

## Consequences (PROVED from Theorem A by standard tilting)
1. **Exact large-deviation exponent in the window.** For λ ∈ [0.47713, 0.52287]: #{p < 2^L : s_2(p) ≤ λL} (λ < 1/2), or #{p < 2^L : s_2(p) ≥ λL} (λ > 1/2), equals 2^{L·H(λ) + O(√(L log L))}.
   - Upper bound: Chernoff with z = λ/(1−λ).
   - Lower bound: Theorem A holds uniformly on a compact z-interval, so the z-tilted prime measure has the binomial model's log-MGF up to O(L^{−A}). Exponential Chebyshev at z(1 ± η) concentrates it in λL ± C√(L log L); then un-tilt.
   - For comparison, RH alone gives only the exponent e_RH(λ) < H(λ) (F2 §0.6).
2. Window counts at scale √L follow similarly from complex tilts z = ρe^{iφ} with |φ| ≤ C/√L, where the ℓ¹ rate changes by e^{O(Lφ²)} = O(1). This gives a CLT for s_2(p) under the tilted prime measure, i.e. Drmota–Mauduit–Rivat-type window asymptotics at linear deviation |k − L/2| ≤ 0.0228L, resolution √L. This is HYPOTHESIS-level until the uniformity in φ is written out.

## Limits
- The window is set by (minor-arc exponent) > r*(q). The proof uses 1/6. A sharper GRH major-arc bound with (1+|β|N)^{1/2} would give 1/5 (window to ≈ 0.533). Square-root minor arcs would give 1/2 (window to q* = 0.6797, 68% ones). This is exactly the sup×ℓ¹ barrier from phase 3. The Erdős #10 frontier (q < 0.2368) is out of reach of this proof structure.
- Numerics (CHECKED, L = 26): the ratio Σ_p log p·z^{s_2(p)} / ((2z/(1+z))(1+z)^L) is within 0.13% of 1 for q ∈ {0.45, 0.477, 0.5, 0.52, 0.6, 0.742}. So the asymptotic is plausibly true for all q; only the proof is limited to the window.

---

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
