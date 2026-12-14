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
