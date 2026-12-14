# E5: Theorem 6.14 (tilted-digit PNT) — exact transfer-operator certificates and deductions

Lake project `lean/E5`. Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Build and audit: `./reproduce.sh` (expected axiom output: `axioms.txt`).
Paper: v24 (`sections/growing.tex`), labels `thm:growing-tilt` (6.14), `lem:growing-G` (6.13),
`cor:growing-tilt` (6.15), `cor:growing-clt` (6.16), `prop:fixed-rates` (8.10).
Two versions of Theorem 6.14 occur: **A′** (the earlier version, criterion `r* < 1/5`, window
`[0.46677, 0.53323]`, real tilts) and **A‴** (paper v24, criterion `ρ_{3/2} < 1/2 − p/4 = 1/8`, window
`[0.416, 0.584]`).

Axioms: every theorem prints `[propext, Classical.choice, Quot.sound]` (kernel), except theorems that use
a certificate, which add exactly one compiled-evaluation axiom, `E5.certX_ok._native.native_decide.ax_1_1`:
the run of the verified checker `certOK` on that certificate's data (the A′ deduction uses `certSl_ok`).
No `sorry`, no other axioms. Literature inputs are `def … : Prop` hypotheses, never axioms.

## Definitions (paper notation)
- `E5.g q t = (1 − q) + q·e(t)`, `e(t) = exp(2πit)` (paper's `g`).
- `E5.Bsum q p b v = Σ_{k < 2^b} Π_{i=1}^{b} |g_q((k+v)/2^i)|^p` (paper's `B^{(p)}_b(v)`; `p = 1` is `B_b`, and
  `E5.Bsum_one` rewrites `|g|^1 = |g|`). "`ρ_p(q) < c` with constant `C`" is stated as
  `∃ ρ < c, ∃ C, ∀ q ∈ window, ∀ b, ∀ v ∈ [0,1), Bsum q p b v ≤ C·2^{ρ b}` (paper: `sup_v B^{(p)}_b(v) ≤ C 2^{ρ_p b}`).

## Certificates (Theorem 6.14 step (i), versions A′ and A‴)

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| A′: `r* < 1/5` on `[0.46677, 0.53323]` | ∃ r < 1/5, ∃ C: for all q ∈ [0.46677, 0.53323], b ≥ 0, v ∈ [0,1): `B_b(v) ≤ C·2^{r b}` (`r = log₂ 1.14861290`, `m = 14`) | `E5.rstar_fifth` | native_decide |
| A: `r* < 1/6` on `[0.47713, 0.52287]` | same with `r < 1/6`, `r = log₂ 1.12237256` | `E5.rstar_sixth` | native_decide |
| `r* < 1/4` on `[0.44821, 0.55179]` | same with `r < 1/4`, `r = log₂ 1.18912749` | `E5.rstar_quarter` | native_decide |
| A′ endpoint slack (referee, LDP) | `r* < 1/5` on `[0.46674, 0.53326]`, `r = log₂ 1.14868391` | `E5.rstar_fifth_slack` | native_decide |
| 6.14 (A‴): `ρ_{3/2}(0.584) < 1/8 = 1/2 − p/4` | ∃ ρ < 1/8, ∃ C: for all q ∈ [0.416, 0.584], b, v ∈ [0,1): `B^{(3/2)}_b(v) ≤ C·2^{ρ b}` (`ρ = log₂ 1.09035185`, `m = 13`) | `E5.rho_three_halves` | native_decide |
| 6.14/6.15 endpoint slack | the same on `[0.4159, 0.5841]` (`ρ = log₂ 1.09046127`, `m = 15`) | `E5.rho_three_halves_slack` | native_decide |
| 6.14 step (i): "`r* = ρ₁ < 1/2`" | `r* < 1/2` on `[0.4159, 0.5841]` (`r = log₂ 1.25076884`, `m = 12`); a direct certificate replacing the convexity argument | `E5.rstar_half` | native_decide |

Agreement with the paper's certificates: our `λ` agree with the independent exact computations to the printed digits
(1.1486129, 1.1223726, 1.1891275; p = 3/2: 1.0903518 at m = 13, log₂ = 0.124938 at q = 0.5841, m = 15).

## Kernel-proved machinery

| statement | Lean name | file |
|---|---|---|
| `|g_q(t)|² = 1 − 4q(1−q) sin²(πt)` | `E5.normSq_g` | E5/Defs.lean |
| transfer recursion `B_{b+1}(v) = |g(v/2)|^p B_b(v/2) + |g((1+v)/2)|^p B_b((1+v)/2)`, i.e. `B^{(p)}_b = 𝓛_p^b 1` | `E5.Bsum_succ` | E5/Defs.lean |
| monotonicity in `|q − 1/2|`: for `q₁ ≥ 1/2`, `q ∈ [1 − q₁, q₁]`, every `p ≥ 0`: `B^{(p)}_b(v)` at `q` ≤ at `q₁` (one endpoint certificate covers the window, with uniform constants) | `E5.Bsum_mono_q` | E5/Defs.lean |
| Taylor bounds `sin x ≥ x − x³/6 + x⁵/120 − x⁷/5040`, `cos x ≥ 1 − x²/2 + x⁴/24 − x⁶/720` (x ≥ 0); `3.14159265 < π < 3.14159266` | `E5.sin_ge7`, `E5.cos_ge6`, `E5.pi_lo`, `E5.pi_hi` | E5/Taylor.lean |
| entry bound: if the integer check passes, `sup |g_{q₁}|^p ≤ E/S` over `t` with `sin²(πt) ≥ sin²(π a/2n)` | `E5.entry_bound` | E5/Cert.lean |
| **checker soundness**: if `certOK P E h hLo hHi = true` then for all `q ∈ [1 − q₁, q₁]`, `b`, `v ∈ [0,1)`: `B^{(pa/pb)}_b(v) ≤ (hHi/hLo)·λ^b` | `E5.cert_sound` | E5/Cert.lean |
| `λ^K < 2 ⇒ log₂ λ < 1/K`, `λ^b = 2^{b log₂ λ}` | `E5.rate_of_pow_lt` | E5/Windows.lean |

What the checker verifies (exact integers; `E5/Cert.lean`): with `n = 2^m`, for every `a < n` the entry
`E a` satisfies `E^{2pb}·den^{pa} ≥ S^{2pb}·num^{pa}`, where `num/den = 1 − 4q₁(1−q₁)s²` and `s` is the
rational Taylor lower bound for `sin(π a/(2n))` (sine branch for `a/(2n) ≤ 1/4`, cosine branch otherwise,
clamped at 0); for every row `i < n`, `lamD·(E_i h_{⌊i/2⌋} + E_{n−1−i} h_{⌊(n+i)/2⌋}) ≤ lamN·S·h_i` and
`hLo ≤ h_i ≤ hHi`. The entries and `h` come from an untrusted builder (`E5/Build.lean`: binary search and a
floating-point power iteration); soundness does not depend on it.

Parametric: `Params` takes `m`, `q₁ = qn/qd`, `p = pa/pb`, `S`, `λ = lamN/lamD`; a new window is one
`Params` value and one `native_decide` line.

## Corollary 6.15 (large deviations), modulo Theorem 6.14 for real tilts

Named hypothesis `E5.TiltPNT qlo qhi` (E5/LDP.lean): Theorem 6.14 restricted to real tilts on `[qlo, qhi]`:
for every `A > 0` there is `C` such that for all `L ≥ 1` and all real `z > 0` with `z/(1+z) ∈ [qlo, qhi]`,
`|Σ_{p<2^L prime} (log p)·z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C·L^{−A}·(2z/(1+z))(1+z)^L`.
`s₂(n)` = number of ones in binary (`E5.s2`); `H₂` = binary entropy in bits (`E5.H2 = binEntropy/log 2`).

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.15 (paper v24 window) | If `TiltPNT 0.4159 0.5841` then ∃ C, L₀ such that for all `L ≥ L₀`: for all `λ ∈ (1/2, 0.584]`, `|log₂ #{p < 2^L prime : s₂(p) ≥ λL} − L·H₂(λ)| ≤ C√(L log L)`, and for all `λ ∈ [0.416, 1/2)`, `|log₂ #{p < 2^L prime : s₂(p) ≤ λL} − L·H₂(λ)| ≤ C√(L log L)`. The constant is uniform in `λ`. | `E5.cor_6_15_paper` | kernel, modulo `TiltPNT 0.4159 0.5841` |
| 6.15 (A′ window) | the same for `λ ∈ [0.46677, 0.53323]` modulo `TiltPNT 0.46674 0.53326` | `E5.cor_6_15_Aprime` | kernel, modulo `TiltPNT 0.46674 0.53326` |
| 6.15 (general) | the same for any `[lo, hi] ⊂ (qlo, qhi) ⊂ [2/5, 3/5]` with `lo < 1/2 < hi` | `E5.cor_6_15` | kernel, modulo `TiltPNT qlo qhi` |
| 6.15 upper bound | for `λ ∈ [1/2, 1)`: `#{p < 2^L : s₂(p) ≥ λL} ≤ e^{L h(λ)}` (Chernoff over all integers, the referee's fix); for `λ ∈ (0, 1/2]` the `≤ λL` version | `E5.chernoff_ge`, `E5.chernoff_le` | kernel, unconditional |
| 6.15 lower bound (tilting) | under `TiltPNT`, for large `L` and `λ* ∈ [qlo + 2/√L, qhi − 2/√L]`: `#{p : |s₂(p) − λ*L| ≤ 2√L} ≥ e^{L h(λ*) − 4√L}` | `E5.conc` | kernel, modulo `TiltPNT` |
| aux | Hoeffding for a Bernoulli: `log(1 − λ + λe^η) ≤ λη + η²/8`; `Σ_{n<2^L} z^{s₂(n)} = (1+z)^L` | `E5.hoeffding_bernoulli`, `E5.sum_pow_s2` | kernel |

The proof gives the error `O(√L)` (the tilts `z e^{±η}` with `η = 8/√L` and window `±2√L`), which implies
the paper's `O(√(L log L))`. The tilts use the window up to `q = λ + O(1/√L)`, which is exactly the paper's
endpoint-slack sentence; hence the hypothesis on the slightly larger window `[0.4159, 0.5841]`
(certified by `E5.rho_three_halves_slack`).

## Theorem 6.14, version A′ (real tilts), modulo two named inputs

Named inputs (`E5/Arcs.lean`), stated exactly as used:
- `E5.LemmaG` (paper Lemma 6.13, its stated consequence): ∃ C, for all integers `x ≥ 2`, `1 ≤ q ≤ x`, `a`
  with `gcd(a, q) = 1`, and real `β`:
  `|Σ_{n≤x} Λ(n) e(n(a/q+β)) − (μ(q)/φ(q)) Σ_{n≤x} e(nβ)| ≤ C q^{1/2} x^{1/2} (1+|β|x)^{1/2} log²(qx)`.
- `E5.VaughanMinor` (R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Theorem 3.1): ∃ C, for all
  integers `x ≥ 2`, `q ≥ 1`, `a` with `gcd(a, q) = 1`, and real `θ` with `|θ − a/q| ≤ q^{−2}`:
  `|Σ_{n≤x} Λ(n) e(nθ)| ≤ C (x q^{−1/2} + x^{4/5} + x^{1/2} q^{1/2}) (log x)^4`.

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.14 (A′) | `TiltPNT 0.46674 0.53326`: for every `A > 0` there is `C` such that for all `L ≥ 1` and real `z > 0` with `z/(1+z) ∈ [0.46674, 0.53326]`, `|Σ_{p<2^L} (log p) z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C L^{−A} (2z/(1+z))(1+z)^L`. (The certified window `[0.46677, 0.53323]` plus the paper's endpoint slack.) | `E5.thm_Aprime` | kernel + `native_decide` (certificate), modulo `LemmaG`, `VaughanMinor` |
| 6.15 (A′ window) | Corollary 6.15 for `λ ∈ [0.46677, 0.53323]` (statement of `E5.cor_6_15_Aprime`) | `E5.cor_6_15_Aprime_GRH` | kernel + `native_decide`, modulo `LemmaG`, `VaughanMinor` |
| weighted form | ∃ C, γ < 1: for `L ≥ 16`, `q ∈ [0.46674, 0.53326]`: `|Σ_{n<N} Λ(n) w_q(n) − 2qN| ≤ C N (L+1)^4 γ^{⌊√L⌋}` | `E5.weighted_pnt` | same |
| Step 0 | `Σ_{n<N} w_q(n) e(nθ) = N Π_{j<L} g(2^jθ)`; `Σ_{h<N} |ŵ(h/N)| = B_L(0)` | `E5.fourier_w`, `E5.step0` | kernel |
| Step 2 | `|Σ_{n<N} (Λ − Λ_Q)(n) w(n)| ≤ (Σ_h |ŵ(h/N)|) · sup_θ |S(θ) − S_Q(θ)|` (finite Fourier identity) | `E5.parseval_w`, `E5.step2` | kernel |
| Step 1 | `sup_θ |S(θ) − S_Q(θ)| ≤ K N^{4/5} L^4` for `L ≥ 10`, with `Q = 2^{⌊2L/5⌋}` and Dirichlet parameter `Q′ = 2^{L−⌊2L/5⌋}` (so `QQ′ = N`); major arcs `q₀ ≤ Q` by `LemmaG`, minor arcs `Q < q₀ ≤ Q′` by `VaughanMinor` | `E5.step1` | kernel, modulo both inputs |
| Step 1, model on arcs | `|S_Q(θ) − [q₀ ≤ Q] μ(q₀)/φ(q₀) V(θ − a/q₀)| ≤ 3√(2Q) q₀ + (8A+6)4^A` for `|θ − a/q₀| ≤ 1/(q₀Q′)`, `2Q ≤ Q′` (nearest-fraction argument) | `E5.SQ_approx` | kernel |
| Step 3, model term | `Σ_{n<N} Λ_Q(n) w(n) = N Σ_{r≤Q} μ(r)/φ(r) Σ_{(b,r)=1} ŵ(b/r)`; the `r = 1, 2` terms give exactly `2qN` | `E5.model_sum`, `E5.model_main` | kernel |
| Step 3, small `r` | `|ŵ(b/r)| ≤ ρ₄^{⌊(L−1)/K⌋}` for squarefree `r ≥ 3`, `(b, r) = 1`, `r ≤ 2^K`, `ρ₄ = (q² + (1−q)²)^{1/2}` | `E5.what_pointwise` | kernel |
| Step 3, large `r` | dyadic blocks `(2^t, 2^{t+1}]` bounded by the certificate over the `2^{−2t−2}`-separated reduced fractions, with `1/φ(r) ≤ √2·2^{−t/2}` | `E5.model_tail`, `E5.sum_separated`, `E5.cert_sound_var`, `E5.totient_lower` | kernel |
| prime powers | `Σ_{n<N, n=p^k, k≥2} Λ(n) w(n) ≤ (√N+1)(L+1) L (2q₁)^L` | `E5.PPs_bound` | kernel |

Route changes against the paper's outline (recorded on purpose):
- Step 3 for large moduli: the paper uses Gallagher's lemma, Bernstein's inequality and `‖F_b‖₁ ≪ 2^{(r*−1)b}`.
  Here the same certificate is run with base points that may differ from interval to interval
  (`E5.cert_sound_var`), which bounds `Σ_{x∈X} Π_{j<b} |g(2^jx)|` for every `2^{−b}`-separated `X ⊂ [0,1)`
  (`E5.sum_separated`). This is uniform in `q`, including `q = 1/2`, and needs no derivative bound. With
  `φ(n)² ≥ n/2` the block sum is `≪ D^{2r*−1/2}`, which uses `r* < 1/4` (true on the A′ window).
- `L^{−A}` is reached with `t₁ = ⌊⌊√L⌋/2⌋` (split point `2^{t₁}` of the model sum), giving decay
  `γ^{⌊√L⌋}` for all `A` at once.
- Step 1 uses `Q = 2^{⌊2L/5⌋}`, `Q′ = 2^{L−⌊2L/5⌋}` instead of `N^{2/5}`, `N^{3/5}`.

## Theorem 6.14, version A‴ (paper v24; real tilts), modulo Lemma 6.13 in character form

Named input (`E5/GInput.lean`), stated exactly as the paper's Lemma 6.13 display:
- `E5.LemmaGchar`: ∃ C, for all integers `x ≥ 2`, `1 ≤ q ≤ x`, every Dirichlet character `χ` mod `q`
  (Mathlib `DirichletCharacter ℂ q`), and real `β`:
  `|Σ_{n≤x} Λ(n) χ(n) e(nβ) − δ_χ Σ_{n≤x} e(nβ)| ≤ C x^{1/2} (1+|β|x)^{1/2} log²(qx)`, with `δ_χ = 1` for the
  principal character and `0` otherwise. (Vaughan's bound is not used for A‴, as in the paper.)

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.14 (A‴) | `TiltPNT 0.4159 0.5841`: for every `A > 0` there is `C` such that for all `L ≥ 1` and real `z > 0` with `z/(1+z) ∈ [0.4159, 0.5841]`, `|Σ_{p<2^L} (log p) z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C L^{−A} (2z/(1+z))(1+z)^L` (the certified window `[0.416, 0.584]` with the paper's endpoint slack) | `E5.thm_A3` | kernel + `native_decide` (certificates `certF_ok`, `certG_ok`), modulo `LemmaGchar` |
| 6.15 (v24 window) | Corollary 6.15 for `λ ∈ (1/2, 0.584]` and `λ ∈ [0.416, 1/2)` (statement of `E5.cor_6_15_paper`) | `E5.cor_6_15_v24` | same, modulo `LemmaGchar` only |
| 6.14 (A′) from A‴ | `TiltPNT 0.46674 0.53326` from `LemmaGchar` alone | `E5.thm_Aprime_of_A3` | same |
| weighted form | ∃ C: for `L ≥ 40`, `q ∈ [0.4159, 0.5841]`: `|Σ_{n<N} Λ(n) w_q(n) − 2qN| ≤ C N (L+1)^4 γ₃^{⌊√L⌋}`, `γ₃ < 1` | `E5.weighted_pnt3` | same |
| step (iii), residues | `Σ_{u unit} |C(u) − ψ(1)/φ(q)|² = φ(q)^{−1} Σ_{χ≠1} |ψ(χ)|²` (orthogonality of characters, both ways) and its bound | `E5.res_variance` | kernel |
| Ramanujan sum | `Σ_{b<q, (b,q)=1} e(ab/q) = μ(q)` for `(a,q) = 1` | `E5.ramanujan` | kernel |
| decomposition | `Σ_{(n,q)=1} c(n) e(an/q) = μ(q)/φ(q)·ψ(1) + Σ_b e(ab/q)(C(b) − ψ(1)/φ(q))` | `E5.decomp` | kernel |
| step (iii), mean square over `a` | `Σ_a |E(a/q + β)|² ≤ 8q M̃²` and the same for `∂_β E` with `M̃ ↦ 4πx M̃` (partial summation of Lemma 6.13 at every `m ≤ x`) | `E5.meansq_fA`, `E5.meansq_fD` | kernel, modulo `LemmaGchar` |
| Gallagher's Sobolev inequality | `g(x) ≤ (b−a)^{−1}∫_a^b g + ∫_a^b |g'|`, and its sum over grid points | `E5.gallagher_pt`, `E5.gallagher_grid`, `E5.cluster_gallagher` | kernel |
| global mean square / sup | `Σ_{h<N} |E(h/N)|² ≤ K N² L^5`, `sup_h |E(h/N)|² ≤ K N (Q_D + N/Q_D) L⁴` | `E5.Grid.sumE2`, `E5.Grid.supE2` | kernel, modulo `LemmaGchar` |
| missing main terms | `Σ_h ([q₀ > Q_m] |V(β_h)|/φ(q₀))³ ≤ K N³ L² Q_m^{−0.97}` | `E5.Grid.sum_Vt_cubes` | kernel |
| Hölder | `(Σ fg)³ ≤ (Σ f^{3/2})² Σ g³` | `E5.holder3` | kernel |
| pointwise decomposition | `|S − S_Q|(h/N) ≤ |E| + (L+1)³ + 1 + (3√(2Q_m)q₀ + (8A+6)4^A) + [q₀ > Q_m] |V(β)|/φ(q₀)` | `E5.delta_bound`, `E5.Grid.delta_pt` | kernel |

Parameters: `Q_D = 2^{⌊L/2⌋−2}` (Dirichlet), `Q_m = 2^{⌊8L/25⌋}` (model), `p = 3/2`.
`φ(n) ≥ c_ε n^{1−ε}` is `Erdos10.Totient.totient_ge`, copied verbatim from the E6 project (`E5/Totient.lean`),
used with `ε = 1/100` (missing main terms) and `ε = 1/10` (model tail).

Route changes against the paper's outline (recorded on purpose):
- The classes `C(Q₀, B)` are not used. One global Hölder inequality over all grid points suffices:
  `Σ_h |ŵ(h/N)| |E| ≤ (Σ|ŵ|^{3/2})^{2/3} (sup|E| · Σ|E|²)^{1/3} ≪ N^{2ρ/3}(N^{3/4} N² L^5)^{1/3}`, which is `< N` exactly
  when `ρ_{3/2} < 1/8` (here: `λ^8 < 2` for the certified `λ = 1.09046127`). This is the paper's binding vertex
  `(t, u) = (1/2, 0)`; the other classes only have slack in the paper's computation.
- `Σ_h |ŵ(h/N)|^{3/2} = B^{(3/2)}_L(0)` is used directly (`E5.step0_p`), so no `L^p` Bernstein inequality is needed.
- The missing main terms (`q₀ > Q_m`) are bounded with the same Hölder inequality, which needs
  `Q_m = N^{δ'}` with `0.258 < δ' < 0.338`; `δ' = 8/25`.
- The `(n, q₀) > 1` prime powers are bounded by `(L+1)³` per point and summed with the `ℓ¹` certificate
  (`r* < 1/2`, `E5.rstar_half` data).

## Section 4: integers that need four powers

Named inputs:
- `E5.Lower.StewartCyclotomic` (`E5/Lower47Supply.lean`, Stewart, *On divisors of Lucas and Lehmer numbers*, Theorem 1):
  eventually `Φ_d(2)` has a prime divisor greater than `d exp(log d / (104 log log d))`.
  The exact order `ord_q(2) = d` follows from the cyclotomic root lemma and `q > d`.
- `Erdos10.BrunTitchmarsh` (`E5/BrunTitchmarsh.lean`, the shared Montgomery–Vaughan form, vendored verbatim):
  `π(x+y; q, a) − π(x; q, a) ≤ 2y/(φ(q) log(y/q))` for `(a, q) = 1`, `y > q`.
- `E5.Lower.DirichletRecip`: for `(a, q) = 1` the primes `ℓ ≡ a (mod q)` have divergent reciprocal sum
  (Dirichlet). (Mathlib has the non-summability of `Σ log p / p` on the class, not of `Σ 1/p`.)
  **Now proved** (`E5.dirichletRecip`) from Mathlib's `ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`:
  a bounded reciprocal sum would make the tail beyond some `K` smaller than `φ(q)^{−1}/4`, and `log n ≤ (2/(x−1)) n^{(x−1)/2}`
  then bounds the L-series by `G + φ(q)^{−1}/(2(x−1))`, contradicting the lower bound `φ(q)^{−1}/(x−1) − C` as `x → 1⁺`.
- `E5.Lower.HongIneq`: inequality (3.1) of Hong (2022) for `γ = ±(1+i)`: for `n ≥ n₀` some prime ideal of `ℤ[i]`
  dividing `Φ_n(γ)` lies over a rational prime `P > n exp(0.0001 log n / log log n)`.
- `E5.Lower.Schinzel`: Schinzel's lemma (Hong 2022, Prop. 2.4(2)) for `γ = ±(1+i)`: a prime ideal dividing
  `Φ_n(γ)` that is not a primitive divisor of `γ^n − 1` lies over a rational prime dividing `n`, for `n ≥ 8`
  (Hong's range `n ≥ 2^{d+1}`, `d = 2`).

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 4.2 (i) | `F_s ∣ 2^a + 2^{a + 2^s u}` for odd `u` | `E5.Lower.fermat_dvd` | kernel |
| 4.2 (ii) | a prime `γ ∣ F_s` has `ord_γ(2) = 2^{s+1}` and `γ ≡ 1 (mod 2^{s+1})` | `E5.Lower.fermat_prime_order` | kernel |
| 4.2 (iii) | `Π_{s<m} F_s = 2^{2^m} − 1` | `E5.Lower.prod_fermat` | kernel |
| 4.5 | `{N(1−g^m), N(1−(−g)^m)} = {A⁻_m, A⁺_m}` (`g = 1+i`, `m` odd); `A⁻A⁺ = 2^{2m}+1`; the halves are coprime | `E5.Lower.halves_norms`, `halves_mul`, `halves_coprime` | kernel |
| 4.5 (primitive divisors) | a maximal ideal `𝔓` of `ℤ[i]` that is a primitive divisor of `(εg)^m − 1` (`m` odd, `ε = ±1`) has `|ℤ[i]/𝔓| = p` prime, `p ∈ 𝔓`, `ord_p(2) = 4m`, `p ≡ 1 (mod 4)`, `p ∣ N(1−(εg)^m)` | `E5.Lower.primitive_prime` | kernel |
| 4.6 | for odd `m ≥ n₀` each half `A^±_m` has a prime factor `q` with `ord_q(2) = 4m` and `q > m exp(0.0001 log m / log log m)` | `E5.Lower.second_prime` | kernel, modulo `HongIneq`, `Schinzel` |
| 2.x (iii) parity | `n ≡ 31 (mod 32)` not represented at budget 2 ⇒ `n+1` not represented at budget 3 | `E5.Lower.successor_not_rep` | kernel |
| 4.7 | the odd two-power exceptions and the even budget-three exceptions up to `x` each number at least `c x exp(−(32/9+η)(log log log x / log log x) log x)` for all sufficiently large `x` | `E5.thm_4_7` (files `E5/Lower47*.lean`) | kernel, modulo `StewartCyclotomic`, `HongIneq`, `Schinzel`, `BrunTitchmarsh` |
| 4.8 | for each `b ≥ 4` there are `c > 0` and arbitrarily large `X` with `#{n ∈ [X, 2X] : n ≡ 31 (mod 32), n ≠ p + (≤ 2 powers of 2)} ≥ c X^{1−1/b}` | `E5.Lower.prop_4_8`; `E5.prop_4_8_BT` | kernel, modulo `BrunTitchmarsh` only (`DirichletRecip` is now proved: `E5.dirichletRecip`) |
| 4.8 (ingredients) | `W₀/φ(W₀) ≤ e⁶` for `W₀ = 2^{2^j} − 1` (reciprocal sums of prime factors of Fermat numbers); quadratic-residue facts for `ℓ ≡ −1 (mod A)` (Jacobi reciprocity) | `E5.Lower.W0_ratio`, `good_u_sq`, `good_order_odd` | kernel |

Notes on 4.8: the averaging over residue choices is an exact double count (no probability language);
Brun–Titchmarsh is applied in the shared form with `x = 0`, `y = 2X`, which needs only `W < 2X`.

## Corollary 6.16 (tilted central limit theorem), modulo Theorem 6.14 for complex tilts

Named input (`E5/Clt.lean`): `E5.TiltPNTc qlo qhi`, the complex-tilt statement of Theorem 6.14: for every
`A > 0` and `C₀ > 0` there is `C` with `|Σ_{p<2^L} (log p) z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C L^{−A} |(2z/(1+z))(1+z)^L|`
for `z = ρ e^{iφ}`, `ρ/(1+ρ) ∈ [qlo, qhi]`, `|φ| ≤ C₀/√L`, `L ≥ 1`.

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.16 (modulo TiltPNTc) | for `q ∈ [0.416, 0.584]`, `z = q/(1−q)`, `a ≤ b`: `(Σ_{p<2^L, Lq + a σ_L ≤ s₂(p) ≤ Lq + b σ_L} (log p) z^{s₂(p)}) / ((2z/(1+z))(1+z)^L) → Φ(b) − Φ(a)`, `σ_L = √(Lq(1−q))`, `Φ(b) − Φ(a)` written as `gaussianReal 0 1 [a, b]` | `E5.cor_6_16` | kernel, modulo `TiltPNTc 0.4159 0.5841` |
| (proof) | characteristic functions of the tilted laws converge to `e^{−u²/2}` | `E5.charFun_tendsto`, `E5.tendsto_gam` | kernel, modulo `TiltPNTc` |

The deduction uses Mathlib's Lévy continuity theorem (`ProbabilityMeasure.tendsto_iff_tendsto_charFun`) and the
portmanteau theorem; the expansion `e^{−iqφ}(1 − q + q e^{iφ}) = 1 − q(1−q)φ²/2 + O(|φ|³)` is proved from the
third-order exponential bound.

## Theorem 6.14 for complex tilts, and Corollary 6.16 modulo Lemma 6.13 only

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.14 (complex tilts) | `TiltPNTc 0.4159 0.5841`: for every `A, C₀ > 0` there are `C, L₀` with `|Σ_{p<2^L} (log p) z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C L^{−A} |(2z/(1+z))(1+z)^L|` for all `L ≥ L₀`, `z = ρe^{iφ}`, `ρ/(1+ρ) ∈ [0.4159, 0.5841]`, `|φ| ≤ C₀/√L` | `E5.thm_A3c` | kernel + `native_decide` (certificates), modulo `LemmaGchar` |
| 6.16 | the tilted central limit theorem (statement of `E5.cor_6_16`) | `E5.cor_6_16_GRH` | same, modulo `LemmaGchar` only |
| (certificates) | perturbed certificate: if `0 ≤ F ≤ |g_{q₁}|^p + η` is 1-periodic, `Σ_k Π_i F((k+u_k)/2^{i+1}) ≤ 2^m (h_max/h_min)(λ + 2η h_max/h_min)^b`; with `F = |g(·+ψ)|^p`, `η = 2πp|ψ|` | `E5.cert_sound_F`, `E5.sum_whatT_le`, `E5.sum_separatedT`, `E5.twist_le` | kernel |
| (Fourier) | `Σ_n w(n) e(ψ s₂(n)) e(nθ) = N Π_j g(2^jθ + ψ)`; Parseval; model main term `2q e(ψ) g(ψ)^{L−1}` | `E5.fourier_wT`, `E5.parseval_wT`, `E5.model_mainT` | kernel |
| (weighted) | `‖Σ_{n<N} Λ(n) w(n)e(ψ s₂(n)) − N·2q e(ψ) g(ψ)^{L−1}‖ ≤ C N (L+1)^4 γ^{⌊√L⌋}` for `|ψ| ≤ D₀/√L`, `L ≥ L₁` | `E5.weighted_pnt3T` | kernel + certificates, modulo `LemmaGchar` |

Route for complex tilts (matches the paper's outline, step (i) and (iv)): the twist `e^{iφ s₂(n)}` turns `ŵ` into
`Π_j g(2^jθ + ψ)`, `ψ = φ/2π`; `|g(t+ψ)|^p ≤ |g(t)|^p + 2πp|ψ|` raises the certified eigenvalue to
`λ + 2·2πp|ψ|·h_max/h_min`, which for `|ψ| ≤ D₀/√L` and `L` large stays below `λ₊` (`1.0905` for `p = 3/2`, `λ₊^8 < 2`;
`1.252` for `p = 1`). The pointwise decay uses `|g(t+ψ)| ≤ |g(t)| + 2π|ψ|` at the good positions (bound `0.8`).
The main term is `(2z/(1+z))(1+z)^L`, and `|g(ψ)|^{L−1} ≥ e^{−π²D₀²}` keeps it away from `0` (the statement is for
`L ≥ L₀`: at small `L` the main term can vanish, e.g. `z = −1`).

## Proposition 8.10 (level-set rates), certified one-sided version

`U_L(α) = Σ_{a=1}^{L} e(2^a α)`; `levelSet L λ = {α ∈ [0,1) : |U_L(α)| ≥ λL}` (Lebesgue measure).

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 8.10, rates | for `λ = 0.5, 0.6, 0.7, 0.72, 0.8`: `|levelSet L λ| ≤ C·2^{−J L}` for all `L`, with `J = 0.2551, 0.3565, 0.4741, 0.4997, 0.6105` (each the paper's value minus `0.005`); also `λ = 0.73`, `J = 0.5125` | `E5.prop_8_10` (`E5.level_rate05` … `E5.level_rate073`) | kernel + `native_decide` (196 box certificates) |
| 8.10, "Consequently" | under the named GRH sup bound `GRHsup T` (`sup_α |T_L(α)| ≤ C X^{3/4}(L+1)²`, `X = 2^L`): for all large `L` and every `λ ≥ 0.73`, `∫_{levelSet L λ} |T_L|² ≤ X^{1−1/100}` | `E5.prop_8_10_consequently` | kernel + `native_decide`, modulo `GRHsup` |
| 8.10, four-digit values | `I(λ) = 0.2601, 0.3615, 0.4791, 0.5047, 0.6155`, `λ_{1/2} = 0.71634`, slope `≈ 1.28` | — | stays **Checked** (numerical); only the one-sided bounds above are formalized. Independent recomputation: certified upper-envelope rates at `n = 1024` intervals, `φ = 0`, are `0.25963, 0.36106, 0.47869, 0.50435, 0.61517`; the midpoint discretization at `n = 4096` gives `0.26012, 0.36152, 0.47910, 0.50475, 0.61549`, matching the paper |

Route (`E5/Fixed/`): Chernoff with phase boxes instead of a phase net. For each box `[φ_a, φ_b]` of the phase of
`U` and `F(y) = exp(t·max_{φ∈box} cos 2π(y − φ))`, `exp(t|U(α)|) ≤ Π_{a=1}^{L} F(2^a α)` on the box set
(`E5.box_prod_ge`). Markov's inequality at one witness point per dyadic interval of length `2^{−L−1}`
(`E5.volume_le_witness`, no measurability needed) and the transfer-operator certificate for `F`
(`E5.certX_sound`, non-symmetric entries, `E5.cert_sound_gen`) give `|box set| ≤ K (λ_c/2 · e^{−tλ})^L`. The
checker verifies `λ_c/2 ≤ T_8(tλ − J·0.6931471808)`, i.e. `(λ_c/2)e^{−tλ} ≤ 2^{−J}` (`E5.rate_sound`), and that
the boxes cover the circle (`E5.cover_sound`). Entries use the rational `sin` lower bounds of `E5/Cert.lean`,
`cos 2πs = 1 − 2 sin² πs` and `exp(−x) ≤ 1/T_8(x)`; `e^t ≤ eN/eD` is checked through `Real.exp_bound`.

## Section 6: prescribed digits (6.10, 6.11) and the congruence refinement (6.12), v46 statements

Named inputs:
- `E5.Transfer.PrescribedDigits c` (Bourgain 2015, Swaenepoel 2020): uniformly over `M`-bit cylinders `C` with
  digit `0` and the top digit prescribed equal to `1` and at most `cM` prescribed digits, `C` contains
  `(1 + o(1))·2|C|/log 2^M` primes (stated with `|·| ≤ ε·main` for `M ≥ M₀(ε)`).
- `E5.Cyl.GRHpow2` (GRH for the Dirichlet `L`-functions modulo `2^K`): `|ψ(x; 2^K, b) − x/φ(2^K)| ≤ C x^{1/2} log² x`
  for odd `b`, uniformly in `2^K ≤ x`.
- `E5.Refined.PoorPairs ϑ κ` (Proposition 6.12's own premise, "the class-averaged second moment that GRH gives"):
  with `L = ⌊log₂ n⌋`, `l = ⌊ϑL⌋`, `j = ⌊κL⌋`, `L' = ⌊(1−ϑ)L⌋ − 3`, some `c₀ > 0` and every `ε > 0`: for large `n` at
  most `2^{(1−2ϑ+2κ+ε)L}` pairs `(s, t)`, `s < 2^{L'}`, `t < 2^j`, have fewer than `c₀ 2^{l−j}/L` primes
  `p ∈ (n − 2^l(s+1), n − 2^l s]` with `p ≡ n − t (mod 2^j)`. (Its derivation from GRH via Selberg's mean value per
  character is not formalized.)
- `E5.Cyl.GRHchar2` (the same, character form): `|ψ(x, χ) − δ_χ x| ≤ C x^{1/2} log² x` for every Dirichlet character
  `χ` modulo `2^K`, uniformly in `2^K ≤ x` (`δ_χ = 1` for the principal character).

| paper item | English statement (as formalized) | Lean name | status |
|---|---|---|---|
| 6.10 (borrow rule) | for `p ≤ n`: `(n−p)_i = n_i ⊕ p_i ⊕ b_i`, `b_0 = 0`, `b_{i+1} = b_i` if `n_i = p_i` else `p_i` (Lemma barriers-borrow, the part used) | `E5.Transfer.testBit_sub`, `bor_succ`, `bor_zero` | kernel |
| 6.10 (cylinder) | with the helper bits `p_{s−1} = 1 − n_{s−1}` at run starts `s ≥ 2`, `p_0 = p_{L−2} = 1` and `p_k = n_k ⊕ v_k ⊕ b_k` on `T`, every `p ≤ n` in the cylinder has `(n−p)_i = v_i` on `T`; `|cyl| = 2^{M−|P|}` | `E5.Transfer.digits_forced`, `card_cyl` | kernel |
| 6.10 (main) | for `ε > 0` and large `L`, `2^{L−1} ≤ n < 2^L`, `T ⊆ [1, L−3]` with `ρ` maximal runs, `|T|+ρ+2 ≤ c(L−1)`, any `v`: at least `(1−ε)·2^{L−1−|T|−ρ−2}·2/log 2^{L−1}` primes `p ∈ [2^{L−2}, 2^{L−1})` have `(n−p)_i = v_i` on `T` (the lower bound is what the paper uses) | `E5.Transfer.transfer` | kernel, modulo `PrescribedDigits c` |
| 6.10 (consequence) | for `c ∈ (0,1)` admissible, `δ > 0` and every large `n`: some prime `p ≤ n` has `wt(n−p) ≤ ((1−c)/2 + δ) log₂ n`, i.e. `f(n) ≤ ((1−c)/2 + o(1)) log₂ n` (free-position injection `E5.Transfer.free_inj`, E4's binomial tail) | `E5.Transfer.transfer_weight` | kernel, modulo `PrescribedDigits c` |
| 6.11 (main count) | a cylinder of `L`-bit integers with digit `0` and the top digit `1` whose free positions contain `[K, K+h) ⊆ [1, L−2]`, `h ≥ L/2 + 4 log₂ L`: `|#primes − 2|C|/(L log 2)| ≤ (C₁/L)·2|C|/(L log 2)` | `E5.Cyl.cylinder_count` | kernel, modulo `GRHpow2` |
| 6.11 (generalization) | the same count whenever `h + F_below/2 ≥ L/2 + 3 log₂ L`, `F_below = K − #(P ∩ [0,K))` the free positions below the block in any pattern, the digits above the block arbitrary (orthogonality `psiAP_chars`, Parseval over characters `parseval_chars`, Cauchy–Schwarz: error `|B'|^{1/2} C x^{1/2} log² x`, `sumB_bound`); the paper's constant `C₀` can be taken `0` | `E5.Cyl.cylinder_count_gen` | kernel, modulo `GRHchar2` |
| 6.11 (first consequence) | for `ε > 0` and all large `L` there is a prime `p ∈ [2^{L−1}, 2^L)` with at least `(3/4 − ε)L` ones | `E5.Cyl.many_ones` | kernel, modulo `GRHpow2`; **the paper states the error as `O(log L/L)`, the argument gives only `O(√(log L/L))`** (see note below) |
| 6.11 (second consequence) | for `ε > 0` and every large `n`: some prime `p ≤ n` has `wt(n−p) ≤ (1/4 + ε) log₂ n` (two-run transfer: the free block `[1, 1+h)`, the helper bit `1+h`, zeros of `n−p` on `[h+2, L−3]`, binomial tail on the block) | `E5.Cyl.f_quarter` | kernel, modulo `GRHpow2` |
| 6.12 (the method succeeds) | for feasible `(ϑ, κ, u, γ, η)` (`(1−ϑ)H₂(u)+κH₂(γ) > 1−2ϑ+2κ`), every `ε > 0` and all large `n`: some prime `p ≤ n` has `wt(n−p) ≤ (u(1−ϑ) + (1/2+η)(ϑ−κ) + γκ + ε) log₂ n` (bits `wt(n−p) = wt(s)+wt(t)+wt(r')`, `pair_decomp`; the binomial step in a rich pair, `rich_pair`; `|S'||T| = 2^{((1−ϑ)H₂(u)+κH₂(γ)−o(1))L}` beats the poor pairs) | `E5.Refined.refined_method` | kernel, modulo `PoorPairs ϑ κ` |
| 6.12 (neutrality) | the refined method (`0<κ<ϑ<1/2`, `u ∈ (0,1/2]`, `γ ∈ [0,1/2]`, `η > 0`, `(1−ϑ)H₂(u)+κH₂(γ) > 1−2ϑ+2κ`, cost `u(1−ϑ)+(1/2+η)(ϑ−κ)+γκ`) and the unrefined one (Theorem 6.6) reach exactly the same costs | `E5.neutral_costs` (`refined_to_unrefined`, `refine_any_kappa`) | kernel |
| 6.12 (infimum) | the infimum of the refined cost is exactly `c_RH = 1/2 − 1/(2 log₂(2+√3))`, not attained | `E5.refined_isGLB`, `E5.refined_cost_gt` | kernel (E4's optimization `E4.cRH_le_cost`, `cost_eq_cRH_iff`, `cRH_lt_cost_of_admissible`, `exists_admissible_cost_lt`, vendored verbatim in `E5/Vendor/`) |
| 6.12 (degenerate optimum) | every `κ ∈ (0, 1/2−ϑ')` with `γ = u` reproduces any unrefined tuple at the same cost; `γ ≠ u` strictly loses room in the constraint (strict concavity of `H₂`) | `E5.refine_any_kappa`, `E5.mix_lt` | kernel |

Note on 6.11 (first consequence). The cylinder with ones outside a free block of length `h = L/2 + O(log L)`
guarantees only `L − h` ones; the rest must come from the block. The main count gives `≍ |C|/L` primes, while
`≈ |C| e^{−2s²/h}` members have block weight below `h/2 − s`, so a prime with block weight `≥ h/2 − s` is forced
only for `s ≍ √(h log L)`. This gives the proportion `3/4 − O(√(log L/L))`, not `3/4 − O(log L/L)` as stated; the
limit `3/4` and the main theorem are unaffected. Formalized in the form "for every `ε > 0`, eventually `≥ 3/4 − ε`".

## Not formalized (named inputs kept)
The derivation of `PoorPairs` from GRH (Selberg's mean value per character modulo `2^j`, class averaging,
Chebyshev) is kept as a named input. (Theorem 6.1 and Lemmas 6.2–6.4 are formalized elsewhere.)
