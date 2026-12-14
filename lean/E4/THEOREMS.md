# Erdős #10, Lean cluster E4: the RH bound (paper v22/v23, §6.2) and zero invariance (§10)

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (shared pin). No `sorry`, no new
axioms, no `native_decide`. Every theorem below: `#print axioms` = `[propext, Classical.choice,
Quot.sound]` (full output in `axioms.txt`). The two numeric certificates `pell_upper`, `pell_lower`
(exact integer comparisons with ~1,800-digit numbers) are checked by the kernel (`decide +kernel`).

## The named input

`E4.SelbergMeanValue` (file `E4/Selberg.lean`):
`∃ C X₀, ∀ X h, X₀ ≤ X → 1 ≤ h → h ≤ X → ∫ x in X..2X, (ψ(x+h) − ψ(x) − h)² ≤ C·h·X·(log X)²`,
with `ψ` = Mathlib's `Chebyshev.psi`. This is exactly the paper's input
"`∫_X^{2X}(ψ(x+h)−ψ(x)−h)² dx ≪ hX log² X` (1 ≤ h ≤ X)" (Selberg 1943 under RH; uniform form
Saffari–Vaughan 1977). It is a hypothesis, not proved.

`E4.SelbergGapSquares` (file `E4/Gaps.lean`): `∃ C X₀, ∀ X ≥ X₀, Σ_{p ≤ X prime} (p⁺ − p)² ≤ C·X·(log X)³`,
`p⁺` the next prime (Selberg 1943, under RH). Input of Thm 6.8.

`rh/` (project `E4RH`, same pin, built on PrimeNumberTheoremAnd 471f10c8 for the zero definitions
`riemannZeta.zeroes_rect`, `riemannZeta.order`, `riemannZeta.zeroes_sum`) derives the mean value
from RH and two classical unconditional inputs, stated with citations in `rh/E4RH/Inputs.lean`
(S1 is then proved under RH, see the table):
- `E4RH.LocalZeroCount` (S1): `∃ A, ∀ T, Σ_{0<β<1, T≤γ≤T+1} m_ρ ≤ A log(|T|+2)` (Titchmarsh 9.2).
- `E4RH.TruncatedExplicitFormula` (S4): `∃ C, ∀ x ≥ 2, T ≥ 2,
  |ψ(x) − x + Σ_{0<β<1, |γ|≤T} m_ρ x^ρ/ρ| ≤ C (x log²(xT)/T + log x)` (Davenport Ch. 17;
  Montgomery–Vaughan Thm 12.5).
The derivation gives `(log X)^4` instead of Selberg's `(log X)^2` (direct double sum over zeros,
`1/(1+|γ−γ'|)` kernel); any fixed power suffices for Thm 6.6.

## Results

| paper label | statement as formalized | Lean name | file | status |
|---|---|---|---|---|
| Thm 6.6 `thm:growing-rh` | ∀ ε>0 ∃ n₀ ∀ n ≥ n₀ ∃ prime p, 7n/8 < p ≤ n, wt(n−p) ≤ (c_RH+ε)·log₂ n; `c_RH = 1/2 − 1/(2 log₂(2+√3))`, `wt` = number of binary ones (`wt_eq_digits_sum`: = digit sum in base 2) | `E4.growing_rh` | E4/Main.lean | Lean, modulo `SelbergMeanValue` |
| Thm 6.6, RH form | same, with hypotheses `RiemannHypothesis → SelbergMeanValue` (Selberg's theorem) and Mathlib's `RiemannHypothesis` | `E4.growing_rh_of_RH` | E4/Main.lean | Lean, modulo Selberg's implication RH ⇒ mean value |
| Thm 6.6, "0.2369 log₂ n" | every large n: prime p ∈ (7n/8, n], wt(n−p) ≤ 0.2369·log₂ n | `E4.growing_rh_02369` | E4/Main.lean | Lean, modulo `SelbergMeanValue` |
| Thm 6.6, closed form / optimization | for all u ∈ (0,1/2): `c_RH ≤ 1/2 − (1/2−u)/(2 − H₂(u))` | `E4.cRH_le_cost` | E4/Optim.lean | Lean (kernel) |
| Thm 6.6, unique minimizer | equality iff `u = u* = (2−√3)/4`; attained at u* | `E4.cost_eq_cRH_iff`, `E4.cRH_eq_cost_uStar` | E4/Optim.lean | Lean (kernel) |
| Thm 6.6, `u*(1−u*) = 1/16`, ϑ* | `uStar_mul_one_sub`; `ϑ* = 1 − 1/(2−H₂(u*)) = 1 − 2/(√3 log₂(2+√3))` | `E4.uStar_mul_one_sub`, `E4.thetaStar_eq` | E4/Main.lean, E4/Optim.lean | Lean (kernel) |
| Thm 6.6, the method's infimum | every admissible (ϑ,c) (0<ϑ<1/2, 0<c≤1/2, (1−ϑ)H₂(c) > 1−2ϑ) has cost ϑ/2+(1−ϑ)c > c_RH; costs < c_RH+ε are admissible | `E4.cRH_lt_cost_of_admissible`, `E4.exists_admissible_cost_lt` | E4/Optim.lean | Lean (kernel) |
| numerics | `6040/3179 < log₂(2+√3) < 6059/3189`; `0.2368 < c_RH < 0.2369`; `1 − c_RH = 1/2 + 1/(2 log₂(2+√3)) > 0.76316` | `E4.lt_lg3`, `E4.lg3_lt`, `E4.cRH_bounds`, `E4.one_sub_cRH` | E4/Optim.lean | Lean (kernel; `decide +kernel` on integers) |
| Cor 6.7(i) `cor:growing-ones`, many ones | ∀ ε>0 ∃ L₀ ∀ L ≥ L₀ ∃ prime p, 2^(L−1) ≤ p < 2^L, wt(p) ≥ (1/2 + 1/(2 log₂(2+√3)) − ε)·L | `E4.many_ones` | E4/Main.lean | Lean, modulo `SelbergMeanValue` |
| Cor 6.7(i), 76.316% | every large L: an L-bit prime with ≥ 0.76316·L ones | `E4.many_ones_76316` | E4/Main.lean | Lean, modulo `SelbergMeanValue` |
| Thm 6.6, any log power | same conclusion from the mean value with (log X)^k, any fixed k (`SelbergMeanValueK k`) | `E4.growing_rhK` | E4/Main.lean | Lean, modulo `SelbergMeanValueK k` |
| Thm 6.6 in terms of f(n) | `f(n) = min_{p≤n prime} wt(n−p)` (`E4.budget`); f(n) ≤ (c_RH+ε) log₂ n for large n; `budget_le_iff` | `E4.budget_le_rh` | E4/Gaps.lean | Lean, modulo `SelbergMeanValue` |
| Thm 6.8 `thm:growing-gaps` | ∃ C X₀ ∀ X ≥ X₀ ∀ k: E_k(X) ≤ C·X·(log X)³/2^k, `E_k(X) = #{2≤n≤X : f(n)>k}` (`E4.Ek`) | `E4.growing_gaps` (counting step `E4.Ek_le_gap_sum`: E_k(X)·2^k ≤ Σ_{p≤X}(p⁺−p)²) | E4/Gaps.lean | Lean, modulo `SelbergGapSquares` |
| Thm 6.6 from RH + S1 + S4 | Thm 6.6 assuming Mathlib's `RiemannHypothesis`, `LocalZeroCount` (S1) and `TruncatedExplicitFormula` (S4) | `E4RH.growing_rh_classical`, `E4RH.growing_rh_classical_02369` | rh/E4RH/Main.lean | Lean, modulo RH + S1 + S4 |
| Selberg's mean value, derived | RH + S1 + S4 ⇒ `SelbergMeanValueK 4` | `E4RH.selberg_of_RH` | rh/E4RH/Assembly.lean | Lean, modulo RH + S1 + S4 |
| S1 under RH | `RiemannHypothesis → LocalZeroCount` (Jensen's inequality on disks around 3+i(T+½); `|ζ(s)| ≤ 2+4|s|` on Re s ≥ ¼ from the Euler–Maclaurin formula; `|ζ(3+it)| ≥ 1/(14+8|t|)` from the 3-4-1 inequality) | `E4RH.localZeroCount_of_RH` (`zeta_upper`, `zeta_lower`, `jensen_count`, `count_le`) | rh/E4RH/ZeroCount.lean | Lean, modulo RH |
| Thm 6.6 from RH + S4 | Thm 6.6 assuming `RiemannHypothesis` and S4 | `E4RH.growing_rh_S4`, `E4RH.growing_rh_S4_02369`; mean value `E4RH.selberg_of_RH_S4` | rh/E4RH/Main.lean | Lean, modulo RH + S4 |
| Thm 6.6, RH discharged (bridge) | Thm 6.6 assuming only S4; RH from grh-lean's `riemannHypothesis` | `E4Bridge.growing_rh_mod_S4`, `…_02369` (also `…_mod_classical` with S1 as hypothesis) | bridge/ (grh-lean pin) | Lean, modulo S4 (separate build on Lean 4.35.0 / Mathlib 56a00585 / PNT+ a4fb698) |
| S1, unconditional (bridge) | `LocalZeroCount` | `E4Bridge.localZeroCount` | bridge/ | Lean (RH from grh-lean) |
| truncated Perron for ψ (S3) | `|ψ(x) − (1/2πi)∫_{2−iT}^{2+iT} −ζ'/ζ(s) x^s/s ds| ≤ K x²(x+1)/(πT) + 2 log(x+1)(1 + 4 log(T+1)/π)`, x ≥ 2, T ≥ 1 | `E4RH.psi_perron_bound` (kernel: `perron_gt`, `perron_lt`, `perron_triv`) | rh/E4RH/Perron.lean | Lean (kernel) |
| Landau's lemma (S2) | `|ζ'/ζ(z+s₀) − Σ_{|ρ−s₀|≤19/20} m_ρ/(z+s₀−ρ)| ≤ K_L log B(u)`, s₀ = 51/50+iu, |u| ≥ 3, ‖z‖ ≤ 37/40 (PNT+ `FinalBound`) | `E4RH.landau`, `E4RH.logDeriv_bound` | rh/E4RH/Landau.lean | Lean (kernel) |
| choice of T | T ∈ [T₀, T₀+1] at distance ≥ 1/(4(4A log(T₀+4)+1)) from all ordinates ±γ | `E4RH.exists_good_T` | rh/E4RH/Gap.lean | Lean, modulo RH |
| residue theorem | `(1/2πi)∮_{[1/10,2]×[−T,T]} −ζ'/ζ(s) x^s/s ds = x − Σ_{|γ|≤T} m_ρ x^ρ/ρ` (PNT+ rectangle residue theorem) | `E4RH.rect_explicit` | rh/E4RH/Contour.lean | Lean, modulo RH |
| S4 on windows | ∃ C X₁ ∀ X ≥ X₁ ∃ T ∈ [X³, X³+1] ∀ y ∈ [X, 3X]: `|ψ(y) − y + Σ_{|γ|≤T} m_ρ y^ρ/ρ| ≤ C X^{1/10} log² X` | `E4RH.explicit_window` | rh/E4RH/Explicit.lean | Lean, modulo RH |
| Selberg's mean value, restricted | `∫_X^{2X}(ψ(x+h)−ψ(x)−h)² ≤ C h X log⁴ X` for X^{1/5} ≤ h ≤ X (`SelbergMeanValueR 4 (1/5)`) | `E4RH.selbergR_of_RH` | rh/E4RH/Selberg2.lean | Lean, modulo RH |
| **Thm 6.6 under RH** | Thm 6.6 assuming only Mathlib's `RiemannHypothesis` | `E4RH.growing_rh_of_RH`, `E4RH.growing_rh_of_RH_02369` | rh/E4RH/Selberg2.lean | Lean, modulo RH |
| **Thm 6.6, unconditional (bridge)** | ∀ ε>0 ∃ n₀ ∀ n ≥ n₀ ∃ prime p ∈ (7n/8, n], wt(n−p) ≤ (c_RH+ε) log₂ n; RH from grh-lean | `E4Bridge.growing_rh_unconditional`, `…_02369`, `E4Bridge.selbergR` | bridge/ | Lean (kernel), separate build on Lean 4.35.0 / Mathlib 56a00585 / PNT+ a4fb698 + grh-lean 72fead1 |
| Thm 6.6 from restricted mean value | the block argument needs the mean value only for h ≥ X^θ, any θ < ϑ* = 0.38… | `E4.growing_rhR` | E4/Main.lean | Lean, modulo `SelbergMeanValueR k θ` |

Supporting lemmas (all Lean, kernel): `card_wt_eq` (#{s < 2^L : wt s = k} = C(L,k)),
`wt_two_pow_mul_add` (wt(2^l s + r) = wt s + wt r for r < 2^l), `wt_compl` (L-bit complement),
`sum_choose_gt_le` (Chernoff: Σ_{j > αl} C(l,j) ≤ e^{l h(α)}, 1/2 ≤ α < 1),
`choose_ge` (C(L,k) ≥ e^{L h(k/L)}/(L+1)), `card_le_of_selberg` (Selberg ⇒ few poor windows),
`card_primePow_le` (prime powers p^k, k ≥ 2, in (a, a+y]: ≤ log₂(a+y)·(√y+1)),
`core` (the block argument for one n, explicit hypotheses).


## The full Selberg range (contour at Re s = −1)

| Item | Statement | Lean | File | Status |
|---|---|---|---|---|
| ζ'/ζ via the functional equation | for −1 ≤ Re w ≤ 1/10, \|Im w\| ≥ 1: ‖ζ'/ζ(w)‖ ≤ ‖ζ'/ζ(1 − w)‖ + K log(\|Im w\| + 2) (Mathlib `logDeriv_riemannZeta_one_sub`, PNT+ `exists_norm_digamma_le_log`, \|tan\| ≤ 2 for \|Im\| ≥ 1) | `E4RH.fe_bound`, `E4RH.norm_tan_le` | rh/E4RH/Full.lean | Lean, modulo RH |
| ζ'/ζ on Re s = −1 | ‖ζ'/ζ(−1 + it)‖ ≤ M log(\|t\| + 2) | `E4RH.far_left_bound` | rh/E4RH/Full.lean | Lean, modulo RH |
| left rectangle | (1/2πi)∮_{[−1,1/10]×[−T,T]} −ζ'/ζ(s) x^s/s ds = −ζ'(0)/ζ(0) (only pole s = 0) | `E4RH.rect_left` | rh/E4RH/Full.lean | Lean, modulo RH |
| explicit formula on windows, error O(log²) | ∃ C X₁ ∀ X ≥ X₁ ∃ T ∈ [X³, X³+1] ∀ y ∈ [X, 3X]: \|ψ(y) − y + Σ_{\|γ\|≤T} m_ρ y^ρ/ρ\| ≤ C log² X | `E4RH.explicit_window_full` (one (y,T): `explicit_at_full`) | rh/E4RH/Full.lean | Lean, modulo RH |
| Selberg's mean value, every 1 ≤ h ≤ X | ∫_X^{2X}(ψ(x+h)−ψ(x)−h)² ≤ C h X log⁴ X (`SelbergMeanValueK 4`) | `E4RH.selbergK_of_RH`; `E4Bridge.selbergK` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Cor 6.7(ii), every c ∈ (0, 1/4] | #{n ≤ X : f(n) > c log₂ n} ≤ A X^{1−2c+ε} | `E4RH.exceptional_full_of_RH`; `E4Bridge.exceptional_full_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Thm 6.9, every ϑ ∈ (0, 1/2] | as above, all window exponents | `E4RH.many_primes_full_of_RH`; `E4Bridge.many_primes_full_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Thm 6.8 from the mean value | from `SelbergMeanValueK m` (m ≥ 4) and f(n) ≤ ½ log₂ n eventually: E_k(X) ≤ C X (log X)^m 2^{−k} uniformly in k (windows (n − 2^k, n], no gap-square step) | `E4.gaps_of_mv` (block: `E4.block_bound_k`) | E4/GapsMV.lean | Lean (kernel), modulo the inputs |
| Thm 6.8, under RH / unconditional (log⁴) | E_k(X) ≤ C X (log X)⁴ 2^{−k} | `E4RH.gaps_full_of_RH`; `E4Bridge.gaps_unconditional` | rh/, bridge/ | superseded by the log³ row below |
| Selberg's mean value with log³, every 1 ≤ h ≤ X | ∫_X^{2X}(ψ(x+h)−ψ(x)−h)² ≤ C h X log³ X (`SelbergMeanValueK 3`). Split the zero sum at \|γ\| = X/h: low zeros by the kernel with W ≤ h/X against Σ_{\|γ\|≤X/h} m ≪ (X/h) log T (`ms_low`, `low_count`); high zeros via S_hi(x) = F(x+h) − F(x), F(y) = Σ m y^ρ/ρ, and the product kernel ∫_X^{3X} y^{ρ+ρ̄′} ≪ X²/(1+\|γ−γ′\|) against Σ_{\|γ\|>X/h} m/\|ρ\|² ≪ (h/X) log T (`ms_high`, `hi_kernel`, `hi_count`); h ≤ log X trivially (`small_h_bound`) | `E4RH.selbergK3_of_RH` (`mean_square_SS3`); `E4Bridge.selbergK3` | rh/E4RH/Full3.lean, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Thm 6.8 from the mean value, any m ≥ 2 | from `SelbergMeanValueK m` (m ≥ 2) and f(n) ≤ ⅓ log₂ n eventually: E_k(X) ≤ C X (log X)^m 2^{−k}. Windows (A, A+y] with (y+1)² ≤ A hold at most one k-th power per k (`card_kth_powers_le_one`), so ≤ log₂ N proper prime powers (`card_primePow_le'`) and the poor-window count needs only 2^l ≳ log² N (`poor_count'`, `block_bound_k'`) | `E4.gaps_of_mv'` | E4/GapsMV3.lean | Lean (kernel), modulo the inputs |
| **Thm 6.8, the paper's form** | E_k(X) ≤ C X (log X)³ 2^{−k}, uniformly in k | `E4RH.gaps3_of_RH`; `E4Bridge.gaps3_unconditional` | rh/E4RH/Full3.lean, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |

## Theorem 6.5 and Corollary 6.7

| Item | Statement | Lean | File | Status |
|---|---|---|---|---|
| Järviniemi's Thm 3.2 (input) | ∀ ν>0 ∃ d₀>0, C, x₀ ∀ x ≥ x₀: among disjoint [t, t+t^{0.45}] ⊆ [x,2x], at most C x^{0.18+ν} contain ≤ d₀ t^{0.45}/log x primes | `E4.JarviniemiInput` | E4/Jarviniemi.lean | named input |
| Thm 6.5 `thm:growing-every` | for c ∈ (0, 0.275) with 0.55 H₂(c/0.55) > 0.18 and ε > 0: every large n has a prime p ≤ n, wt(n−p) ≤ (0.225 + c + ε) log₂ n (c* = 0.03297… is the infimum of such c) | `E4.growing_every`; one n: `E4.jarv_one`; c = 0.035: `E4.growing_every_02601` (≤ 0.2601 log₂ n, via `E4.H2_035`) | E4/Jarviniemi.lean | Lean, modulo `JarviniemiInput` |
| Cor 6.7(i), many ones, any source | from the conclusion of Thm 6.6 | `E4.many_ones_of` | E4/Exceptional.lean | Lean (kernel) |
| Cor 6.7(i), many ones, under RH / unconditional | prime with exactly L digits and ≥ (1/2 + 1/(2 log₂(2+√3)) − ε)L ones | `E4RH.many_ones_of_RH`; `E4Bridge.many_ones_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Cor 6.7(i), few ones | from `SelbergMeanValueR k θ`, θ < ϑ*: for ε > 0 and large L, a prime with exactly L digits and ≤ (c_RH + ε)L ones (upward windows 2^{L−1} + yu) | `E4.few_ones_R` (block step `E4.core_up`) | E4/FewOnes.lean | Lean, modulo the mean value |
| Cor 6.7(i), few ones, under RH / unconditional | same | `E4RH.few_ones_of_RH`; `E4Bridge.few_ones_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Thm 6.9 `thm:growing-ldev` | from `SelbergMeanValueR k θ`: for ϑ ∈ (θ, 1/2], a = (λ − ϑ/2)/(1 − ϑ) ∈ (0, 1/2], (1−ϑ)H₂(a) > 1 − 2ϑ, ε > 0: #{p < X : wt p ≤ λ log₂ X} ≥ X^{ϑ + (1−ϑ)H₂(a) − ε} for large X (maximizing over ϑ gives e_RH(λ)) | `E4.many_primes_few_ones` (counting step `E4.core_count`) | E4/ManyPrimes.lean | Lean, modulo the mean value |
| Thm 6.9 under RH / unconditional | same, for ϑ ∈ (1/5, 1/2] | `E4RH.many_primes_of_RH`; `E4Bridge.many_primes_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |
| Cor 6.7(ii), first half | from `SelbergMeanValueR k θ`: for c ∈ (θ/2, 1/4], ε > 0: #{n ≤ X : no prime p ≤ n has wt(n−p) ≤ c log₂ n} ≤ A X^{1−2c+ε} | `E4.exceptional_cL` (blocks: `block_bound`, `block_eventually`, residue classes: `poor_count`) | E4/Exceptional.lean | Lean, modulo the mean value |
| Cor 6.7(ii), second half | c > c_RH: the exceptional set is finite | `E4.exceptional_finite` | E4/Exceptional.lean | Lean (from Thm 6.6) |
| Cor 6.7(ii) under RH / unconditional | both halves, first half for c ∈ (1/10, 1/4] | `E4RH.exceptional_of_RH`; `E4Bridge.exceptional_unconditional` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |

Notes: the paper states Cor 6.7(ii) for all 0 < c < c_RH; the formal first half needs the mean
value for h ≥ X^{2c−}, so with the mean value proved here (h ≥ X^{1/5}) it covers c > 1/10; the
range c ≤ 1/10 needs Selberg's mean value for shorter h (the classical form, not proved here).
Since c_RH < 1/4 the range (1/10, c_RH) is covered.

## Zero invariance (Section 10)

| Item | Statement | Lean | File | Status |
|---|---|---|---|---|
| Thm 10.32 `thm:barriers-zeros` | `D` primes with `#(D∩[0,N]) ≤ A N^β`, `0 ≤ β`; for all local Euler data τ of degree ≤ d (`LocalData d`: `e_p = ∏_{i<r_p}(1 − α_{p,i} p^{−f_{p,i}s})`, `r_p ≤ d`, `|α| ≤ 1`, `f ≥ 1`): `L_Q = L·E_D` on Re s > 1; `E_D` holomorphic, zero-free on Re s > β; `c₀ ≤ |E_D| ≤ C₀`, `|E_D'/E_D| ≤ C₀` on Re s ≥ σ₀ with constants depending only on σ₀, D, d; any meromorphic continuation `L̂` gives `L̂E_D` with the same orders on Re s > β, `c₀|L̂| ≤ |L̂E_D| ≤ C₀|L̂|`, log-derivatives within `C₀` | `E4.LocalData.zero_invariance` (parts: `ED_bounds`, `LQ_eq_mul_ED`, `ED_eq_tprod`, `summable_sparse`) | E4/ZeroInvariance.lean | Lean (kernel) |
| Thm 10.32, Dirichlet case | for χ ≠ 1, the local data of χ give Mathlib's `L(s,χ)`; `L(s,χ)E_D(s) = ∏_{p∈Q}(1−χ(p)p^{−s})^{−1}` on Re s > 1 and has the orders of `L(s,χ)` on Re s > β | `E4.zero_invariance_dirichlet` | E4/ZeroInvariance.lean | Lean (kernel) |
| counting | integers whose binary digits have a fraction ≤ c of zeros: `≪ N^{H₂(c′)}` up to N, any c′ ∈ (c, 1/2] | `E4.sparse_of_weight` | E4/ZeroBarrier.lean | Lean (kernel) |
| Cor 10.33 `cor:barriers-zeros-yes` | Φ β-L-determined (β > 0), Φ(primes) ⇒ ∃ Q ⊆ primes, Φ(Q), ∀ K, infinitely many n with no q ∈ Q, q ≤ n, wt(n−q) ≤ K | `E4.cor_10_33` | E4/ZeroBarrier.lean | Lean (kernel) |
| Cor 10.34 `cor:barriers-zeros-c` | Φ β-L-determined, Φ(primes), 0 < c < 1/2, H₂(c) < β ⇒ ∃ Q ⊆ primes, Φ(Q), ∀ n₀ ∃ n ≥ n₀ ∀ q ∈ Q, q ≤ n: wt(n−q) > c log₂ n | `E4.cor_10_34`; GRH instance c = 1/10 (`H₂(1/10) < 1/2`): `E4.cor_10_34_tenth` | E4/ZeroBarrier.lean | Lean (kernel) |

Modelling choices: a twist datum enters only through its local factors, so the theorem is stated
for all `LocalData d`; that Dirichlet, Hecke and Artin Euler factors have this form, and that
Artin L-functions continue meromorphically, are standard and not formalized (the Dirichlet case
is connected to Mathlib's L-function). "β-L-determined" is `E4.LDetermined β Φ`: Φ transfers along
`E4.LEquiv β Q P` (L-data equal up to factors holomorphic and zero-free on Re s > β, bounded above
and below with bounded logarithmic derivative on each Re s ≥ σ₀ > β, uniformly in the degree);
the paper's notion implies it. The numeric threshold H₂^{-1}(1/2) = 0.1100… is not formalized;
`cor_10_34` holds for every c with H₂(c) < β, and c = 1/10 is checked.

## Theorem 6.9: few zeros, and the e_RH(λ) table

| Item | Statement | Lean | File | Status |
|---|---|---|---|---|
| Thm 6.9, few zeros | #{p < X : p has at most λ log₂ X zero binary digits} ≥ X^{ϑ + (1−ϑ)H₂(a) − ε}, same hypotheses as the ones form. Windows at the top of [2^{L0}, 2^{L0+1}) (A_u = 2^{L0+1} − 2^l 2^{L′} + 2^l u, u with k0 zeros in L′ bits): zeros(p) = zeros(u) + zeros(residue) (`core_count_top`, `card_zeros_eq`, `nzeros_eq`) | `E4.many_primes_few_zeros`; `E4RH.many_primes_zeros_of_RH`; `E4Bridge.many_primes_zeros_unconditional` | E4/FewZeros.lean, rh/, bridge/ | Lean (kernel) modulo the mean value; modulo RH; unconditional on the bridge |
| e_RH(λ) table | for λ ∈ {0.237, 0.25, 0.26, 0.30, 0.33, 0.40, 0.45}: \|e_RH(λ) − v\| ≤ 1/20000 for the paper's 4-decimal values, with e_RH(λ) := sup{ϑ + (1−ϑ)H₂(a) : ϑ admissible} (`eRH`, `feasible`). Lower: an explicit admissible ϑ (`eRH_lower_*`). Upper: a subdivision of ϑ ∈ (0, min(1/2, 2λ)] (216 intervals in all), on each H₂(a(ϑ)) ≤ H₂(a(p)) by monotonicity, so either no ϑ is admissible or e(ϑ) ≤ v + 1/20000 (`interval_step`, `eRH_upper_*`) | `E4.eRH_table_237` … `E4.eRH_table_450` | E4/NumericsTable.lean (generated), E4/NumericsBase.lean | Lean (kernel) |
| H₂(λ) row | \|H₂(λ) − v′\| ≤ 1/20000 for the comparison row | `E4.H2_table_*` | E4/NumericsTable.lean | Lean (kernel) |
| table counts | #{p < X : wt p ≤ λ log₂ X} ≥ X^{v − 1/20000 − ε} for each table λ, and the same for zeros | `E4RH.count_of_feasible`, `E4RH.count_zeros_of_feasible` with `eRH_lower_*`; `E4Bridge.table_ones_*`, `E4Bridge.table_zeros_*` | rh/, bridge/ | Lean, modulo RH; Lean (kernel) on the bridge |

Logarithms: log((1+t)/(1−t)) from the two series for log(1 ∓ t) with 14 terms (Mathlib
`abs_log_sub_add_sum_range_le`), log 2 from `Real.log_two_near_10`; every numeric inequality is
checked by `norm_num`/`linarith` in exact rational arithmetic. Note e_RH(0.237) = 0.62095…, which
rounds to the table's 0.6210 with a margin of 3·10⁻⁶.

## Section 4 (the §7 cluster, elementary parts)

| Item | Statement | Lean | File | Status |
|---|---|---|---|---|
| Lemma 4.2 `lem:lower-fermat` | F_s ∣ 2^a + 2^{a+2^s u} (u odd); every prime γ ∣ F_s has ord_γ(2) = 2^{s+1}, γ ≡ 1 mod 2^{s+1}; ∏_{s<m} F_s = 2^{2^m} − 1 | `E4.fermat_lemma` | E4/Lower.lean | Lean (kernel) |
| Lemma 4.5 `lem:lower-aurif`, identity and coprimality | A^−_m A^+_m = 2^{2m} + 1, gcd = 1, and {N(1 − g^m), N(1 − (−g)^m)} = {A^−_m, A^+_m} in ℤ[i], m = 2j+1 | `E4.aurif_halves`, `E4.aurif_coprime`, `E4.aurif_norms` | E4/Lower.lean | Lean (kernel) |

## Section 7 (almost primes): statements and Thm 7.8(ii) from Hyp 7.7

All in E4/AlmostPrime.lean, in the paper's common setting (`Ib Y` = integers of [Y, 2Y],
`Lh Y h` = ⌊log₂(Y/(4h))⌋, `lamAvg` = average over e : Fin h → Fin L of F(n − Σ 2^{e_i+1})).

| Item | Lean | Status |
|---|---|---|
| Thm 7.1 `thm:almostprime-p2` | `E4.Thm71` | statement |
| Lemma 7.2 `lem:almostprime-lowertail` | `E4.Lemma72` | statement; deviation: the extra even shift is fixed (see note below) |
| Lemma 7.3 `lem:almostprime-typeI` | `E4.Lemma73` (with `divSum`, `divModel`, `smoothPart`) | statement |
| Lemma 7.4(ii) `lem:almostprime-dispersion` | `E4.Lemma74ii` (with `tau3`) | statement (part (i) analogous) |
| Lemma 7.5 (Greaves 1986, Thm 1) | `E4.Greaves` | named input |
| Thm 7.6 `thm:almostprime-p3` | `E4.Thm76` | statement |
| Hyp 7.7 `hyp:almostprime-H` | `E4.Hyp77 h b` (with `p1`, `sing`, `lamAvg2`) | hypothesis |
| Thm 7.8(i) | `E4.Thm78i c` (with `mz`, `Mn`, `Wz`) | statement |
| Thm 7.8(ii) | `E4.Thm78ii` | statement |
| 7.8(ii), conclusion step | from Hyp 7.7 and the second-moment, cross-term, truncation and diagonal estimates (`SecondMoment`, `CrossTerm`, `SingTrunc`, `PrimeDiag`, stated as in the proof): Σ_{n∈I}(R − M)² ≪ Y(log^{−b} + log^{−1/2} + log^{−1}) + Y log Y/L^h + W(log z)², and #{n ∈ I : M(n) ≥ δ, R(n) = 0}·δ² is at most that | `E4.thm78ii_block` | Lean (kernel), modulo the four estimates and Hyp 7.7 |
| Thm 7.8(ii) from Hyp 7.7 | `E4.thm78ii_of_inputs` (E4/Thm78.lean): 7.8(i) (z = c log Y, 0 < c < 1/2) and the four estimates for every h imply `Thm78ii`, i.e. under Hyp 7.7 for h ≥ h₀, E_{h+1}(X) ≪ X/(log X)^{b′} for 0 < b′ < min(b, 1/2). Steps: `thm78ii_block` (Chebyshev); `odd_exc_block` (7.8(i) at δ = c′(log log Y)^{−C}, L^h ≥ (log Y)²/16, W ≤ 4^z ≤ Y^{0.7} by the primorial bound); `Rn_eq_zero_of_budget` (a sum of h powers has wt ≤ h, `wt_add_le`); `Ek_le_two_odd` (parity, one power); `Ek_of_odd_blocks` (dyadic summation) | Lean (kernel), modulo 7.8(i) and the four estimates |


The deductions of 7.1–7.6, 7.8(i) and of the four estimates are tier T3 (dispersion, weighted
sieve, explicit formula for characters, circle-method singular series): weeks.

**Deviation to note (Lemma 7.2).** The paper's Lemma 7.2 allows "any independent even shift" added
to S. `E4.Lemma72` instead quantifies over a fixed even shift s₀ (with constants uniform in s₀);
the exceptional set may depend on s₀. The random-shift form is not derived here.

## Comparison with the paper's proof (Theorem 6.6)

No gap found. Differences in the formal route (all harmless):
- Prime powers in a block: the paper uses `y ≤ n^{1/2}` and "O(log n) prime powers"; the formal
  proof uses the cruder count `log₂(n)(√y + 1)` (`card_primePow_le`), which suffices.
- Good blocks: the paper calls a block good if it has ≥ y/(8 log n) primes; the formal proof calls it
  good if it has more primes than residues r < y of weight > T = ⌊(1/2+η)l⌋, and checks that the
  Chernoff count plus the prime-power mass is < y/4 at a poor window. Same argument.
- Parameters: l = ⌊ϑ log₂ n⌋, L' = ⌊(1−ϑ) log₂ n⌋ − 3, blocks indexed by s < 2^{L'} of weight
  exactly ⌈u* L'⌉ (the paper: weight ≤ c'L'), ϑ = ϑ* + δ.
- The window location (7n/8, n] is proved.

## Not yet formalized (E4 items)

- Selberg's sharp mean value with log² X (Gallagher's lemma); log³ suffices for Thm 6.8.
- The classical S4 for all x, T (error x log²(xT)/T + log x); the window form suffices.
