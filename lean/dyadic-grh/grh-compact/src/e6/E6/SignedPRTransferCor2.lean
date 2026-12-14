import E6.SignedPRTransfer
import E6.Uncond325

/-!
# Pintz–Ruzsa I, §7 Cor. 2: from the printed statement to `LargeValuesInput`

Pintz–Ruzsa I (Acta Arith. 109 (2003)), §7: "Corollary 2. `|G_L(x)| ≤ 0.7894008449792309 L` if
`x ∈ [0,1] ∖ E` where `μ(E) = O(N^{-3/5} L^{-100})`", with `G_L(x) = Σ_{j=0}^{L-1} e(2^j x)` (§4) and
`L = [log₂ N]` (2.4). `PRCor2Printed` is this statement for the normalized `g₀ = G_L / L` and integer `N`;
it is a literature input, not proved here.

* `prRadialInput_of_printed_gen`: any printed radial bound `R₀`, `N^{-δ} L^{-100}` (`0 ≤ δ ≤ 1`) gives
  `PRRadialInput R δ` for every `R > R₀` (doubling, radius slack, `L^{100} ≥ L^{97}`, `⌊X⌋ ≥ X/2`).
* `prRadialInput_of_printedCor2 : PRCor2Printed → PRRadialInput (789401/1000000) (3/5)`.
* `largeValuesInput_of_printedCor2 : PRCor2Printed → Erdos10.Uncond.LargeValuesInput`.
-/

namespace Erdos10.Explicit.Signed

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- **Pintz–Ruzsa I, §7 Cor. 2, as printed** (zero-based sum, full length `⌊log₂ N⌋`, integer `N`). -/
def PRCor2Printed : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        (7894008449792309 / 10 ^ 16 : ℝ) < ‖g₀ (Erdos10.Uncond.LL N) α‖} ≤
      C * (N : ℝ) ^ (-(3 / 5) : ℝ) / (Erdos10.Uncond.LL N : ℝ) ^ 100

/-- **Generic transfer of a printed radial bound.** -/
theorem prRadialInput_of_printed_gen (R₀ R δ : ℝ) (hR : R₀ < R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R₀ < ‖g₀ (Erdos10.Uncond.LL N) α‖} ≤
        C * (N : ℝ) ^ (-δ : ℝ) / (Erdos10.Uncond.LL N : ℝ) ^ 100) :
    PRRadialInput R δ := by
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨2 * C, by positivity, ?_⟩
  have hev' := (tendsto_nat_floor_atTop (α := ℝ)).eventually hev
  filter_upwards [hev', eventually_ge_atTop (4 : ℝ)] with X hN hX4
  set N := ⌊X⌋₊ with hNdef
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hLL : Erdos10.Uncond.LL (N : ℝ) = Erdos10.Uncond.LL X := LL_floor hX1
  rw [hLL] at hN
  set L := Erdos10.Uncond.LL X with hL
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by
      rw [hL]; unfold Erdos10.Uncond.LL
      apply Nat.le_floor
      rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
    exact_mod_cast this
  have hmeas : volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖dyadic L α‖} ≤
      volume.real {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ R₀ < ‖g₀ L β‖} := by
    have h1 : volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖dyadic L α‖} ≤
        volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R₀ < ‖g₀ L (2 * α)‖} := by
      apply measure_mono
      rintro α ⟨hα, hRα⟩
      refine ⟨hα, lt_trans hR ?_⟩
      rw [← dyadic_eq_g₀]; exact hRα
    have h2 := volume_doubling_le (g₀ L) (g₀_sub_one L) R₀
    exact ENNReal.toReal_mono (volume_Icc_sub_ne_top _) (h1.trans h2)
  refine hmeas.trans (hN.trans ?_)
  have hN2 : X / 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one X; linarith
  have hpow : (N : ℝ) ^ (-δ : ℝ) ≤ 2 * X ^ (-δ : ℝ) := by
    have h1 : (N : ℝ) ^ (-δ : ℝ) ≤ (X / 2) ^ (-δ : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hN2 (by linarith)
    have h2 : (X / 2) ^ (-δ : ℝ) = X ^ (-δ : ℝ) * 2 ^ δ := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul]
    have h3 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    have h4 : 0 ≤ X ^ (-δ : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [h2] at h1
    nlinarith
  have hLp : (L : ℝ) ^ 97 ≤ (L : ℝ) ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL97 : (0 : ℝ) < (L : ℝ) ^ 97 := by positivity
  have hNn : 0 ≤ (N : ℝ) ^ (-δ : ℝ) := Real.rpow_nonneg (by positivity) _
  calc C * (N : ℝ) ^ (-δ : ℝ) / (L : ℝ) ^ 100
      ≤ C * (N : ℝ) ^ (-δ : ℝ) / (L : ℝ) ^ 97 :=
        div_le_div_of_nonneg_left (by positivity) hL97 hLp
    _ ≤ C * (2 * X ^ (-δ : ℝ)) / (L : ℝ) ^ 97 := by gcongr
    _ = 2 * C * X ^ (-δ : ℝ) / (L : ℝ) ^ 97 := by ring

/-- **Cor. 2, transferred.** -/
theorem prRadialInput_of_printedCor2 (h : PRCor2Printed) : PRRadialInput (789401 / 1000000) (3 / 5) :=
  prRadialInput_of_printed_gen (7894008449792309 / 10 ^ 16) _ _ (by norm_num) (by norm_num)
    (by norm_num) h

/-- the large-value set of `Uncond325` is the normalized radial set -/
lemma Ebig_eq (X : ℝ) (hL : 1 ≤ Erdos10.Uncond.LL X) :
    Set.Icc (0 : ℝ) 1 ∩ Erdos10.Uncond.Ebig X =
      {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (789401 / 1000000 : ℝ) < ‖dyadic (Erdos10.Uncond.LL X) α‖} := by
  have hL0 : (0 : ℝ) < Erdos10.Uncond.LL X := by exact_mod_cast hL
  ext α
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Erdos10.Uncond.Ebig, Erdos10.Uncond.rhoU]
  have hG : Erdos10.Uncond.GG X α = (Erdos10.Uncond.LL X : ℂ) * dyadic (Erdos10.Uncond.LL X) α := by
    unfold Erdos10.Uncond.GG dyadic
    rw [mul_div_cancel₀ _ (by exact_mod_cast hL0.ne')]
    rw [Fin.sum_univ_eq_sum_range (fun j => Erdos10.Uncond.ex (((2 ^ (j + 1) : ℕ) : ℝ) * α))]
    rfl
  rw [hG, norm_mul, Complex.norm_natCast]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [mul_comm (789401 / 1000000 : ℝ), mul_lt_mul_iff_of_pos_left hL0] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [mul_comm (789401 / 1000000 : ℝ), mul_lt_mul_iff_of_pos_left hL0]

/-- **`LargeValuesInput` from the printed Cor. 2.** -/
theorem largeValuesInput_of_printedCor2 (h : PRCor2Printed) : Erdos10.Uncond.LargeValuesInput := by
  obtain ⟨C, _, hev⟩ := prRadialInput_of_printedCor2 h
  refine ⟨C, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (4 : ℝ)] with X hX hX4
  have hL : 1 ≤ Erdos10.Uncond.LL X := by
    unfold Erdos10.Uncond.LL
    apply Nat.le_floor
    rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  rw [Ebig_eq X hL]
  exact hX

end

end Erdos10.Explicit.Signed
