import E6.SignedExceptionScales

/-!
# Pintz–Ruzsa radial input: from the printed normalization to `dyadic`

Pintz–Ruzsa I (Acta Arith. 109 (2003)), §7 Cor. 1, is stated for the zero-based normalized sum
`g₀ L α = L⁻¹ Σ_{i<L} e(2^i α)` at full length `L = ⌊log₂ N⌋`, integer `N`, radius `0.7163435444776661`,
with exceptional measure `O(N^{-1/2} L^{-100})` (`PRCor1Printed`; a literature input, not proved here).

`prRadialInput_of_printed : PRCor1Printed → PRRadialInput (716344/1000000) (1/2)`:
* `dyadic L α = g₀ L (2α)`, and `α ↦ 2α mod 1` does not increase Lebesgue measure on `[0,1]`
  (`volume_doubling_le`);
* radius slack `0.716344 > 0.7163435444776661`, power `L^{100} ≥ L^{97}`;
* real `X` from integer `N = ⌊X⌋`: `LL X = LL ⌊X⌋` and `⌊X⌋^{-1/2} ≤ √2 X^{-1/2}`.
-/

namespace Erdos10.Explicit.Signed

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- the zero-based normalized dyadic sum `L⁻¹ Σ_{i<L} e(2^i α)` -/
def g₀ (L : ℕ) (α : ℝ) : ℂ := (∑ i ∈ Finset.range L, phase ((2 ^ i : ℕ) * α)) / (L : ℂ)

/-- **Pintz–Ruzsa I, §7 Cor. 1, as printed** (zero-based sum, full length `⌊log₂ N⌋`, integer `N`). -/
def PRCor1Printed : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        (7163435444776661 / 10 ^ 16 : ℝ) < ‖g₀ (Erdos10.Uncond.LL N) α‖} ≤
      C * (N : ℝ) ^ (-(1 / 2) : ℝ) / (Erdos10.Uncond.LL N : ℝ) ^ 100

lemma phase_add_nat (t : ℝ) (n : ℕ) : phase (t + n) = phase t := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  rw [this, mul_one]

lemma g₀_sub_one (L : ℕ) (y : ℝ) : g₀ L (y - 1) = g₀ L y := by
  unfold g₀
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((2 ^ i : ℕ) : ℝ) * y = ((2 ^ i : ℕ) : ℝ) * (y - 1) + ((2 ^ i : ℕ) : ℕ) := by ring
  rw [e, phase_add_nat]

lemma dyadic_eq_g₀ (L : ℕ) (α : ℝ) : dyadic L α = g₀ L (2 * α) := by
  unfold dyadic g₀
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast; ring

/-- **Doubling does not increase measure.** For `F` with `F (y − 1) = F y`. -/
theorem volume_doubling_le (F : ℝ → ℂ) (hF : ∀ y, F (y - 1) = F y) (R : ℝ) :
    volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖F (2 * α)‖} ≤
      volume {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖F β‖} := by
  set S := {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖F β‖} with hS
  have hsub : {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖F (2 * α)‖} ⊆
      ((fun α => 2 * α) ⁻¹' S) ∪ ((fun α => 2 * α) ⁻¹' ((fun y => y + (-1)) ⁻¹' S)) := by
    rintro α ⟨⟨h0, h1⟩, hR⟩
    rcases le_total α (1 / 2) with h | h
    · left; exact ⟨⟨by linarith, by linarith⟩, hR⟩
    · right
      refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
      simp only
      rw [← sub_eq_add_neg, hF]; exact hR
  have hA : volume ((fun α => 2 * α) ⁻¹' S) = ENNReal.ofReal (1 / 2) * volume S := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hA' : volume ((fun α => 2 * α) ⁻¹' ((fun y => y + (-1)) ⁻¹' S)) =
      ENNReal.ofReal (1 / 2) * volume S := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), measure_preimage_add_right]
    norm_num
  calc volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ R < ‖F (2 * α)‖}
      ≤ volume (((fun α => 2 * α) ⁻¹' S) ∪ ((fun α => 2 * α) ⁻¹' ((fun y => y + (-1)) ⁻¹' S))) :=
        measure_mono hsub
    _ ≤ volume ((fun α => 2 * α) ⁻¹' S) + volume ((fun α => 2 * α) ⁻¹' ((fun y => y + (-1)) ⁻¹' S)) :=
        measure_union_le _ _
    _ = volume S := by
        rw [hA, hA', ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma volume_Icc_sub_ne_top (P : ℝ → Prop) : volume {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ P β} ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (fun β hβ => hβ.1))

lemma floor_logb_two {r : ℝ} (hr : 1 ≤ r) : ⌊Real.logb 2 r⌋₊ = Nat.log 2 ⌊r⌋₊ := by
  have e := Real.floor_logb_natCast (b := 2) (r := r) (by linarith)
  push_cast at e
  rw [Int.log_of_one_le_right _ hr] at e
  have h : ⌊Real.logb 2 r⌋₊ = (⌊Real.logb 2 r⌋).toNat := (Int.floor_toNat _).symm
  rw [h, e, Int.toNat_natCast]

lemma LL_floor {X : ℝ} (hX : 1 ≤ X) : Erdos10.Uncond.LL (⌊X⌋₊ : ℝ) = Erdos10.Uncond.LL X := by
  unfold Erdos10.Uncond.LL
  have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h1 : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hfl
  rw [floor_logb_two hX, floor_logb_two h1, Nat.floor_natCast]

/-- **Transfer of the printed corollary.** -/
theorem prRadialInput_of_printed (h : PRCor1Printed) : PRRadialInput (716344 / 1000000) (1 / 2) := by
  obtain ⟨C, hC, hev⟩ := h
  refine ⟨2 * C, by positivity, ?_⟩
  have hev' := (tendsto_nat_floor_atTop (α := ℝ)).eventually hev
  filter_upwards [hev', eventually_ge_atTop (4 : ℝ)] with X hN hX4
  set N := ⌊X⌋₊ with hNdef
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hLL : Erdos10.Uncond.LL (N : ℝ) = Erdos10.Uncond.LL X := LL_floor hX1
  rw [hLL] at hN
  set L := Erdos10.Uncond.LL X with hL
  -- `L ≥ 1`
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by
      rw [hL]; unfold Erdos10.Uncond.LL
      apply Nat.le_floor
      rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
    exact_mod_cast this
  -- measure transfer
  have hmeas : volume.real {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (716344 / 1000000 : ℝ) < ‖dyadic L α‖} ≤
      volume.real {β : ℝ | β ∈ Set.Icc (0 : ℝ) 1 ∧ (7163435444776661 / 10 ^ 16 : ℝ) < ‖g₀ L β‖} := by
    have h1 : volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (716344 / 1000000 : ℝ) < ‖dyadic L α‖} ≤
        volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (7163435444776661 / 10 ^ 16 : ℝ) < ‖g₀ L (2 * α)‖} := by
      apply measure_mono
      rintro α ⟨hα, hR⟩
      refine ⟨hα, lt_trans (by norm_num : (7163435444776661 / 10 ^ 16 : ℝ) < 716344 / 1000000) ?_⟩
      rw [← dyadic_eq_g₀]; exact hR
    have h2 := volume_doubling_le (g₀ L) (g₀_sub_one L) (7163435444776661 / 10 ^ 16)
    exact ENNReal.toReal_mono (volume_Icc_sub_ne_top _) (h1.trans h2)
  refine hmeas.trans (hN.trans ?_)
  -- `C N^{-1/2} / L^{100} ≤ 2 C X^{-1/2} / L^{97}`
  have hN2 : X / 2 ≤ (N : ℝ) := by
    have := Nat.lt_floor_add_one X; linarith
  have hpow : (N : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 * X ^ (-(1 / 2) : ℝ) := by
    have h1 : (N : ℝ) ^ (-(1 / 2) : ℝ) ≤ (X / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hN2 (by norm_num)
    have h2 : (X / 2) ^ (-(1 / 2) : ℝ) = X ^ (-(1 / 2) : ℝ) * 2 ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul]
    have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h4 : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [h2] at h1
    nlinarith
  have hLp : (L : ℝ) ^ 97 ≤ (L : ℝ) ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL97 : (0 : ℝ) < (L : ℝ) ^ 97 := by positivity
  have hX0 : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hNn : 0 ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  calc C * (N : ℝ) ^ (-(1 / 2) : ℝ) / (L : ℝ) ^ 100
      ≤ C * (N : ℝ) ^ (-(1 / 2) : ℝ) / (L : ℝ) ^ 97 :=
        div_le_div_of_nonneg_left (by positivity) hL97 hLp
    _ ≤ C * (2 * X ^ (-(1 / 2) : ℝ)) / (L : ℝ) ^ 97 := by
        gcongr
    _ = 2 * C * X ^ (-(1 / 2 : ℝ) : ℝ) / (L : ℝ) ^ 97 := by ring

end

end Erdos10.Explicit.Signed
