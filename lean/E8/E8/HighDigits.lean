import E5.Fourier

/-! # High-value digit constraint for the lacunary Fourier average -/

namespace E8
open Finset
open scoped ComplexConjugate

noncomputable def phase (α : ℝ) (j : ℕ) : ℂ := E5.ee ((2 : ℝ) ^ (j+1) * α)
noncomputable def lacunary (α : ℝ) (L : ℕ) : ℂ := (∑ j ∈ range L, phase α j) / (L : ℂ)

lemma phase_norm (α : ℝ) (j : ℕ) : ‖phase α j‖ = 1 := E5.norm_ee _

lemma phase_succ (α : ℝ) (j : ℕ) : phase α (j+1) = phase α j ^ 2 := by
  unfold phase
  rw [pow_two, ← E5.ee_add]
  congr 1
  rw [show j + 1 + 1 = (j+1)+1 by rfl, pow_succ]
  ring

lemma normalized_norm_le_one (α : ℝ) (L : ℕ) : ‖lacunary α L‖ ≤ 1 := by
  by_cases hL : L = 0
  · simp [lacunary, hL]
  have hLr : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [lacunary, norm_div, Complex.norm_natCast, div_le_iff₀ hLr, one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp [phase_norm])

private theorem sum_shift_sub (α : ℝ) (L : ℕ) :
    (∑ j ∈ range L, phase α (j+1)) - (∑ j ∈ range L, phase α j) =
      phase α L - phase α 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

/-- The average squared distance from the centroid is `1 - |U|²`. -/
theorem variance_phase (α : ℝ) (L : ℕ) (hL : L ≠ 0) :
    (∑ j ∈ range L, ‖phase α j - lacunary α L‖ ^ 2) =
      (L : ℝ) * (1 - ‖lacunary α L‖ ^ 2) := by
  let u := lacunary α L
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hsum : (∑ j ∈ range L, phase α j) = (L : ℂ) * u := by
    rw [mul_comm]; exact (div_mul_cancel₀ (∑ j ∈ range L, phase α j) hLc).symm
  change (∑ j ∈ range L, ‖phase α j - u‖ ^ 2) = _
  have hp (j : ℕ) : ‖phase α j - u‖ ^ 2 =
      1 - 2 * (phase α j * conj u).re + ‖u‖ ^ 2 := by
    have hn := Complex.sq_norm (phase α j)
    rw [phase_norm, one_pow] at hn
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at *
    nlinarith [mul_comm (phase α j).re (phase α j).re]
  rw [sum_congr rfl (fun j _ => hp j)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hre : (∑ j ∈ range L, (phase α j * conj u).re) = (L : ℝ) * ‖u‖ ^ 2 := by
    rw [← Complex.re_sum, ← sum_mul, hsum, mul_assoc]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hre]
  ring

/-- Squaring a phase shifts the doubling orbit; this forces a high-value
average to be close to 1, not merely close to the unit circle. -/
theorem distance_from_one (α : ℝ) (L : ℕ) (hL : L ≠ 0) :
    ‖lacunary α L‖ * ‖1 - lacunary α L‖ ≤
      1 - ‖lacunary α L‖ ^ 2 + 2 / (L : ℝ) := by
  let u := lacunary α L
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hLr : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hs : (∑ j ∈ range L, phase α j) = (L : ℂ) * u := by
    rw [mul_comm]; exact (div_mul_cancel₀ (∑ j ∈ range L, phase α j) hLc).symm
  have hexp : (∑ j ∈ range L, (phase α j - u)^2) =
      (∑ j ∈ range L, phase α (j+1)) - (L : ℂ) * u^2 := by
    calc
      _ = ∑ j ∈ range L, (phase α j ^ 2 - 2 * u * phase α j + u^2) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
          nsmul_eq_mul, ← phase_succ, hs]
        ring
  have heq : (L : ℂ) * (u * (1 - u)) = (∑ j ∈ range L, (phase α j - u)^2) -
      (phase α L - phase α 0) := by
    rw [hexp, ← sum_shift_sub α L, hs]
    ring
  have hu : ‖(L : ℂ) * (u * (1-u))‖ ≤
      (L : ℝ) * (1 - ‖u‖ ^ 2) + 2 := by
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans_eq (by simpa only [norm_pow] using variance_phase α L hL)
    · exact (norm_sub_le _ _).trans_eq (by rw [phase_norm, phase_norm]; norm_num)
  rw [norm_mul, norm_mul, Complex.norm_natCast] at hu
  change ‖u‖ * ‖1-u‖ ≤ 1 - ‖u‖ ^ 2 + 2 / (L : ℝ)
  calc
    ‖u‖ * ‖1 - u‖ ≤ ((L : ℝ) * (1 - ‖u‖ ^ 2) + 2) / (L : ℝ) := by
      apply (le_div_iff₀ hLr).2
      simpa [mul_comm] using hu
    _ = 1 - ‖u‖ ^ 2 + 2 / (L : ℝ) := by
      rw [add_div, mul_comm (L : ℝ), mul_div_cancel_right₀ _ hLr.ne']

/-- The numerical cutoff used for the transition count. -/
noncomputable def digitEta : ℝ := 1 / 350

lemma re_lacunary_high (α : ℝ) (L : ℕ) (hL : 1400 ≤ L)
    (high : 1 - digitEta ≤ ‖lacunary α L‖) :
    1 - (lacunary α L).re ≤ 2 * digitEta := by
  let u := lacunary α L
  change 1 - u.re ≤ 2 * digitEta
  change 1 - digitEta ≤ ‖u‖ at high
  have hLr : (1400 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLne : L ≠ 0 := by omega
  have hbound : ‖u‖ ≤ 1 := normalized_norm_le_one α L
  have hd := distance_from_one α L hLne
  change ‖u‖ * ‖1-u‖ ≤ 1 - ‖u‖^2 + 2 / (L : ℝ) at hd
  have hsq : (1 - digitEta)^2 ≤ ‖u‖^2 := by
    apply pow_le_pow_left₀ _ high
    norm_num [digitEta]
  have htwo : 2 / (L : ℝ) ≤ 1 / 700 := by
    apply (div_le_iff₀ hL0).2
    linarith
  have hnear : ‖1-u‖ ≤ 3 * digitEta := by
    have hm : (1 - digitEta) * ‖1-u‖ ≤ ‖u‖ * ‖1-u‖ :=
      mul_le_mul_of_nonneg_right high (norm_nonneg _)
    norm_num [digitEta] at hm hd hsq ⊢
    linarith
  have hnsq : ‖1-u‖^2 ≤ (3 * digitEta)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnear _
  have hre : 2 * (1 - u.re) = 1 - ‖u‖^2 + ‖1-u‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  norm_num [digitEta] at hsq hnsq ⊢
  linarith

/-- A transition between the next two bits is equivalent to membership in
`[1/4,3/4)` for a fractional part, including the terminating binary convention. -/
def isTransition (α : ℝ) (j : ℕ) : Prop :=
  Int.fract ((2 : ℝ) ^ (j+1) * α) ∈ Set.Ico ((1 : ℝ)/4) ((3 : ℝ)/4)

lemma phase_re_transition {α : ℝ} {j : ℕ} (ht : isTransition α j) :
    (phase α j).re ≤ 0 := by
  let x := (2 : ℝ) ^ (j+1) * α
  change Int.fract x ∈ Set.Ico ((1 : ℝ)/4) ((3 : ℝ)/4) at ht
  have hx : x = Int.fract x + ↑⌊x⌋ := by unfold Int.fract; ring
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * Int.fract x) := by
    conv_lhs => rw [hx]
    rw [show 2 * Real.pi * (Int.fract x + (⌊x⌋ : ℤ)) =
      2 * Real.pi * Int.fract x + (⌊x⌋ : ℤ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hp : 0 < Real.pi := Real.pi_pos
  rw [phase, E5.ee]
  change (Complex.exp (2 * ↑Real.pi * Complex.I * (x : ℂ))).re ≤ 0
  rw [Complex.exp_re]
  have hR : (2 * ↑Real.pi * Complex.I * (x : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  have hI : (2 * ↑Real.pi * Complex.I * (x : ℂ)).im = 2 * Real.pi * x := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hR, hI, Real.exp_zero, one_mul, hcos]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · nlinarith [ht.1]
  · nlinarith [ht.2]

open scoped Classical in
noncomputable def transitionCount (α : ℝ) (L : ℕ) : ℕ :=
  ((range L).filter (isTransition α)).card

/-- Every point in the paper's high set has at most `2ηL` transitions. -/
theorem transitionCount_le (α : ℝ) (L : ℕ) (hL : 1400 ≤ L)
    (high : 1 - digitEta ≤ ‖lacunary α L‖) :
    (transitionCount α L : ℝ) ≤ 2 * digitEta * L := by
  classical
  have hLne : L ≠ 0 := by omega
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hLne
  have hs : (∑ j ∈ range L, phase α j) = (L : ℂ) * lacunary α L := by
    rw [mul_comm]; exact (div_mul_cancel₀ (∑ j ∈ range L, phase α j) hLc).symm
  have hs' : (∑ j ∈ range L, (phase α j).re) = (L : ℝ) * (lacunary α L).re := by
    rw [← Complex.re_sum, hs]
    simp [Complex.mul_re]
  have hterm (j : ℕ) : (if isTransition α j then (1 : ℝ) else 0) ≤ 1 - (phase α j).re := by
    split_ifs with ht
    · linarith [phase_re_transition ht]
    · have hv := Complex.re_le_norm (phase α j)
      rw [phase_norm] at hv
      linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ range L) => hterm j)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, hs'] at hsum
  rw [← sum_filter] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
  unfold transitionCount
  calc
    _ ≤ (L : ℝ) - (L : ℝ) * (lacunary α L).re := hsum
    _ ≤ _ := by
      have hp := re_lacunary_high α L hL high
      nlinarith [mul_nonneg (show 0 ≤ (L : ℝ) by positivity) (sub_nonneg.mpr hp)]

end E8
