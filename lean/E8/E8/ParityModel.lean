import E8.Archimedes

/-!
# The parity model on minor arcs and at major centres

The sum is finite because the cutoff is supported in `[1/2,3]`. The proof uses
summation by parts for its off-centre envelope and the midpoint rule at the two
parity centres. No Poisson summation is needed.
-/

namespace E8.ParityModel

open Finset MeasureTheory Set
open scoped ContDiff NNReal
open E8.Archimedes
open E5 (ee ee_add ee_nat ee_int norm_ee cd)

set_option autoImplicit false

/-- Number of length-two cells covering the positive physical support. -/
noncomputable def count (Y : ℝ) : ℕ := ⌈3 * Y / 2⌉₊

/-- The paper's `2 ∑_{m odd} w(m/Y)e(mα)`, with odd points `m = 2k+1`. -/
noncomputable def S₀ (w : Cutoff) (Y α : ℝ) : ℂ :=
  2 * ∑ k ∈ range (count Y), mainInput w Y (2 * (k : ℝ) + 1) * ee ((2 * (k : ℝ) + 1) * α)

theorem count_lower (Y : ℝ) : 3 * Y ≤ 2 * (count Y : ℝ) := by
  have h := Nat.le_ceil (3 * Y / 2)
  unfold count
  linarith

theorem count_upper {Y : ℝ} (hY : 1 ≤ Y) : (count Y : ℝ) ≤ (5 / 2) * Y := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * Y / 2 by positivity)
  unfold count
  linarith

/-- Terms past the cutoff are exactly zero. -/
theorem odd_term_zero_of_count_le (w : Cutoff) {Y : ℝ} (hY : 0 < Y) {k : ℕ} (hk : count Y ≤ k) :
    mainInput w Y (2 * (k : ℝ) + 1) = 0 := by
  apply mainInput_zero_off w hY
  intro hmem
  have hhigh := hmem.2
  have hkR : (count Y : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [count_lower Y]

/-- The cutoff has a global Lipschitz bound, since its derivative is continuous
and compactly supported. -/
theorem cutoff_lipschitz (w : Cutoff) : ∃ L : ℝ≥0, LipschitzWith L w.w := by
  have hs : HasCompactSupport w.w := HasCompactSupport.intro isCompact_Icc w.zero_off
  obtain ⟨C, hC⟩ := (w.smooth.continuous_deriv (by simp)).bounded_above_of_compact_support hs.deriv
  let L : ℝ≥0 := ⟨C, (norm_nonneg (deriv w.w 0)).trans (hC 0)⟩
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (w.smooth.differentiable (by simp)) ?_⟩
  intro x
  exact_mod_cast hC x

private theorem norm_mainInput_le (w : Cutoff) (Y t : ℝ) : ‖mainInput w Y t‖ ≤ 1 := by
  simpa [mainInput, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)] using w.le_one (t / Y)

private theorem norm_mainInput_sub_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y : ℝ} (hY : 0 < Y) (x y : ℝ) :
    ‖mainInput w Y x - mainInput w Y y‖ ≤ (L : ℝ) / Y * |x - y| := by
  have h := hL.dist_le_mul (x / Y) (y / Y)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hY] at h
  unfold mainInput
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans_eq (by ring)

private noncomputable def wave (α : ℝ) (k : ℕ) : ℂ := ee ((2 * (k : ℝ) + 1) * α)

private theorem wave_prefix (α : ℝ) (n : ℕ) :
    ∑ k ∈ range n, wave α k = ee α * E5.VN n (2 * α) := by
  unfold E5.VN
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  unfold wave
  rw [← ee_add]
  congr 1
  ring

/-- The Abel/geometry bound before imposing a minor- or major-arc separation. -/
theorem S₀_le_by_circle_distance (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y α : ℝ} (hY : 1 ≤ Y) (hα : 0 < cd (2 * α)) :
    ‖S₀ w Y α‖ ≤ (1 + 5 * (L : ℝ)) / cd (2 * α) := by
  let N := count Y
  let a := fun k : ℕ => mainInput w Y (2 * (k : ℝ) + 1)
  let C := 1 / (2 * cd (2 * α))
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hprefix (n : ℕ) : ‖∑ k ∈ range n, wave α k‖ ≤ C := by
    rw [wave_prefix, norm_mul, norm_ee, one_mul]
    exact E5.norm_VN_le _ _ hα
  have hdiff (k : ℕ) : ‖a (k + 1) - a k‖ ≤ 2 * (L : ℝ) / Y := by
    dsimp [a]
    refine (norm_mainInput_sub_le w hL hY0 _ _).trans_eq ?_
    rw [show 2 * ((k + 1 : ℕ) : ℝ) + 1 - (2 * (k : ℝ) + 1) = 2 by push_cast; ring]
    norm_num
    ring
  have hN : ((N - 1 : ℕ) : ℝ) ≤ (5 / 2) * Y :=
    (show ((N - 1 : ℕ) : ℝ) ≤ N by exact_mod_cast Nat.sub_le N 1).trans (count_upper hY)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hprod : ((N - 1 : ℕ) : ℝ) * (2 * (L : ℝ) / Y) ≤ 5 * (L : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2 * (L : ℝ) / Y)).trans_eq ?_
    field_simp
  change ‖(2 : ℂ) * ∑ k ∈ range N, a k * wave α k‖ ≤ _
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [show (∑ k ∈ range N, a k * wave α k) =
      a (N - 1) * (∑ k ∈ range N, wave α k) -
        ∑ k ∈ range (N - 1), (a (k + 1) - a k) * ∑ j ∈ range (k + 1), wave α j by
      simpa only [smul_eq_mul] using sum_range_by_parts a (wave α) N]
  calc
    _ ≤ 2 * (‖a (N - 1) * (∑ k ∈ range N, wave α k)‖ +
        ‖∑ k ∈ range (N - 1), (a (k + 1) - a k) * ∑ j ∈ range (k + 1), wave α j‖) := by
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 2 * (C + ((N - 1 : ℕ) : ℝ) * (2 * (L : ℝ) / Y * C)) := by
      have ha : ‖a (N - 1) * (∑ k ∈ range N, wave α k)‖ ≤ C := by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (norm_mainInput_le w Y _) (hprefix N) (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
      have hs : ‖∑ k ∈ range (N - 1), (a (k + 1) - a k) * ∑ j ∈ range (k + 1), wave α j‖ ≤
          ((N - 1 : ℕ) : ℝ) * (2 * (L : ℝ) / Y * C) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _k ∈ range (N - 1), (2 * (L : ℝ) / Y * C) := by
            apply sum_le_sum
            intro k _
            rw [norm_mul]
            exact mul_le_mul (hdiff k) (hprefix (k + 1)) (norm_nonneg _) (by positivity)
          _ = _ := by simp only [sum_const, nsmul_eq_mul, card_range]
      gcongr
    _ ≤ 2 * (C + (5 * (L : ℝ)) * C) := by rw [← mul_assoc]; gcongr
    _ = _ := by dsimp [C]; ring

/-- A perturbation of a reduced rational centre `q > 2` stays away from all half-integers. -/
theorem circle_distance_major {q a : ℕ} (hq : 2 < q) (ha : Nat.Coprime a q) {β : ℝ}
    (hβ : |β| ≤ 1 / (4 * (q : ℝ))) : 1 / (2 * (q : ℝ)) ≤ cd (2 * ((a : ℝ) / q + β)) := by
  have hqR : (0 : ℝ) < q := by positivity
  have hnd : ¬ (q : ℤ) ∣ (2 * (a : ℤ)) := by
    intro h
    have hd : q ∣ 2 * a := by exact_mod_cast h
    have htwo : q ∣ 2 := ha.symm.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using hd)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) htwo)
  have hrat := E5.cd_rat (2 * (a : ℤ)) q (by omega) hnd
  push_cast at hrat
  have hmove := E5.cd_sub_le (2 * (a : ℝ) / q) (2 * β)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show (2 * (a : ℝ) / q + 2 * β) = 2 * ((a : ℝ) / q + β) by ring] at hmove
  linarith [show 1 / (q : ℝ) = 4 * (1 / (4 * (q : ℝ))) by field_simp,
    show 1 / (2 * (q : ℝ)) = 2 * (1 / (4 * (q : ℝ))) by field_simp; norm_num]

/-- All major arcs with `q > 2`: the parity model is `O(q)`. -/
theorem S₀_major_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y P β : ℝ} (hY : 1 ≤ Y) (hPY : 8 * P ≤ Y) {q a : ℕ} (hq : 2 < q) (ha : Nat.Coprime a q)
    (hβ : |β| ≤ 2 * P / ((q : ℝ) * Y)) :
    ‖S₀ w Y ((a : ℝ) / q + β)‖ ≤ 2 * (1 + 5 * (L : ℝ)) * q := by
  have hqR : (0 : ℝ) < q := by positivity
  have hY0 : 0 < Y := by linarith
  have hβ' : |β| ≤ 1 / (4 * (q : ℝ)) := by
    apply hβ.trans
    rw [div_le_div_iff₀ (mul_pos hqR hY0) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hPY hqR.le]
  have hcd := circle_distance_major hq ha hβ'
  have hcd0 : 0 < cd (2 * ((a : ℝ) / q + β)) := lt_of_lt_of_le (by positivity) hcd
  refine (S₀_le_by_circle_distance w hL hY hcd0).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 1 / (2 * (q : ℝ))) hcd).trans_eq ?_
  field_simp

/-- Points outside all parity-centre windows. The odd centres have width `P/Y`;
the even centres, which are the translates of zero, have width `2P/Y`. -/
def OffParity (P Y α : ℝ) : Prop :=
  ∀ z : ℤ, (if Even z then 2 * P / Y else P / Y) < |α - (z : ℝ) / 2|

/-- Outside the parity arcs, the parity model is `O(Y/P)`. In particular this
applies to the minor arcs, which exclude those two major-arc families. -/
theorem S₀_minor_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y P α : ℝ} (hY : 1 ≤ Y) (hP : 0 < P) (hα : OffParity P Y α) :
    ‖S₀ w Y α‖ ≤ (1 + 5 * (L : ℝ)) * (Y / P) := by
  have hY0 : 0 < Y := by linarith
  have ha (z : ℤ) : P / Y ≤ |α - (z : ℝ) / 2| := by
    have h := hα z
    split at h
    · exact (div_le_div_of_nonneg_right (by linarith : P ≤ 2 * P) hY0.le).trans h.le
    · exact h.le
  have hcd : P / Y ≤ cd (2 * α) := by
    unfold cd
    have he : 2 * α - (round (2 * α) : ℝ) = 2 * (α - (round (2 * α) : ℝ) / 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [ha (round (2 * α)), abs_nonneg (α - (round (2 * α) : ℝ) / 2)]
  have hcd0 : 0 < cd (2 * α) := lt_of_lt_of_le (by positivity) hcd
  refine (S₀_le_by_circle_distance w hL hY hcd0).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < P / Y) hcd).trans_eq ?_
  field_simp

private theorem norm_ee_sub_le (x y : ℝ) : ‖ee x - ee y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : ee x - ee y = (ee (x - y) - 1) * ee y := by
    rw [sub_mul, ← ee_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_ee, mul_one, E5.norm_ee_sub_one]
  calc
    _ ≤ 2 * |Real.pi * (x - y)| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

private noncomputable def taper (w : Cutoff) (Y β t : ℝ) : ℂ := mainInput w Y t * ee (β * t)

private theorem taper_continuous (w : Cutoff) (Y β : ℝ) : Continuous (taper w Y β) := by
  unfold taper E5.ee
  apply (mainInput_smooth w Y).continuous.mul
  fun_prop

private theorem taper_diff_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y : ℝ} (hY : 0 < Y) (β x y : ℝ) :
    ‖taper w Y β x - taper w Y β y‖ ≤ ((L : ℝ) / Y + 2 * Real.pi * |β|) * |x - y| := by
  unfold taper
  rw [show mainInput w Y x * ee (β * x) - mainInput w Y y * ee (β * y) =
    (mainInput w Y x - mainInput w Y y) * ee (β * x) +
      mainInput w Y y * (ee (β * x) - ee (β * y)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, mul_one]
  have he : ‖ee (β * x) - ee (β * y)‖ ≤ 2 * Real.pi * |β| * |x - y| := by
    refine (norm_ee_sub_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul]; ring
  have hmul : ‖mainInput w Y y‖ * ‖ee (β * x) - ee (β * y)‖ ≤ 2 * Real.pi * |β| * |x - y| := by
    simpa only [one_mul] using mul_le_mul (norm_mainInput_le w Y y) he (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
  exact (add_le_add (norm_mainInput_sub_le w hL hY x y) hmul).trans_eq (by ring)

/-- The ordinary integral can be taken over the interval covered by the lattice cells. -/
theorem I_eq_cell_interval (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    I w Y β = ∫ t in 0..(2 * (count Y : ℝ)), taper w Y β t := by
  have hn : (0 : ℝ) ≤ 2 * (count Y : ℝ) := by positivity
  rw [intervalIntegral.integral_of_le hn, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator (show MeasurableSet (Set.Icc (0 : ℝ) (2 * (count Y : ℝ))) from measurableSet_Icc)]
  unfold I plusFourier
  apply integral_congr_ae
  apply ae_of_all
  intro t
  unfold taper
  by_cases ht : t ∈ Set.Icc (0 : ℝ) (2 * (count Y : ℝ))
  · simp [ht]
  · have hto : t ∉ inputWindow Y := by
      intro hm
      exact ht ⟨(show 0 ≤ Y / 2 by positivity).trans hm.1, hm.2.trans (count_lower Y)⟩
    simp [ht, mainInput_zero_off w hY hto]

private theorem midpoint_cell_error (f : ℝ → ℂ) (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ x y, ‖f x - f y‖ ≤ M * |x - y|) (a : ℝ) :
    ‖(2 : ℂ) * f (a + 1) - ∫ t in a..(a + 2), f t‖ ≤ 2 * M := by
  have he : (2 : ℂ) * f (a + 1) - ∫ t in a..(a + 2), f t =
      ∫ t in a..(a + 2), f (a + 1) - f t := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    simp [show a + 2 - a = 2 by ring, Complex.real_smul]
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 2) (C := M)
    (f := fun t => f (a + 1) - f t) (fun x hx => ?_)
  · rw [show a + 2 - a = 2 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [mul_comm] using h
  · rw [Set.uIoc_of_le (show a ≤ a + 2 by linarith)] at hx
    refine (hlip _ _).trans ?_
    have hdist : |a + 1 - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdist hM

/-- At the centre `0`, the midpoint comparison gives the required
`O(1 + Y |β|)` error without Poisson summation. -/
theorem S₀_center_zero_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y : ℝ} (hY : 1 ≤ Y) (β : ℝ) :
    ‖S₀ w Y β - I w Y β‖ ≤ 5 * (L : ℝ) + 10 * Real.pi * Y * |β| := by
  let N := count Y
  let f := taper w Y β
  let M : ℝ := (L : ℝ) / Y + 2 * Real.pi * |β|
  have hY0 : 0 < Y := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : Continuous f := taper_continuous w Y β
  have hcell (k : ℕ) : ‖(2 : ℂ) * f (2 * (k : ℝ) + 1) -
      ∫ t in (2 * (k : ℝ))..(2 * ((k + 1 : ℕ) : ℝ)), f t‖ ≤ 2 * M := by
    rw [show 2 * ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 by push_cast; ring]
    exact midpoint_cell_error f hf hM (taper_diff_le w hL hY0 β) _
  have hsum : (∑ k ∈ range N, ∫ t in (2 * (k : ℝ))..(2 * ((k + 1 : ℕ) : ℝ)), f t) =
      ∫ t in 0..(2 * (N : ℝ)), f t := by
    simpa only [Nat.cast_zero, mul_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => 2 * (k : ℝ))
        (n := N) (fun _ _ => hf.intervalIntegrable _ _))
  have hI : I w Y β = ∑ k ∈ range N,
      ∫ t in (2 * (k : ℝ))..(2 * ((k + 1 : ℕ) : ℝ)), f t :=
    (I_eq_cell_interval w hY0 β).trans hsum.symm
  have hS : S₀ w Y β = ∑ k ∈ range N, (2 : ℂ) * f (2 * (k : ℝ) + 1) := by
    unfold S₀
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [f, taper]
    rw [mul_comm (2 * (k : ℝ) + 1) β]
  have hrewrite : S₀ w Y β - I w Y β = ∑ k ∈ range N,
      ((2 : ℂ) * f (2 * (k : ℝ) + 1) - ∫ t in (2 * (k : ℝ))..(2 * ((k + 1 : ℕ) : ℝ)), f t) := by
    rw [hI, hS, sum_sub_distrib]
  rw [hrewrite]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range N, 2 * M := sum_le_sum (fun k _ => hcell k)
    _ = (N : ℝ) * (2 * M) := by simp only [sum_const, nsmul_eq_mul, card_range]
    _ ≤ ((5 / 2) * Y) * (2 * M) := mul_le_mul_of_nonneg_right (count_upper hY) (by positivity)
    _ = _ := by dsimp [M]; field_simp; ring

/-- The parity model changes sign when the frequency is shifted by `1/2`. -/
theorem S₀_half_add (w : Cutoff) (Y β : ℝ) : S₀ w Y (1 / 2 + β) = -S₀ w Y β := by
  have hhalf : ee (1 / 2 : ℝ) = -1 := by
    unfold ee
    rw [show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  unfold S₀
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show (2 * (k : ℝ) + 1) * (1 / 2 + β) = ((k : ℝ) + 1 / 2) + (2 * (k : ℝ) + 1) * β by ring,
    ee_add, ee_add, ee_nat, hhalf]
  ring

/-- At the centre `1/2`, the main kernel has the opposite sign. -/
theorem S₀_center_half_le (w : Cutoff) {L : ℝ≥0} (hL : LipschitzWith L w.w)
    {Y : ℝ} (hY : 1 ≤ Y) (β : ℝ) :
    ‖S₀ w Y (1 / 2 + β) + I w Y β‖ ≤ 5 * (L : ℝ) + 10 * Real.pi * Y * |β| := by
  rw [S₀_half_add, show -S₀ w Y β + I w Y β = -(S₀ w Y β - I w Y β) by ring, norm_neg]
  exact S₀_center_zero_le w hL hY β

/-- Reindexing gives the usual finite sum over odd numerators; no terms are
lost by the upper cutoff, by `odd_term_zero_of_count_le`. -/
theorem S₀_eq_odd_sum (w : Cutoff) (Y α : ℝ) :
    S₀ w Y α = 2 * ∑ m ∈ (range (2 * count Y)).filter Odd,
      mainInput w Y (m : ℝ) * ee ((m : ℝ) * α) := by
  have hs : (range (count Y)).image (fun k => 2 * k + 1) = (range (2 * count Y)).filter Odd := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, ⟨k, by omega⟩⟩
    · rintro ⟨hm, k, hk⟩
      exact ⟨k, by omega, by omega⟩
  unfold S₀
  rw [← hs, sum_image]
  · apply congrArg (fun z : ℂ => 2 * z)
    apply sum_congr rfl
    intro k _
    push_cast
    rfl
  · intro x _ y _ hxy
    change 2 * x + 1 = 2 * y + 1 at hxy
    omega

/-- On the standard period `[0,1]`, only `0`, `1/2`, and `1` need to be
checked to exclude the parity arcs. -/
theorem offParity_of_unitInterval {P Y α : ℝ} (hY : 0 < Y) (hP : 0 < P) (hPY : 8 * P ≤ Y)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (h0 : 2 * P / Y < |α|)
    (hhalf : P / Y < |α - 1 / 2|) (h1 : 2 * P / Y < |α - 1|) : OffParity P Y α := by
  intro z
  by_cases hz0 : z = 0
  · subst z
    simpa using h0
  by_cases hz1 : z = 1
  · subst z
    simpa using hhalf
  by_cases hz2 : z = 2
  · subst z
    norm_num at ⊢
    exact h1
  have hd : 1 / 2 ≤ |α - (z : ℝ) / 2| := by
    rcases (show z ≤ -1 ∨ 3 ≤ z by omega) with h | h
    · have hh : (z : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [hα.1])]
      linarith [hα.1]
    · have hh : (3 : ℝ) ≤ z := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith [hα.2])]
      linarith [hα.2]
  split
  · exact ((div_lt_iff₀ hY).mpr (by linarith : 2 * P < 1 / 2 * Y)).trans_le hd
  · exact ((div_lt_iff₀ hY).mpr (by linarith : P < 1 / 2 * Y)).trans_le hd

/-- The two parity signs are the actual principal coefficients `μ(q)/φ(q)`. -/
theorem parity_principalCoeff : ConductorEnergy.principalCoeff 1 = 1 ∧
    ConductorEnergy.principalCoeff 2 = -1 := by
  constructor
  · simp [ConductorEnergy.principalCoeff]
  · norm_num [ConductorEnergy.principalCoeff, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      Nat.totient_prime Nat.prime_two]

/-- A single constant depending only on the fixed smooth cutoff proves all
three envelopes needed in the paper. -/
theorem parity_model_bounds (w : Cutoff) : ∃ C : ℝ, 0 < C ∧
    (∀ Y P α : ℝ, 1 ≤ Y → 0 < P → OffParity P Y α → ‖S₀ w Y α‖ ≤ C * (Y / P)) ∧
    (∀ (Y P β : ℝ) (q a : ℕ), 1 ≤ Y → 8 * P ≤ Y → 2 < q → a.Coprime q →
      |β| ≤ 2 * P / ((q : ℝ) * Y) → ‖S₀ w Y ((a : ℝ) / q + β)‖ ≤ C * q) ∧
    (∀ Y β : ℝ, 1 ≤ Y →
      ‖S₀ w Y β - ConductorEnergy.principalCoeff 1 * I w Y β‖ ≤ C * (1 + Y * |β|) ∧
      ‖S₀ w Y (1 / 2 + β) - ConductorEnergy.principalCoeff 2 * I w Y β‖ ≤ C * (1 + Y * |β|)) := by
  obtain ⟨L, hL⟩ := cutoff_lipschitz w
  let C : ℝ := 2 * (1 + 5 * (L : ℝ)) + 10 * Real.pi
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hp := Real.pi_pos
  have hC : 2 * (1 + 5 * (L : ℝ)) ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_, ?_, ?_⟩
  · intro Y P α hY hP hα
    exact (S₀_minor_le w hL hY hP hα).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro Y P β q a hY hPY hq ha hβ
    exact (S₀_major_le w hL hY hPY hq ha hβ).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · intro Y β hY
    have hCp : 10 * Real.pi ≤ C := by dsimp [C]; linarith
    have hCl : 5 * (L : ℝ) ≤ C := by linarith
    have he : 5 * (L : ℝ) + 10 * Real.pi * Y * |β| ≤ C * (1 + Y * |β|) := by
      have hmul := mul_le_mul_of_nonneg_right hCp (show 0 ≤ Y * |β| by positivity)
      linarith
    rw [parity_principalCoeff.1, parity_principalCoeff.2, one_mul, neg_one_mul, sub_neg_eq_add]
    exact ⟨(S₀_center_zero_le w hL hY β).trans he, (S₀_center_half_le w hL hY β).trans he⟩

end E8.ParityModel
