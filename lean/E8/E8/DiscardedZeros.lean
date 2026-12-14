import E8.ZeroCount
import E8.Oscillation
import E8.ExplicitWindow

/-!
# Discarded low-real-part zeros in the major-arc expansion

For one primitive character, sum the literal `Oscillation.zeroIntegral` over
`Re ρ ≤ 4/5`, with analytic multiplicity. At low heights, the inverse square-root
bound sums to `O(√P)`; at high heights the inverse square bound has bounded sum.
The unit-height zero count is a named input, not a new axiom or a theorem of
Mathlib asserted here. Kedlaya 11.1 states the corresponding one-sided count;
Thorner–Zaman (2024), Lemma 3.8 gives a signed cumulative count with logarithmic
error, separately for conductor one. Differencing its bounds at `j+1` and
`j−1/4` includes the lower endpoint `j`; the initial bounded heights can use
the cumulative bound directly. This literature deduction is not formalized.
Mathlib's Jensen inequality needs a separate uniform bound for the Dirichlet
L-function on the surrounding circles. No Gauss coefficients are used here.
-/

namespace E8

open Set MeasureTheory
open scoped BigOperators Interval

private theorem inv_sqrt_succ_le_sqrt_diff (j : ℕ) :
    (Real.sqrt (1 + (j : ℝ)))⁻¹ ≤
      2 * (Real.sqrt (1 + (j : ℝ)) - Real.sqrt (j : ℝ)) := by
  have hpos : 0 < Real.sqrt (1 + (j : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + (j : ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity),
    sq_nonneg (Real.sqrt (1 + (j : ℝ)) - Real.sqrt (j : ℝ))]

private theorem sum_inv_sqrt_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (Real.sqrt (1 + (j : ℝ)))⁻¹) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_comm (N : ℝ) 1]
    linarith [inv_sqrt_succ_le_sqrt_diff N]

private theorem inv_sq_succ_le_inv_diff {x : ℝ} (hx : 0 < x) :
    ((1 + x) ^ 2)⁻¹ ≤ x⁻¹ - (x + 1)⁻¹ := by
  have hm : 0 < x * (x + 1) := by positivity
  calc
    _ ≤ (x * (x + 1))⁻¹ := (inv_le_inv₀ (by positivity) hm).2 (by nlinarith)
    _ = _ := by field_simp; ring

private theorem sum_inv_sq_le_aux (N : ℕ) :
    (∑ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2)⁻¹) ≤ 2 - (N : ℝ)⁻¹ := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    by_cases hN : N = 0
    · subst N
      norm_num
    · have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      linarith [inv_sq_succ_le_inv_diff hpos]

private theorem sum_inv_sq_le (N : ℕ) :
    (∑ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2)⁻¹) ≤ 2 :=
  (sum_inv_sq_le_aux N).trans (sub_le_self _ (by positivity))

/-- In each nonnegative integer height bin, use the slow decay below `N`,
and the faster one from `N` onward. -/
private noncomputable def binWeight (N j : ℕ) : ℝ :=
  if j < N then (Real.sqrt (1 + (j : ℝ)))⁻¹ else ((1 + (j : ℝ)) ^ 2)⁻¹

private theorem binWeight_nonneg (N j : ℕ) : 0 ≤ binWeight N j := by
  unfold binWeight
  split <;> positivity

private theorem binWeight_sum_le (N M : ℕ) :
    (∑ j ∈ Finset.range M, binWeight N j) ≤ 2 * Real.sqrt (N : ℝ) + 2 := by
  classical
  let S := Finset.range M
  have hL : (∑ j ∈ S with j < N, binWeight N j) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hSub : S.filter (fun j => j < N) ⊆ Finset.range N :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc
      _ = ∑ j ∈ S with j < N, (Real.sqrt (1 + (j : ℝ)))⁻¹ :=
        Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Finset.range N, (Real.sqrt (1 + (j : ℝ)))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ _ := sum_inv_sqrt_le N
  have hH : (∑ j ∈ S with ¬j < N, binWeight N j) ≤ 2 := by
    calc
      _ = ∑ j ∈ S with ¬j < N, ((1 + (j : ℝ)) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ S, ((1 + (j : ℝ)) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := sum_inv_sq_le M
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j < N) (binWeight N)]
  exact add_le_add hL hH

private theorem binWeight_sum_le_sqrtP {P : ℝ} (hP : 1 ≤ P) (M : ℕ) :
    (∑ j ∈ Finset.range M, binWeight ⌈100 * P⌉₊ j) ≤ 24 * Real.sqrt P := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hCeil : (⌈100 * P⌉₊ : ℝ) ≤ 121 * P := by
    have hc := (Nat.ceil_lt_add_one (show 0 ≤ 100 * P by positivity)).le
    linarith
  have hs : Real.sqrt (⌈100 * P⌉₊ : ℝ) ≤ 11 * Real.sqrt P := by
    have h := Real.sqrt_le_sqrt hCeil
    have e : Real.sqrt (121 * P) = 11 * Real.sqrt P := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 121)]
      congr 1
      rw [show (121 : ℝ) = 11 ^ (2 : ℕ) by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    exact h.trans_eq e
  have h1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  exact (binWeight_sum_le _ M).trans (by linarith)

private theorem log_unit_bin_le {r : ℕ+} {Y T : ℝ} (hY : 2 ≤ Y) (hTY : T ≤ Y)
    (hrY : ((r : ℕ) : ℝ) ≤ Y) (j : ℕ) (hj : (j : ℝ) ≤ T) :
    Real.log (((r : ℕ) : ℝ) * (2 + (j : ℝ))) ≤ 3 * Real.log Y := by
  let R : ℝ := ((r : ℕ) : ℝ)
  have hR₀ : 0 < R := by
    change (0 : ℝ) < ((r : ℕ) : ℝ)
    exact_mod_cast r.pos
  have hY₀ : 0 ≤ Y := by linarith
  have hJ : 2 + (j : ℝ) ≤ 2 * Y := by linarith
  have hprod : R * (2 + (j : ℝ)) ≤ Y ^ (3 : ℕ) := by
    calc
      _ ≤ Y * (2 + (j : ℝ)) := mul_le_mul_of_nonneg_right hrY (by positivity)
      _ ≤ Y * (2 * Y) := mul_le_mul_of_nonneg_left hJ hY₀
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sq_nonneg Y)]
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    Real.log_le_log (mul_pos hR₀ (by positivity : 0 < 2 + (j : ℝ))) hprod

/-- Per-character discarded-band estimate from the signed unit-height count
and the actual two bounds in `Oscillation.zeroIntegral_bounds`. Each `ρ` occurs
once in `Z`, weighted by its analytic multiplicity. Real zeros and the boundaries
`Re ρ = 4/5`, `|Im ρ| = T` are included. The uniform constant depends only on
the fixed cutoff and the unit-height input. The major-arc size condition used is
`Y |β| ≤ 2 P`, not a restriction on the sign of `β`. -/
theorem discardedDirichletZeros_bound (hCount : DirichletUnitHeightCount) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
        ∀ (Y P T β : ℝ), 2 ≤ Y → 1 ≤ P → 0 ≤ T → T ≤ Y → ((r : ℕ) : ℝ) ≤ Y →
          Y * |β| ≤ 2 * P →
          ∀ (Z : Finset ℂ), (∀ ρ ∈ Z, ρ ∈ truncatedDirichletZeros χ T ∧ ρ.re ≤ 4 / 5) →
            ‖∑ ρ ∈ Z, (dirichletZeroMultiplicity χ ρ : ℂ) * Oscillation.zeroIntegral w Y ρ β‖ ≤
              C * Y ^ (4 / 5 : ℝ) * Real.sqrt P * Real.log Y := by
  obtain ⟨D, hD, hCount⟩ := hCount
  obtain ⟨K, hK, hOsc⟩ := Oscillation.zeroIntegral_bounds hw hsupp
  refine ⟨1 + 72 * D * K, by positivity, ?_⟩
  intro r χ hχ Y P T β hY hP hT hTY hrY hβ Z hZ
  classical
  let bin (ρ : ℂ) : ℕ := ⌊|ρ.im|⌋₊
  let N : ℕ := ⌈100 * P⌉₊
  let M : ℕ := ⌊T⌋₊ + 1
  let J := Finset.range M
  let B := K * Y ^ (4 / 5 : ℝ)
  let L := 3 * D * Real.log Y
  let m (ρ : ℂ) : ℝ := (dirichletZeroMultiplicity χ ρ : ℝ)
  let weight (ρ : ℂ) : ℝ := m ρ * ‖Oscillation.zeroIntegral w Y ρ β‖
  have hY₁ : 1 ≤ Y := by linarith
  have hY₀ : 0 < Y := by linarith
  have hB : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg hY₀.le _)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (Real.log_nonneg hY₁)
  have hmaps (ρ : ℂ) (hρ : ρ ∈ Z) : bin ρ ∈ J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hZ ρ hρ).1.2))
  have hbinbound (j : ℕ) (hj : j ∈ J) :
      (∑ ρ ∈ Z with bin ρ = j, weight ρ) ≤ (B * L) * binWeight N j := by
    let F := Z.filter (fun ρ => bin ρ = j)
    have hband (ρ : ℂ) (hρ : ρ ∈ F) :
        IsDirichletZero χ ρ ∧ (j : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (j : ℝ) + 1 := by
      obtain ⟨hz, hf⟩ := Finset.mem_filter.mp hρ
      exact ⟨(hZ ρ hz).1.1,
        by simpa only [← hf] using Nat.floor_le (abs_nonneg ρ.im),
        by simpa only [← hf] using (Nat.lt_floor_add_one |ρ.im|).le⟩
    have hjT : (j : ℝ) ≤ T :=
      (Nat.le_floor_iff hT).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hmass : (∑ ρ ∈ F, m ρ) ≤ L := by
      calc
        _ ≤ D * Real.log (((r : ℕ) : ℝ) * (2 + (j : ℝ))) := hCount r χ hχ j F hband
        _ ≤ D * (3 * Real.log Y) :=
          mul_le_mul_of_nonneg_left (log_unit_bin_le hY hTY hrY j hjT) hD.le
        _ = L := by dsimp [L]; ring
    have hpoint (ρ : ℂ) (hρ : ρ ∈ F) :
        ‖Oscillation.zeroIntegral w Y ρ β‖ ≤ B * binWeight N j := by
      obtain ⟨hzero, hjlow, _⟩ := hband ρ hρ
      have hre := (hZ ρ (Finset.mem_filter.mp hρ).1).2
      have hpref : K * Y ^ ρ.re ≤ B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY₁ hre) hK
      obtain ⟨hsmall, _, hlarge⟩ := hOsc Y ρ β hY₀ ⟨hzero.1.le, hzero.2.1.le⟩
      by_cases hjN : j < N
      · have hsqrt : Real.sqrt (1 + (j : ℝ)) ≤ Real.sqrt (1 + |ρ.im|) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [binWeight, ite_eq_left hjN, ← div_eq_mul_inv]
        calc
          _ ≤ K * Y ^ ρ.re / Real.sqrt (1 + |ρ.im|) := hsmall
          _ ≤ B / Real.sqrt (1 + |ρ.im|) := div_le_div_of_nonneg_right hpref (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left hB (Real.sqrt_pos.2 (by positivity)) hsqrt
      · have hN : 100 * P ≤ (j : ℝ) := (Nat.le_ceil (100 * P)).trans
          (Nat.cast_le.mpr (Nat.le_of_not_gt hjN))
        have hγ : 1 ≤ |ρ.im| := by linarith
        have hπ : 0 ≤ 12 * Real.pi := by positivity
        have h96 : (12 * Real.pi) * (2 * P) ≤ 100 * P := by
          have hcoef : 24 * Real.pi ≤ 100 := by linarith [Real.pi_lt_four]
          calc
            _ = (24 * Real.pi) * P := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by linarith)
        have hswitch : 12 * Real.pi * Y * |β| ≤ |ρ.im| := by
          calc
            _ = (12 * Real.pi) * (Y * |β|) := by ring
            _ ≤ (12 * Real.pi) * (2 * P) := mul_le_mul_of_nonneg_left hβ hπ
            _ ≤ 100 * P := h96
            _ ≤ _ := hN.trans hjlow
        rw [binWeight, ite_eq_right hjN, ← div_eq_mul_inv]
        calc
          _ ≤ K * Y ^ ρ.re / (1 + |ρ.im|) ^ 2 := hlarge hγ hswitch
          _ ≤ B / (1 + |ρ.im|) ^ 2 := div_le_div_of_nonneg_right hpref (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left hB (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    change (∑ ρ ∈ F, weight ρ) ≤ _
    calc
      _ ≤ ∑ ρ ∈ F, m ρ * (B * binWeight N j) :=
        Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hpoint ρ hρ) (by positivity)
      _ = (∑ ρ ∈ F, m ρ) * (B * binWeight N j) := (Finset.sum_mul ..).symm
      _ ≤ L * (B * binWeight N j) :=
        mul_le_mul_of_nonneg_right hmass (mul_nonneg hB (binWeight_nonneg _ _))
      _ = _ := by ring
  calc
    _ ≤ ∑ ρ ∈ Z, weight ρ := by
      simpa only [weight, m, norm_mul, Complex.norm_natCast] using
        (norm_sum_le Z (fun ρ => (dirichletZeroMultiplicity χ ρ : ℂ) * Oscillation.zeroIntegral w Y ρ β))
    _ = ∑ j ∈ J, ∑ ρ ∈ Z with bin ρ = j, weight ρ :=
      (Finset.sum_fiberwise_of_maps_to hmaps weight).symm
    _ ≤ ∑ j ∈ J, (B * L) * binWeight N j := Finset.sum_le_sum hbinbound
    _ = (B * L) * (∑ j ∈ J, binWeight N j) := (Finset.mul_sum ..).symm
    _ ≤ (B * L) * (24 * Real.sqrt P) :=
      mul_le_mul_of_nonneg_left (binWeight_sum_le_sqrtP hP M) (mul_nonneg hB hL)
    _ = (72 * D * K) * Y ^ (4 / 5 : ℝ) * Real.sqrt P * Real.log Y := by dsimp [B, L]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
      (Real.log_nonneg hY₁)

/-- The same estimate for exactly the discarded filter of the height-truncated
finite zero family. Finiteness is supplied by the explicit formula when used
in Step 3. -/
theorem discardedDirichletZeros_truncated_sum_bound (hCount : DirichletUnitHeightCount)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
        ∀ (Y P T β : ℝ), 2 ≤ Y → 1 ≤ P → 0 ≤ T → T ≤ Y → ((r : ℕ) : ℝ) ≤ Y →
          Y * |β| ≤ 2 * P → ∀ hZ : (truncatedDirichletZeros χ T).Finite,
            ‖∑ ρ ∈ hZ.toFinset with ρ.re ≤ 4 / 5,
                (dirichletZeroMultiplicity χ ρ : ℂ) * Oscillation.zeroIntegral w Y ρ β‖ ≤
              C * Y ^ (4 / 5 : ℝ) * Real.sqrt P * Real.log Y := by
  obtain ⟨C, hC, h⟩ := discardedDirichletZeros_bound hCount hw hsupp
  refine ⟨C, hC, ?_⟩
  intro r χ hχ Y P T β hY hP hT hTY hrY hβ hZ
  exact h r χ hχ Y P T β hY hP hT hTY hrY hβ _ fun ρ hρ =>
    ⟨hZ.mem_toFinset.mp (Finset.mem_filter.mp hρ).1, (Finset.mem_filter.mp hρ).2⟩

/-- `ExplicitWindow.archWindowF` and `Oscillation.zeroIntegral` are the same
integral. The former is over the line and the latter over the window; outside
the closed window the integrand vanishes, and the endpoints are null. -/
theorem archWindowF_eq_oscillation_zeroIntegral {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) (ρ : ℂ) (β : ℝ) :
    archWindowF w Y β ρ = Oscillation.zeroIntegral w Y ρ β := by
  rw [archWindowF, Oscillation.zeroIntegral,
    show Y * (1 / 2) = Y / 2 by ring, show Y * 3 = 3 * Y by ring]
  trans (∫ t in Y / 2..3 * Y, archWindowKernel w Y β t * (t : ℂ) ^ (ρ - 1))
  · symm
    rw [intervalIntegral.integral_of_le (by linarith : Y / 2 ≤ 3 * Y), ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hx : t / Y < 1 / 2 ∨ 3 < t / Y := by
      by_contra hl
      push Not at hl
      exact ht ⟨by linarith [(le_div_iff₀ hY).mp hl.1], (div_le_iff₀ hY).mp hl.2⟩
    simp [archWindowKernel, hsupp _ hx]
  · apply intervalIntegral.integral_congr
    intro t _
    have he : (2 * Real.pi * (β * t) : ℝ) = 2 * Real.pi * β * t := by ring
    change (w (t / Y) : ℂ) * circleExp (β * t) * (t : ℂ) ^ (ρ - 1) =
      (w (t / Y) : ℂ) * (t : ℂ) ^ (ρ - 1) *
        Complex.exp (((2 * Real.pi * β * t : ℝ) : ℂ) * Complex.I)
    rw [circleExp, he]
    ring

end E8
