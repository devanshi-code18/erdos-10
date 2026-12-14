import E6.SignedFreezeScale
import E6.SignedMoebiusTotient

/-! # The two denominator cutoffs and the total mass of their rational weights -/

namespace Erdos10.Explicit.Signed
open Filter Finset Asymptotics
open scoped Topology Classical
noncomputable section

def betaWidth (X : ℝ) : ℝ := (Real.log X)^3/X

def innerCutoff (X : ℝ) : ℝ := cutoff X/(Real.log X)^3

def diagonalWeight (Y : ℝ) : ℝ :=
  ∑ q∈Icc 1 ⌊Y⌋₊,(ArithmeticFunction.moebius q:ℝ)^2/(Nat.totient q:ℝ)

lemma cutoffAt (A : ℕ) : ∀ᶠ X : ℝ in atTop, X^(1/4:ℝ)≤X^(1/3:ℝ)/(Real.log X)^A := by
  have hh := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (show (0:ℝ)<1/12 by norm_num)).eventuallyLE
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with X h hX
  have hx : 0<X := by linarith
  have hl : 0<Real.log X := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    Real.rpow_natCast] at h
  apply (le_div_iff₀ (pow_pos hl _)).2
  calc
    _ ≤ X^(1/4:ℝ)*X^(1/12:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

lemma innerCutoff_eq (X : ℝ) : innerCutoff X = X^(1/3:ℝ)/(Real.log X)^7 := by
  unfold innerCutoff cutoff
  rw [div_div,← pow_add]

lemma cutoffAt_inner : ∀ᶠ X : ℝ in atTop, X^(1/4:ℝ) ≤ innerCutoff X := by
  simp_rw [innerCutoff_eq]
  exact cutoffAt 7

lemma cutoffAt_outer : ∀ᶠ X : ℝ in atTop, X^(1/4:ℝ) ≤ cutoff X := cutoffAt 4

lemma innerCutoff_tendsto : Tendsto innerCutoff atTop atTop :=
  tendsto_atTop_mono' _ cutoffAt_inner (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4))

lemma logCutoff_ratio (A : ℕ) :
    Tendsto (fun X : ℝ => Real.log (X^(1/3:ℝ)/(Real.log X)^A)/Real.log X) atTop (nhds (1/3)) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have h' := (tendsto_const_nhds (x := (1/3:ℝ))).sub ((tendsto_const_nhds (x := (A:ℝ))).mul h)
  have h'' : Tendsto (fun X : ℝ => (1/3:ℝ)-(A:ℝ)*(Real.log (Real.log X)/Real.log X)) atTop (nhds (1/3)) := by
    simpa using h'
  apply h''.congr' _
  filter_upwards [eventually_ge_atTop (2:ℝ)] with X hX
  have hx : 0<X := by linarith
  have hl : 0<Real.log X := Real.log_pos (by linarith)
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (pow_pos hl _).ne',Real.log_rpow hx,Real.log_pow]
  field_simp [hl.ne'] <;> ring

lemma diagonalWeight_ratio : Tendsto (fun Y : ℝ => diagonalWeight Y / Real.log Y) atTop (nhds 1) := by
  have h := MoebiusTotient.sum_moebius_sq_div_totient_sub_log_isLittleO.tendsto_div_nhds_zero
  have h' := h.add (tendsto_const_nhds (x := (1:ℝ)))
  have h'' : Tendsto (fun Y : ℝ => (diagonalWeight Y-Real.log Y)/Real.log Y+1) atTop (nhds 1) := by
    simpa only [zero_add, diagonalWeight] using h'
  apply h''.congr' _
  filter_upwards [eventually_ge_atTop (2:ℝ)] with Y hY
  have hlog : 0<Real.log Y := Real.log_pos (by linarith)
  field_simp [hlog.ne'] <;> ring

lemma diagonalWeight_cutoff_ratio (A : ℕ) :
    Tendsto (fun X : ℝ => diagonalWeight (X^(1/3:ℝ)/(Real.log X)^A)/Real.log X) atTop (nhds (1/3)) := by
  let c (X : ℝ) := X^(1/3:ℝ)/(Real.log X)^A
  have hc : Tendsto c atTop atTop :=
    tendsto_atTop_mono' _ (cutoffAt A) (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4))
  have h := (diagonalWeight_ratio.comp hc).mul (logCutoff_ratio A)
  simp only [one_mul] at h
  apply h.congr' _
  have he := hc.eventually_ge_atTop 2
  filter_upwards [he,eventually_ge_atTop (2:ℝ)] with X he hX
  have hp : 0<Real.log (c X) := Real.log_pos (by linarith)
  change diagonalWeight (c X)/Real.log (c X)*(Real.log (c X)/Real.log X)=diagonalWeight (c X)/Real.log X
  field_simp [hp.ne']

lemma diagonalWeight_inner_length :
    Tendsto (fun X : ℝ => diagonalWeight (innerCutoff X)/(bitLength X:ℝ)) atTop (nhds (Real.log 2/3)) := by
  have h := (diagonalWeight_cutoff_ratio 7).mul log_div_bitLength
  rw [show (1/3:ℝ)*Real.log 2=Real.log 2/3 by ring] at h
  apply h.congr' _
  filter_upwards [eventually_ge_atTop (2:ℝ)] with X hX
  have hp : 0<Real.log X := Real.log_pos (by linarith)
  rw [innerCutoff_eq]
  field_simp [hp.ne']

lemma diagonalWeight_outer_le : ∀ᶠ X : ℝ in atTop, diagonalWeight (cutoff X)≤Real.log X := by
  have h := (tendsto_order.mp (diagonalWeight_cutoff_ratio 4)).2 (1:ℝ) (by norm_num)
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with X h hX
  have hp : 0<Real.log X := Real.log_pos (by linarith)
  simpa [cutoff] using ((div_lt_iff₀ hp).mp h).le

end
end Erdos10.Explicit.Signed
