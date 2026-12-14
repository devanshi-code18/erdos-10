module
public import E1.Sieve
@[expose] public section

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

theorem exponentBoxLength_atTop (k : ℕ) (hk : 1 ≤ k) : Tendsto (exponentBoxLength k) atTop atTop := by
  apply tendsto_atTop.2
  intro H
  filter_upwards [eventually_ge_atTop ((2:ℕ)^H*(4*k))] with X hX
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by omega : 0 < 4*k)).mpr hX)

theorem actualPrimeCutoff_atTop : Tendsto actualPrimeCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro z
  have hL : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hL) (max 1 (z:ℝ))] with X hX
  have h₁ : (1:ℝ) ≤ Real.log X := (le_max_left _ _).trans hX
  have hz : (z:ℝ) ≤ Real.log X := (le_max_right _ _).trans hX
  have hlog : Real.log (X:ℝ) ≤ (Real.log X)^3 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) h₁ 2) (show 0 ≤ Real.log (X:ℝ) by linarith)
    nlinarith only [hh]
  exact (Nat.le_floor_iff (by positivity : 0 ≤ (Real.log (X:ℝ))^3)).mpr (hz.trans hlog)

/-- The explicit logarithmic box error really tends to zero at the paper's
cutoff, not just along a subsequence of exponent periods. -/
theorem actual_box_weight_error (hm : MertensReciprocal) (k : ℕ) (hk : 1 ≤ k) (M : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ Q : Finset ℕ, Q⊆oddPrimesLE (actualPrimeCutoff X) →
      (2*(M:ℝ)/(exponentBoxLength k X:ℝ))*finiteDivisorMass Q ≤ η := by
  obtain ⟨C,hC,hMass⟩ := finiteDivisorMass_le hm
  let D := 24*(M:ℝ)*C*Real.log 2
  have hD : 0 ≤ D := by unfold D; positivity
  let B := max 1 ((D/η)^2)
  have hL : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 (exponentBoxLength_atTop k hk)) (Nat.log 2 (4*k)+2),
    (tendsto_atTop.1 actualPrimeCutoff_atTop) 3,(tendsto_atTop.1 hL) B,eventually_ge_atTop 2] with X hH hz hlog hX
  intro Q hQ
  let H := exponentBoxLength k X
  let z := actualPrimeCutoff X
  let s := Real.log (X:ℝ)
  have hZ : (3:ℝ) ≤ z := by exact_mod_cast hz
  have hS1 : 1 ≤ s := (le_max_left _ _).trans hlog
  have hs : 0 < s := by linarith
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hk0 : (0:ℝ) < (4*k:ℕ) := by exact_mod_cast (show 0 < 4*k by omega)
  have hA : (Real.log ((4*k:ℕ):ℝ))  <  (Nat.log 2 (4*k)+1:ℕ)*Real.log 2 := by
    have hh : ((4*k:ℕ):ℝ) < (2:ℝ)^(Nat.log 2 (4*k)+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (4*k)
    have hh' := Real.log_lt_log hk0 hh
    rwa [Real.log_pow] at hh'
  have hRaw : X < (2:ℕ)^(H+1)*(4*k) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*k)).mp (Nat.lt_pow_succ_log_self (by decide) (X/(4*k)))
  have hRaw' : (X:ℝ) < (2:ℝ)^(H+1)*((4*k:ℕ):ℝ) := by exact_mod_cast hRaw
  have hS := Real.log_lt_log hX0 hRaw'
  rw [Real.log_mul (by positivity) hk0.ne',Real.log_pow] at hS
  have hLH : (Nat.log 2 (4*k)+2:ℕ) ≤ H := hH
  have hh : (Nat.log 2 (4*k):ℝ)+2 ≤ (H:ℝ) := by exact_mod_cast hLH
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hSmax : s ≤ 2*(H:ℝ)*Real.log 2 := by
    push_cast at hA hS
    change s  <  _ at hS
    nlinarith only [hA,hS,mul_le_mul_of_nonneg_right hh h2.le]
  have hZmax : Real.log z ≤ 3*Real.log s := by
    have hh : (z:ℝ) ≤ s^3 := Nat.floor_le (by positivity)
    have h := Real.log_le_log (by linarith : (0:ℝ) < z) hh
    rwa [Real.log_pow,show ((3:ℕ):ℝ)=3 by norm_num] at h
  have hWt := hMass z hz Q hQ
  let u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.2 hs
  have hu2 : u^2=s := Real.sq_sqrt hs.le
  have hLog : Real.log s ≤ 2*u := by
    have he : Real.log s=2*Real.log u := by rw [←hu2,Real.log_pow]; norm_num
    linarith only [he,Real.log_le_sub_one_of_pos hu]
  have hZ' : Real.log (z:ℝ) ≤ 6*u := by linarith only [hZmax,hLog]
  have hRatio : 1/(H:ℝ)  ≤  2*Real.log 2/s := by
    apply (div_le_div_iff₀ hH0 hs).mpr
    nlinarith only [hSmax]
  have huB : D/η ≤ u := by
    have h' : (D/η)^2 ≤ u^2 := by rw [hu2]; exact (le_max_right _ _).trans hlog
    exact (pow_le_pow_iff_left₀ (div_nonneg hD hη.le) hu.le (by decide : (2:ℕ)≠0)).mp h'
  calc
    _  ≤  (2*(M:ℝ)/(H:ℝ))*(C*Real.log z) := mul_le_mul_of_nonneg_left hWt (by positivity)
    _  ≤  (2*(M:ℝ)/(H:ℝ))*(C*(6*u)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ' hC.le) (by positivity)
    _ = (1/(H:ℝ))*(12*(M:ℝ)*C*u) := by ring
    _  ≤  (2*Real.log 2/s)*(12*(M:ℝ)*C*u) := mul_le_mul_of_nonneg_right hRatio (by positivity)
    _ = D/u := by rw [←hu2]; unfold D; field_simp; ring
    _  ≤  η := (div_le_iff₀ hu).mpr (by linarith only [(div_le_iff₀ hη).mp huB])

end Erdos10.E1
