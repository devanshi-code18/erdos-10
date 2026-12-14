import E3.RoughUnionTails

/-! # Summing the transport errors in Theorem R -/

namespace E3.R

open Finset Filter Real RoughUnion
open scoped Topology

attribute [local irreducible] UB Ypar Mlcm Jlen thetaR

private lemma nat_real_atTop : Tendsto (fun E : ℕ => (E:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

private lemma pow_error_eventually_le {C s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ E : ℕ in atTop, C*(E:ℝ)^(-s) ≤ δ := by
  have h := ((tendsto_rpow_atTop hs).comp nat_real_atTop).eventually_ge_atTop (C/δ)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with E he hE
  have hp : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E from hE)
  change C/δ ≤ (E:ℝ)^s at he
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  simpa only [mul_comm δ] using (div_le_iff₀ hδ).1 he

private lemma scale_error {E : ℕ} {c J : ℝ} (hE : 1 ≤ E) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hJ : (E:ℝ)^(2/3:ℝ)/2 ≤ J) :
    (((E:ℝ)^c+1)*((E:ℝ)^c)^(5/4:ℝ))/J ≤ 4*(E:ℝ)^( -(1/2:ℝ)) := by
  let z := (E:ℝ)^c
  have hE0 : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E from hE)
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hE) hc.le
  have hJ0 : 0 < (E:ℝ)^(2/3:ℝ)/2 := by positivity
  have hzz : z+1 ≤ 2*z := by linarith
  have hcut : (z+1)*z^(5/4:ℝ) ≤ 2*(E:ℝ)^(1/6:ℝ) := by
    calc
      _ ≤ (2*z)*z^(5/4:ℝ) := mul_le_mul_of_nonneg_right hzz (by positivity)
      _ = 2*(E:ℝ)^((9/4:ℝ)*c) := by
        change (2*(E:ℝ)^c)*((E:ℝ)^c)^(5/4:ℝ) = _
        rw [mul_assoc,← Real.rpow_mul hE0.le, ← Real.rpow_add hE0]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hE) (by linarith)) (by norm_num)
  calc
    _ ≤ (2*(E:ℝ)^(1/6:ℝ))/J := div_le_div_of_nonneg_right hcut (hJ0.le.trans hJ)
    _ ≤ (2*(E:ℝ)^(1/6:ℝ))/((E:ℝ)^(2/3:ℝ)/2) := div_le_div_of_nonneg_left (by positivity) hJ0 hJ
    _ = 4*((E:ℝ)^(1/6:ℝ)/(E:ℝ)^(2/3:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_sub hE0]; congr 2 <;> norm_num

private lemma mass_transport_le (P : Finset ℕ) (w : ℕ → ℝ) {K M J : ℝ}
    (hK : 0 ≤ K) (hM : 1 ≤ M) (hJ : 0 < J) (hw : ∀ p ∈ P, 1 ≤ w p) :
    (∑ p ∈ P,w p*(2*K*ord2 p/(M*J))) + (∑ p ∈ P,2*K*ord2 p/J)
      ≤ 4*K*(∑ p ∈ P,w p*(ord2 p:ℝ)/J) := by
  have hMJ : J ≤ M*J := le_mul_of_one_le_left hJ.le hM
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hnum : 0 ≤ 2*K*(ord2 p:ℝ) := by positivity
  have ht := div_le_div_of_nonneg_left hnum hJ hMJ
  have hw₀ : 0 ≤ w p := zero_le_one.trans (hw p hp)
  have hbase : 0 ≤ 2*K*(ord2 p:ℝ)/J := div_nonneg hnum hJ.le
  calc
    _ ≤ w p*(2*K*ord2 p/J)+1*(2*K*ord2 p/J) := by
      rw [one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ht hw₀) _
    _ ≤ w p*(2*K*ord2 p/J)+w p*(2*K*ord2 p/J) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (hw p hp) hbase) _
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- Both progression transport costs tend to zero. The weighted term uses the same
projection weight as the atom bound. -/
theorem u6_eventually {ε c : ℝ} (Q K : ℕ) (hc : 0 < c) (hc' : c ≤ 1/100) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ E : ℕ in atTop,
      (∑ p ∈ UB E ε c, thetaR Q (Nat.gcd (ord2 p) (Mlcm (Ypar E))) *
        (2*(K:ℝ)*ord2 p/((Mlcm (Ypar E):ℝ)*Jlen E)))
      + ∑ p ∈ UB E ε c, 2*(K:ℝ)*ord2 p/(Jlen E:ℝ) ≤ δ := by
  classical
  obtain ⟨C,hC,hweight⟩ := thetaR_le_rpow (by norm_num : (0:ℝ)<1/4)
  have hlim := pow_error_eventually_le (C := 16*(K:ℝ)*C) (s := 1/2) (by norm_num) hδ
  filter_upwards [eventually_ge_atTop (1:ℕ),jlen_scales_eventually,hlim] with E hE hscale hbudget
  let M := Mlcm (Ypar E)
  let J := Jlen E
  let P := UB E ε c
  let z := (E:ℝ)^c
  let w (p : ℕ) := thetaR Q (Nat.gcd (ord2 p) M)
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (mlcm_pos (Ypar E))
  have hJ : 0 < (J:ℝ) := (show 0 < (E:ℝ)^(2/3:ℝ)/2 by
    exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < E from hE)) _) (by norm_num)).trans_le hscale.1
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ (p:ℝ) ≤ z := by
    obtain ⟨h₁,h₂,h₃,_⟩ := ub_spec hp
    exact ⟨h₁,h₂,h₃⟩
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p ∧ w p ≤ C*(p:ℝ)^(1/4:ℝ) := by
    obtain ⟨h₁,h₂,_⟩ := hP p hp
    have hd := ord2_pos' h₁ h₂
    have hg := Nat.gcd_pos_of_pos_left M hd
    have hle : (Nat.gcd (ord2 p) M:ℝ) ≤ p := by
      exact_mod_cast (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)).trans (ord2_le_prime h₁ h₂)
    exact ⟨zero_le_one.trans (thetaR_one_le Q _),(hweight Q _ hg).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num)) hC)⟩
  have h := u6_mass_le P w (by positivity : 0 ≤ z) hJ.le hC hP hw
  have hpow : (z+1)*z^(5/4:ℝ)/(J:ℝ) ≤ 4*(E:ℝ)^( -(1/2:ℝ)) := scale_error hE hc hc' hscale.1
  have hsmall : C*(z+1)*z^(5/4:ℝ)/(J:ℝ) ≤ C*(4*(E:ℝ)^( -(1/2:ℝ))) := by
    rw [mul_assoc C, mul_div_assoc C]
    exact mul_le_mul_of_nonneg_left hpow hC
  change (∑ p ∈ P,w p*(2*(K:ℝ)*ord2 p/((M:ℝ)*J))) + (∑ p ∈ P,2*(K:ℝ)*ord2 p/(J:ℝ)) ≤ δ
  calc
    _ ≤ 4*(K:ℝ)*(∑ p ∈ P,w p*(ord2 p:ℝ)/(J:ℝ)) :=
      mass_transport_le P w (by positivity) hM hJ (fun p _ => thetaR_one_le Q _)
    _ ≤ 4*(K:ℝ)*(C*(4*(E:ℝ)^( -(1/2:ℝ)))) := mul_le_mul_of_nonneg_left (h.trans hsmall) (by positivity)
    _ = 16*(K:ℝ)*C*(E:ℝ)^( -(1/2:ℝ)) := by ring
    _ ≤ _ := hbudget

end E3.R
