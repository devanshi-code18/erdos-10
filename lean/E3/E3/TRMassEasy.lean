import E3.TRDefs
import E3.RoughUnionScales
import E3.MSnatRefMertens

/-! # Size, Euler-product, and box-length estimates for the tail sieve -/

namespace E3.R

open Finset Real Filter
open scoped Topology

private lemma natReal : Tendsto (fun E : ℕ => (E:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
private lemma logNat : Tendsto (fun E : ℕ => Real.log (E:ℝ)) atTop atTop := tendsto_log_atTop.comp natReal
private lemma logLogNat : Tendsto (fun E : ℕ => Real.log (Real.log (E:ℝ))) atTop atTop := tendsto_log_atTop.comp logNat

lemma tail_jlen_eventually : ∀ᶠ E : ℕ in atTop, (E:ℝ)^(3/5:ℝ) ≤ Jlen E := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/15)).comp natReal
  filter_upwards [jlen_scales_eventually,ht.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with E hJ hgap hE
  have he : (0:ℝ) < E := by exact_mod_cast (show 0 < E from hE)
  change (2:ℝ) ≤ (E:ℝ)^(1/15:ℝ) at hgap
  refine le_trans ?_ hJ.1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),← show (3/5:ℝ)+1/15=2/3 by norm_num,Real.rpow_add he]
  exact mul_le_mul_of_nonneg_left hgap (by positivity)

private lemma prod_plus_le_inv_vprod (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 + 1/(p:ℝ))) ≤ (Vprod P)⁻¹ := by
  rw [Vprod,← Finset.prod_inv_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hP p hp
  have hd : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  rw [← one_div,le_div_iff₀ hd]
  nlinarith only [sq_nonneg (1/(p:ℝ))]

lemma tail_euler_eventually (ε c : ℝ) (hc : 0 < c) (hc' : c ≤ 1/100) :
    ∀ᶠ E : ℕ in atTop, (∏ p ∈ Ptail E ε c, (1+1/(p:ℝ))) ≤ Real.log (E:ℝ) ∧
      1/Real.log (E:ℝ) ≤ Vprod (Ptail E ε c) := by
  obtain ⟨A,hA,h⟩ := E3.MS.refMertens_interval_bounds
  let w := Real.exp (A+1)
  have hw : 2 ≤ w := by
    have hl := Real.add_one_le_exp (A+1)
    dsimp only [w]
    linarith
  have hlogw : Real.log w = A+1 := Real.log_exp _
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  filter_upwards [ypar_eventually_ge ⌈w⌉₊,logNat.eventually_ge_atTop (max 1 ((A+1)/c)),eventually_ge_atTop (1:ℕ)]
    with E hY hL hE
  let L := Real.log (E:ℝ)
  let z := (E:ℝ)^c
  let P := Ptail E ε c
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hEz : (0:ℝ)<E := by exact_mod_cast (show 0 < E from hE)
  have hlogz : Real.log z = c*L := Real.log_rpow hEz _
  have hwz : w ≤ z := by
    apply (Real.log_le_log_iff (by linarith : 0<w) (Real.rpow_pos_of_pos hEz _)).1
    rw [hlogw,hlogz]
    have ht := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hL)
    simpa only [mul_comm c L] using ht
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) ≤ z := by
    obtain ⟨hp₁,hp₂,hp₃,_⟩ := tail_spec hp
    exact ⟨hp₁,(Nat.le_ceil _).trans (by exact_mod_cast hY.trans hp₂.le),hp₃⟩
  have hinv : (Vprod P)⁻¹ ≤ L := by
    have h' := (h P w z hw hwz hP).1
    rw [Finset.prod_inv_distrib,← Vprod,hlogw,hlogz] at h'
    refine h'.trans ?_
    have hden : 1 ≤ A+1 := by linarith
    have h'₁ : c*L/(A+1) ≤ c*L := div_le_self (by positivity) hden
    have h'₂ : 1+A/(A+1) ≤ 2 := by
      have ht : A/(A+1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith
    have hcL : c*L ≤ L/2 := by
      have ht := mul_le_mul_of_nonneg_right (show c ≤ 1/2 by linarith) hL0.le
      linarith
    calc
      _ ≤ (c*L)*2 := mul_le_mul h'₁ h'₂ (by positivity) (by positivity)
      _ ≤ _ := by linarith
  have hv : 0 < Vprod P := by
    unfold Vprod
    apply prod_pos
    intro p hp
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  refine ⟨(prod_plus_le_inv_vprod P (fun p hp => (hP p hp).1.two_le)).trans hinv,
    ?_⟩
  rw [one_div]
  apply (inv_le_inv₀ hv (inv_pos.mpr hL0)).1
  simpa only [inv_inv] using hinv

end E3.R
