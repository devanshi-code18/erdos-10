import E3.RInterface
import E3.HUIter
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # Elementary scales and order bounds for Theorem R -/

namespace E3.R

open Finset Filter
open scoped Topology

lemma mlcm_pos (Y : ℕ) : 0 < Mlcm Y := Nat.lcmUpto_pos Y

lemma dvd_mlcm {d Y : ℕ} (hd : 0 < d) (h : d ≤ Y) : d ∣ Mlcm Y :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd,h⟩)

lemma ord2_le_prime {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) : ord2 p ≤ p := by
  have h : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  exact (Nat.le_of_dvd h (HU.ord2_dvd_sub_one hp hp₂)).trans (Nat.sub_le _ _)

lemma ord2_dvd_mlcm_of_le {p Y : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hy : p ≤ Y+1) : ord2 p ∣ Mlcm Y := by
  apply dvd_mlcm (ord2_pos' hp hp₂)
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (HU.ord2_dvd_sub_one hp hp₂)).trans (by omega)

lemma y_lt_excess_power {Y ℓ : ℕ} (hℓ : ℓ.Prime) : Y < ℓ^((Mlcm Y).factorization ℓ + 1) := by
  change Y < ℓ^((Nat.lcmUpto Y).factorization ℓ + 1)
  rw [Nat.factorization_lcmUpto Y hℓ]
  exact Nat.lt_pow_succ_log_self hℓ.one_lt Y

lemma ypar_sub_one_lower {E : ℕ} (h : 16 ≤ Real.log (E:ℝ)) :
    Real.log (E:ℝ)/8 ≤ (Ypar E:ℝ)-1 := by
  have hfloor := Nat.lt_floor_add_one (Real.log (E:ℝ)/4)
  change Real.log (E:ℝ)/4 < (Ypar E:ℝ)+1 at hfloor
  linarith only [h,hfloor]

lemma ypar_eventually_ge (N : ℕ) : ∀ᶠ E : ℕ in atTop, N ≤ Ypar E := by
  have hn : Tendsto (fun E : ℕ => (E:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (4*(N:ℝ))] with E h
  change 4*(N:ℝ) ≤ Real.log (E:ℝ) at h
  exact Nat.le_floor (by linarith only [h])

lemma ypar_tendsto : Tendsto Ypar atTop atTop := tendsto_atTop.2 ypar_eventually_ge

lemma tR_pos {M p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) : 0 < tR M p := by
  have hd := ord2_pos' hp hp₂
  have hg := Nat.gcd_pos_of_pos_left M hd
  unfold tR
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hg

lemma tR_dvd_ord (M p : ℕ) : tR M p ∣ ord2 p := by
  unfold tR
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma tR_eq_one_iff_dvd {M p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) : tR M p = 1 ↔ ord2 p ∣ M := by
  have hd := ord2_pos' hp hp₂
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_left (ord2 p) M)
  constructor
  · intro h₁
    change tR M p * Nat.gcd (ord2 p) M = ord2 p at h
    rw [h₁,one_mul] at h
    exact h ▸ Nat.gcd_dvd_right (ord2 p) M
  · intro hdv
    rw [tR,Nat.gcd_eq_left hdv,Nat.div_self hd]

lemma ub_spec {E p : ℕ} {ε c : ℝ} (h : p ∈ UB E ε c) :
    p.Prime ∧ p ≠ 2 ∧ (p:ℝ) ≤ (E:ℝ)^c ∧
      Ypar E < ord2 p ∧ 1 < tR (Mlcm (Ypar E)) p ∧ p ∉ Ptail E ε c := by
  classical
  obtain ⟨hpE,hp,hp₂,hd,hout⟩ := mem_filter.mp h
  have hdp := ord2_pos' hp hp₂
  have hy : Ypar E < ord2 p := lt_of_not_ge (fun hn => hd (dvd_mlcm hdp hn))
  have he : (p:ℝ) ≤ (E:ℝ)^c := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).1
    (Nat.lt_succ_iff.mp (mem_range.mp hpE))
  have ht := tR_pos (M := Mlcm (Ypar E)) hp hp₂
  have hne : tR (Mlcm (Ypar E)) p ≠ 1 := fun h => hd ((tR_eq_one_iff_dvd hp hp₂).1 h)
  exact ⟨hp,hp₂,he,hy,by omega,hout⟩

lemma tail_spec {E p : ℕ} {ε c : ℝ} (h : p ∈ Ptail E ε c) :
    p.Prime ∧ Ypar E < p ∧ (p:ℝ) ≤ (E:ℝ)^c ∧
      (p:ℝ)^ε ≤ tR (Mlcm (Ypar E)) p ∧
      (∀ ℓ ∈ (tR (Mlcm (Ypar E)) p).primeFactors, Ypar E < ℓ) ∧
      ((tR (Mlcm (Ypar E)) p).primeFactors.card:ℝ) ≤ Wcap E := by
  classical
  obtain ⟨hpE,hp,hy,ht,hprime,hw⟩ := mem_filter.mp h
  have he : (p:ℝ) ≤ (E:ℝ)^c := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).1
    (Nat.lt_succ_iff.mp (mem_range.mp hpE))
  exact ⟨hp,hy,he,ht,hprime,hw⟩

/-- The modulus is smaller than any fixed power of `E` with exponent above `1/4`. -/
theorem mlcm_le_eventually {α : ℝ} (hα : 1/4 < α) :
    ∀ᶠ E : ℕ in atTop, (Mlcm (Ypar E):ℝ) ≤ (E:ℝ)^α := by
  have hl := Nat.tendsto_log_lcmUpto_div_atTop.comp ypar_tendsto
  have hlim : ∀ᶠ E : ℕ in atTop, Real.log (Mlcm (Ypar E):ℝ)/(Ypar E:ℝ) < 4*α :=
    hl.eventually_lt_const (by linarith)
  filter_upwards [hlim,ypar_eventually_ge 1,eventually_ge_atTop (1:ℕ)] with E hl hy hE
  have hyp : 0 < (Ypar E:ℝ) := by exact_mod_cast (show 0 < Ypar E from hy)
  have hEp : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E from hE)
  have hMp : 0 < (Mlcm (Ypar E):ℝ) := by exact_mod_cast mlcm_pos (Ypar E)
  have hY : (Ypar E:ℝ) ≤ Real.log (E:ℝ)/4 := by
    apply Nat.floor_le
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hE)) (by norm_num)
  apply (Real.log_le_log_iff hMp (Real.rpow_pos_of_pos hEp _)).1
  rw [Real.log_rpow hEp]
  have hh := (div_lt_iff₀ hyp).1 hl
  have hmul := mul_le_mul_of_nonneg_left hY (show 0 ≤ 4*α by linarith)
  nlinarith only [hh,hmul]

/-- Both progression lengths are large at the chosen scale. -/
theorem jlen_scales_eventually : ∀ᶠ E : ℕ in atTop,
    (E:ℝ)^(2/3:ℝ)/2 ≤ Jlen E ∧ (E:ℝ)/2 ≤ (Mlcm (Ypar E):ℝ)*Jlen E := by
  have hn : Tendsto (fun E : ℕ => (E:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp hn).eventually_ge_atTop 2
  filter_upwards [mlcm_le_eventually (by norm_num : (1/4:ℝ)<1/3), hpow,
    eventually_ge_atTop (1:ℕ)] with E hM hlarge hE
  let m := Mlcm (Ypar E)
  let j := Jlen E
  have hm : 0 < (m:ℝ) := by exact_mod_cast mlcm_pos (Ypar E)
  have hE' : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E from hE)
  have hquot : (E:ℝ)^(2/3:ℝ) ≤ (E:ℝ)/m := by
    have hratio := div_le_div_of_nonneg_left hE'.le hm hM
    have hEq : (E:ℝ)/(E:ℝ)^(1/3:ℝ) = (E:ℝ)^(2/3:ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (E:ℝ)]
      rw [← Real.rpow_sub hE']
      norm_num
    rwa [hEq] at hratio
  have hj : (E:ℝ)/m-1 ≤ j := by
    have hmod : ((E%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt E (mlcm_pos (Ypar E))
    have hid : ((E%m:ℕ):ℝ)+(m:ℝ)*(j:ℝ)=E := by exact_mod_cast Nat.mod_add_div E m
    rw [sub_le_iff_le_add,div_le_iff₀ hm]
    nlinarith only [hid,hmod]
  change (E:ℝ)^(2/3:ℝ)/2 ≤ j ∧ (E:ℝ)/2 ≤ (m:ℝ)*j
  have hbound : (2:ℝ) ≤ (E:ℝ)^(2/3:ℝ) := hlarge
  refine ⟨by linarith only [hbound,hquot,hj],?_⟩
  have hhalf : (E:ℝ)/m/2 ≤ j := by linarith only [hbound,hquot,hj]
  have h := mul_le_mul_of_nonneg_left hhalf hm.le
  have heq : (m:ℝ)*((E:ℝ)/m/2) = (E:ℝ)/2 := by field_simp [hm.ne']
  rwa [heq] at h

end E3.R
