import E3.RoughUnionDensity
import E3.RoughUnionPower
import E3.RoughUnionRankin

/-! # The large-factor, small-order, atom, and transport tails -/

namespace E3.R

open Finset Filter Real RoughUnion
open scoped Topology

private lemma nat_real_tendsto : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
private lemma log_nat_tendsto : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp nat_real_tendsto

lemma wcap_eventually_ge_mul_loglog (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ E : ℕ in atTop, A*Real.log (Real.log (E:ℝ)) ≤ Wcap E := by
  let C : ℝ := 4*(A+1)
  have hC : 0 < C := by dsimp [C]; linarith
  have hn := log_nat_tendsto.eventually
    ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/2)).bound (inv_pos.mpr hC))
  filter_upwards [log_nat_tendsto.eventually_ge_atTop 16,hn] with E hE h
  let L := Real.log (E:ℝ)
  let Y := (Ypar E:ℝ)
  have hL : 0 < L := by linarith
  have hY : L ≤ 8*Y := by have h := ypar_sub_one_lower hE; change L/8 ≤ Y-1 at h; linarith
  have hLp : 0 < Real.log L := Real.log_pos (by linarith)
  have hy : 0 ≤ Y := by positivity
  have hs : Real.sqrt L ≤ 4*Real.sqrt Y := by
    calc
      _ ≤ Real.sqrt (8*Y) := Real.sqrt_le_sqrt hY
      _ = Real.sqrt 8 * Real.sqrt Y := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _)
  change ‖Real.log L ^ (3:ℝ)‖ ≤ C⁻¹ * ‖L^(1/2:ℝ)‖ at h
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _), inv_mul_eq_div,← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg L)] at h
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at h
  have h' := (le_div_iff₀ hC).1 h
  change A*Real.log L ≤ Real.sqrt Y/(Real.log L)^2
  apply (le_div_iff₀ (pow_pos hLp _)).2
  have hp := pow_nonneg hLp.le 3
  dsimp only [C] at h'
  nlinarith only [h',hs,hp]

/-- Contributions of the union-bound primes with many relative prime factors. -/
theorem u3_eventually {ε c : ℝ} (Q : ℕ) (hc : 0 < c) (hc' : c ≤ 1/100) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ E : ℕ in atTop,
      (∑ p ∈ (UB E ε c).filter (fun p => Wcap E < ((tR (Mlcm (Ypar E)) p).primeFactors.card:ℝ)),
        thetaR Q (Fp (Mlcm (Ypar E)) p)/(p:ℝ)) ≤ δ := by
  classical
  obtain ⟨C,hC,hC'⟩ := thetaR_le_two_pow
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 5/Real.log 2
  have hA : 0 ≤ A := by positivity
  filter_upwards [wcap_eventually_ge_mul_loglog A hA,
    log_nat_tendsto.eventually_ge_atTop (max 1 (16*C/δ)),eventually_ge_atTop (1:ℕ)] with E hW hLg hE
  let L := Real.log (E:ℝ)
  let z := (E:ℝ)^c
  let Z := ⌊z⌋₊
  let M := Mlcm (Ypar E)
  let P := (UB E ε c).filter (fun p => Wcap E < ((tR M p).primeFactors.card:ℝ))
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLg
  have hL0 : 0 < L := by linarith
  have hEp : (0:ℝ) < E := by exact_mod_cast (show 0 < E from hE)
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hE) hc.le
  have hZ : 1 ≤ Z := Nat.le_floor hz
  have hZp : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z from hZ)
  have hlogZ : Real.log (Z:ℝ) ≤ c*L := by
    have h := Real.log_le_log hZp (Nat.floor_le (by linarith : 0 ≤ z))
    rwa [Real.log_rpow hEp] at h
  have hW0 : 0 ≤ Wcap E := by unfold Wcap; positivity
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Z := by
    have h := ub_spec (mem_filter.mp hp).1
    exact ⟨h.1,Nat.le_floor h.2.2.1⟩
  let w (p : ℕ) := (2:ℝ)^(p-1).primeFactors.card
  have hr := shifted_rankin_ord2 P Z M (Wcap E) w hW0 hP
    (fun p hp => (mem_filter.mp hp).2) (fun _ _ => le_rfl)
  have hwb (p : ℕ) (hp : p ∈ P) : thetaR Q (Fp M p) ≤ C*w p := by
    have hne : p-1 ≠ 0 := (Nat.sub_pos_of_lt (hP p hp).1.one_lt).ne'
    have hs := Nat.primeFactors_mono (Nat.gcd_dvd_left (p-1) M) hne
    exact (hC' Q _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Finset.card_le_card hs)) hC)
  have hpow : (2:ℝ)^(-Wcap E) ≤ (L^5)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg hW)
    refine h.trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),show Real.log 2 * -(A*Real.log L) = -(5*Real.log L) by
      dsimp only [A]; field_simp [h₂.ne'] <;> ring,Real.exp_neg]
    have he : Real.exp (5*Real.log L) = L^5 := by
      have hl : Real.log (L ^ 5) = 5 * Real.log L := by
        simpa only [Nat.cast_ofNat] using Real.log_pow L 5
      rw [← hl,Real.exp_log (pow_pos hL0 _)]
    rw [he]
  have hlog4 : (1+Real.log (Z:ℝ))^4 ≤ (2*L)^4 := by
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1:ℝ)≤Z by exact_mod_cast hZ)])
    have hcL := mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) hL0.le
    linarith only [hlogZ,hcL,hL1]
  have hCdiv : 16*C/L ≤ δ := by
    apply (div_le_iff₀ hL0).2
    simpa only [mul_comm δ L] using (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hLg)
  calc
    _ ≤ ∑ p ∈ P, C*(w p/(p:ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hwb p hp) (by positivity)
    _ = C*(∑ p ∈ P,w p/(p:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ C*((2:ℝ)^(-Wcap E)*(1+Real.log (Z:ℝ))^4) := mul_le_mul_of_nonneg_left hr hC
    _ ≤ C*((L^5)⁻¹*(2*L)^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul hpow hlog4 (by positivity) (by positivity)) hC
    _ = 16*C/L := by field_simp [hL0.ne']; ring
    _ ≤ _ := hCdiv

lemma thetaR_gcd_ord_le (Q M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, p.Prime → p ≠ 2 →
    thetaR Q (Nat.gcd (ord2 p) M) ≤ C*(ord2 p:ℝ)^(1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := thetaR_le_rpow (by norm_num : (0:ℝ)<1/4)
  refine ⟨max 1 C,le_max_left _ _,fun p hp hp₂ => ?_⟩
  have hd := ord2_pos' hp hp₂
  have hg := Nat.gcd_pos_of_pos_left M hd
  calc
    _ ≤ C*(Nat.gcd (ord2 p) M:ℝ)^(1/4:ℝ) := h Q _ hg
    _ ≤ C*(ord2 p:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (by norm_num)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Vanishing atom contribution, uniformly over the allowable box parameters. -/
theorem u5_eventually {ε c : ℝ} (Q : ℕ) {C_A δ : ℝ} (hC : 0 ≤ C_A) (hδ : 0 < δ) :
    ∀ᶠ E : ℕ in atTop,
    ∑ p ∈ UB E ε c, thetaR Q (Nat.gcd (ord2 p) (Mlcm (Ypar E))) * (C_A*(ord2 p:ℝ)^(-6:ℝ)) ≤ δ := by
  classical
  obtain ⟨C,hC',hCw⟩ := thetaR_le_rpow (by norm_num : (0:ℝ)<1/4)
  let R := max (C_A*C*orderTailConstant (7/4)) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hY := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3)).comp
    (nat_real_tendsto.comp ypar_tendsto)
  filter_upwards [ypar_eventually_ge 2,hY.eventually_ge_atTop (R/δ)] with E h₂ hlarge
  let M := Mlcm (Ypar E)
  let P := UB E ε c
  let w (p : ℕ) := thetaR Q (Nat.gcd (ord2 p) M)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(ub_spec hp).1,(ub_spec hp).2.1⟩
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p ∧ w p ≤ C*(ord2 p:ℝ)^(1/4:ℝ) := by
    have hd := ord2_pos' (hP p hp).1 (hP p hp).2
    have h := hCw Q (Nat.gcd (ord2 p) M) (Nat.gcd_pos_of_pos_left M hd)
    refine ⟨zero_le_one.trans (thetaR_one_le Q _),h.trans (mul_le_mul_of_nonneg_left ?_ hC')⟩
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (by norm_num)
  have hfilter : P.filter (fun p => (Ypar E:ℝ) < (ord2 p:ℝ)) = P := by
    apply Finset.filter_true_of_mem; intro p hp; exact_mod_cast (ub_spec hp).2.2.2.1
  have hu := u5_mass_le P w (Y := (Ypar E:ℝ)) (by exact_mod_cast h₂) hC' hP hw
  rw [hfilter] at hu
  have hYp : (0:ℝ) < Ypar E := by exact_mod_cast (show 0 < Ypar E from by omega)
  have hmain : R*(Ypar E:ℝ)^(-3:ℝ) ≤ δ := by
    rw [Real.rpow_neg hYp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hYp _)]
    simpa only [Function.comp_apply,mul_comm δ] using (div_le_iff₀ hδ).1 hlarge
  calc
    _ = C_A*(∑ p ∈ P,w p*(ord2 p:ℝ)^(-6:ℝ)) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ C_A*(C*orderTailConstant (7/4)*(Ypar E:ℝ)^(-3:ℝ)) := mul_le_mul_of_nonneg_left hu hC
    _ ≤ R*(Ypar E:ℝ)^(-3:ℝ) := by
      have hR' : C_A*(C*orderTailConstant (7/4)) ≤ R := by
        rw [← mul_assoc]; exact le_max_left _ _
      rw [← mul_assoc C_A]
      exact mul_le_mul_of_nonneg_right hR' (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := hmain

lemma u4_eventually {ε c : ℝ} (Q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ E : ℕ in atTop,
    ∑ p ∈ (UB E ε c).filter (fun p => (ord2 p:ℝ) < (p:ℝ)^(1/3:ℝ)),
      thetaR Q (Fp (Mlcm (Ypar E)) p)/(p:ℝ) ≤ δ := by
  classical
  obtain ⟨C,hC,h⟩ := thetaR_le_rpow (by norm_num : (0:ℝ)<1/24)
  let R := max (C*orderTailConstant (3/2)) 0
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/8)).comp (nat_real_tendsto.comp ypar_tendsto)
  filter_upwards [ypar_eventually_ge 2,ht.eventually_ge_atTop (R/δ)] with E hy hlarge
  let P := UB E ε c
  let M := Mlcm (Ypar E)
  let w (p : ℕ) := thetaR Q (Fp M p)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(ub_spec hp).1,(ub_spec hp).2.1⟩
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p ∧ w p ≤ C*(p:ℝ)^(1/24:ℝ) := by
    have hp1 : 0 < p-1 := Nat.sub_pos_of_lt (hP p hp).1.one_lt
    have hg : 0 < Fp M p := Nat.gcd_pos_of_pos_left _ hp1
    refine ⟨zero_le_one.trans (thetaR_one_le Q _),(h Q _ hg).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast (Nat.le_of_dvd hp1 (Nat.gcd_dvd_left _ _)).trans (Nat.sub_le _ _)
  have hf : P.filter (fun p => (Ypar E:ℝ) < (ord2 p:ℝ) ∧ (ord2 p:ℝ) < (p:ℝ)^(1/3:ℝ)) =
      P.filter (fun p => (ord2 p:ℝ) < (p:ℝ)^(1/3:ℝ)) := by
    ext p
    simp only [mem_filter]
    exact ⟨fun ⟨hp,_,hs⟩ => ⟨hp,hs⟩,fun ⟨hp,hs⟩ => ⟨hp,by exact_mod_cast (ub_spec hp).2.2.2.1,hs⟩⟩
  have hu := u4_mass_le P w (Y := (Ypar E:ℝ)) (by exact_mod_cast hy) hC hP hw
  rw [hf] at hu
  have hR' : C*orderTailConstant (3/2) ≤ R := le_max_left _ _
  refine hu.trans ((mul_le_mul_of_nonneg_right hR' (by positivity)).trans ?_)
  have hYp : (0:ℝ) < Ypar E := by exact_mod_cast (show 0 < Ypar E from by omega)
  rw [Real.rpow_neg hYp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hYp _)]
  simpa only [Function.comp_apply,mul_comm δ] using (div_le_iff₀ hδ).1 hlarge

end E3.R
