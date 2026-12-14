import DyadicGRH.Magnitude
import DyadicGRH.Imprimitive

/-! # Principal character: the zeta explicit formula and the missing powers of two -/

namespace DyadicGRH

open Real Complex Finset

noncomputable section

private def zetaErr (n : ℕ) : ℝ := ‖(Chebyshev.psi (n:ℝ):ℂ)-(n:ℂ)‖

private def scale (n : ℕ) : ℝ := Real.sqrt (n:ℝ)*(Real.log (n:ℝ))^2

private lemma scale_pos {n : ℕ} (hn : 2≤n) : 0<scale n := by
  unfold scale
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  exact mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (Real.log_pos (by linarith)) _)

private lemma zero_inv_bound {z : ℂ} (hz : z.re=1/2) : 1/‖z‖≤3/(1+|z.im|) := by
  have hR := Complex.abs_re_le_norm z
  rw [hz,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hR
  have hI := Complex.abs_im_le_norm z
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

private lemma norm_zeta_zero_terms (hRH : RiemannHypothesis) {x T : ℝ} (hx : 0<x) :
    ‖∑ s ∈ E4RH.Z (-T) T, (x:ℂ)^s/s*(riemannZeta.order s:ℂ)‖ ≤
      3*Real.sqrt x*(∑ s ∈ E4RH.Z (-T) T, E4RH.mult s*(1/(1+|s.im|))) := by
  calc
    _ ≤ ∑ s ∈ E4RH.Z (-T) T, ‖(x:ℂ)^s/s*(riemannZeta.order s:ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun s hs => ?_
      have hr := E4RH.re_of_RH hRH hs
      have hm := E4RH.mult_nonneg_of_mem hs
      rw [norm_mul,show ((x:ℂ)^s/s) = E4RH.pk x s from rfl,E4RH.norm_pk _ hx,hr,
        ← Real.sqrt_eq_rpow,Complex.norm_intCast,abs_of_nonneg (by exact_mod_cast E4RH.order_nonneg s (E4RH.ne_one_of_mem_Z hs))]
      have hh := mul_le_mul_of_nonneg_left (zero_inv_bound hr) (show 0≤Real.sqrt x*E4RH.mult s by positivity)
      change Real.sqrt x/‖s‖*E4RH.mult s ≤ _
      calc
        _ = (Real.sqrt x*E4RH.mult s)*(1/‖s‖) := by ring
        _ ≤ (Real.sqrt x*E4RH.mult s)*(3/(1+|s.im|)) := hh
        _ = _ := by ring

/-- Ordinary zeta explicit formula implies the desired one-sided prime number estimate. -/
theorem zeta_psi_sqrt_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 2≤n → zetaErr n ≤ C*scale n := by
  obtain ⟨C,X₀,hE⟩ := E4RH.explicit_window hRH
  obtain ⟨A,hA⟩ := E4RH.localZeroCount_of_RH hRH
  have hA0 := E4RH.A_nonneg hA
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let C' := max C 0 + 24*A*(4+1/Real.log 2)
  let B := ⌈max 5 X₀⌉₊
  let Csmall := ∑ n ∈ range (B+1), zetaErr n / scale n
  have hCsmall : 0≤Csmall := by
    refine sum_nonneg fun n _ => div_nonneg (norm_nonneg _) ?_
    unfold scale; positivity
  refine ⟨C'+Csmall,by dsimp [C']; positivity,fun n hn => ?_⟩
  by_cases hB : B≤n
  · have hp : max 5 X₀≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hB)
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hx0 : 0<(n:ℝ) := by linarith
    have hE' := hE (n:ℝ) ((le_max_right _ _).trans hp)
    obtain ⟨T,hT,hT',ht⟩ := hE'
    have hT0 : 0≤T := (pow_nonneg hx0.le _).trans hT
    have hzero := ht (n:ℝ) ⟨le_rfl,by linarith⟩
    have hlogx : Real.log 2≤Real.log (n:ℝ) := Real.log_le_log (by norm_num) hn'
    have h1 : Real.log (T+4)≤4*Real.log (n:ℝ) :=
      (log_envelopes hn' hT hT' (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)≤n)).2.2.1
    have h2 : Real.log ((⌊T⌋₊:ℝ)+1)≤4*Real.log (n:ℝ) := by
      exact (Real.log_le_log (by positivity) (show (⌊T⌋₊:ℝ)+1≤T+4 by linarith [Nat.floor_le hT0])).trans h1
    have hlogs : 1+Real.log ((⌊T⌋₊:ℝ)+1) ≤ (4+1/Real.log 2)*Real.log (n:ℝ) := by
      have hl : 1≤(1/Real.log 2)*Real.log (n:ℝ) := by
        rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hlog2,one_mul]
        exact hlogx
      nlinarith only [h2,hl]
    have hz := E4RH.zero_sum_bound hA T 0 hT0 (fun z => 1/(1+|z.im|)) (fun _ => by positivity)
      (fun z k hk _ => by
        rw [sub_zero] at hk
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add_right hk _))
    simp only [abs_zero,zero_add,mul_zero] at hz
    have hsum : (∑ s ∈ E4RH.Z (-T) T, E4RH.mult s*(1/(1+|s.im|))) ≤
        8*A*(4+1/Real.log 2)*(Real.log (n:ℝ))^2 := by
      refine hz.trans ?_
      have hh := E4RH.sum_inv_le_log (⌊T⌋₊+1)
      rw [Nat.cast_add,Nat.cast_one] at hh
      have hq : (1:ℝ)≤(⌊T⌋₊:ℝ)+1 := by
        have h : (0:ℝ)≤(⌊T⌋₊:ℝ) := Nat.cast_nonneg _
        linarith
      have hnon : 0≤1+Real.log ((⌊T⌋₊:ℝ)+1) := by
        have h := Real.log_nonneg hq
        linarith
      have hf : 0≤2*A*Real.log (T+4) := by have h := Real.log_nonneg (show 1≤T+4 by linarith); positivity
      calc
        _ ≤ 2*A*Real.log (T+4)*(1+Real.log ((⌊T⌋₊:ℝ)+1)) := mul_le_mul_of_nonneg_left hh hf
        _ ≤ (2*A*(4*Real.log (n:ℝ)))*((4+1/Real.log 2)*Real.log (n:ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hlogs hnon (by positivity)
        _ = _ := by ring
    let Z := ∑ s ∈ E4RH.Z (-T) T, (n:ℂ)^s/s*(riemannZeta.order s:ℂ)
    have hZ : ‖Z‖ ≤ (24*A*(4+1/Real.log 2))*scale n := by
      unfold Z scale
      refine (norm_zeta_zero_terms hRH hx0).trans ?_
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤3*Real.sqrt (n:ℝ))).trans_eq (by ring)
    have hEbound : ‖(Chebyshev.psi (n:ℝ):ℂ)-(n:ℂ)+Z‖ ≤ max C 0*scale n := by
      refine hzero.trans ?_
      unfold scale
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul (le_max_left _ _) (root_le_for_pow (by linarith)) (by positivity) (le_max_right _ _)
    have h := norm_sub_le ((Chebyshev.psi (n:ℝ):ℂ)-(n:ℂ)+Z) Z
    rw [add_sub_cancel_right] at h
    change zetaErr n ≤ _
    refine h.trans ((add_le_add hEbound hZ).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCsmall) (scale_pos hn).le
  · have hnS : n ∈ range (B+1) := mem_range.mpr (by omega)
    have hsmall : zetaErr n / scale n ≤ Csmall := single_le_sum
      (f := fun m => zetaErr m/scale m)
      (fun m _ => div_nonneg (norm_nonneg _) (by unfold scale; positivity)) hnS
    exact ((div_le_iff₀ (scale_pos hn)).1 hsmall).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by dsimp [C']; positivity)) (scale_pos hn).le)

/-- Tail at the trivial character differs from ordinary zeta by at most one `log x`. -/
theorem principal_twist_sqrt_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0≤C ∧ ∀ (k n : ℕ), 0<k → dyadic k≤n →
      ‖psiTwist (1:DirichletCharacter ℂ (dyadic k)) n-(n:ℂ)‖ ≤ C*scale n := by
  obtain ⟨C,hC,hZ⟩ := zeta_psi_sqrt_of_RH hRH
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C+1/Real.log 2,by positivity,fun k n hk hn => ?_⟩
  have h₂ : 2≤n := (show 2^1≤(2:ℕ)^k from pow_le_pow_right₀ (by norm_num) hk).trans hn
  have h₂' : (2:ℝ)≤n := by exact_mod_cast h₂
  have hK := principal_two_pow_psi_error_le hk (x := (n:ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hK
  have hA : psiTwist (1:DirichletCharacter ℂ (dyadic k)) n =
      ∑ a ∈ Ioc 0 n, (1:DirichletCharacter ℂ (dyadic k)) a*(ArithmeticFunction.vonMangoldt a:ℂ) := by
    unfold psiTwist
    rw [← sum_subset (show Ioc 0 n⊆range (n+1) by intro m hm; rw [mem_range]; have := (mem_Ioc.mp hm).2; omega)]
    · exact sum_congr rfl fun m _ => by simp [twistCoeff,mul_comm]
    · intro m hm hnot
      have hm0 : m=0 := by simp only [mem_range,mem_Ioc] at *; omega
      subst m; simp [twistCoeff]
  have hLog : Real.log (n:ℝ)≤1/Real.log 2*scale n := by
    have hp : Real.log 2≤Real.log (n:ℝ) := Real.log_le_log (by norm_num) h₂'
    have hR : 1≤Real.sqrt (n:ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by linarith)
    have h := mul_le_mul_of_nonneg_right hp (hl2.le.trans hp)
    have hC : Real.log 2*Real.log (n:ℝ) ≤ scale n := h.trans (by
      unfold scale
      simpa only [pow_two] using le_mul_of_one_le_left (by positivity : 0≤Real.log (n:ℝ)*Real.log (n:ℝ)) hR)
    rwa [mul_comm (Real.log 2),← le_div_iff₀ hl2,div_eq_mul_inv,mul_comm _ (Real.log 2)⁻¹,← one_div] at hC
  let Z := (Chebyshev.psi (n:ℝ):ℂ)
  have hd : psiTwist (1:DirichletCharacter ℂ (dyadic k)) n-(n:ℂ) =
      (psiTwist (1:DirichletCharacter ℂ (dyadic k)) n-Z)+(Z-(n:ℂ)) := by ring
  have hD : ‖psiTwist (1:DirichletCharacter ℂ (dyadic k)) n-Z‖ ≤ Real.log (n:ℝ) := by
    rw [hA]
    exact hK
  have hE : ‖Z-(n:ℂ)‖ ≤ C*scale n := hZ n h₂
  rw [hd]
  exact (norm_add_le _ _).trans ((add_le_add (hD.trans hLog) hE).trans_eq (by ring))

end
end DyadicGRH
