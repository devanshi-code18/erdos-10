import E6.SignedModelEnergy
import E6.SignedModelTransfer
import E6.GRH

/-! # Geometric bounds and periodicity for the explicit prime-free spectrum -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Classical Topology

noncomputable section

lemma phase_nat_mul (n : ℕ) (β : ℝ) : phase ((n:ℝ)*β)=(phase β)^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,← ih]
    simp only [phase_eq_ex',ex_add]

lemma norm_model_v_le_dZ (w : Layout) (X β : ℝ) (hβ : 0<Erdos10.GRH.dZ β) :
    ‖V w X β‖≤1/(2*Erdos10.GRH.dZ β) := by
  have hI : ∃ A B : ℕ, modelRange w X=Icc A B := by
    cases w
    · refine ⟨⌊X-10*((2^bitLength X:ℕ):ℝ)⌋₊+1,⌊2*X⌋₊,?_⟩
      ext i; simp only [modelRange,mem_Ioc,mem_Icc]; omega
    · exact ⟨1,⌊X⌋₊,rfl⟩
  obtain ⟨A,B,hAB⟩ := hI
  let v := phase β
  have hv : ‖v‖=1 := by simp [v,phase_eq_ex',norm_ex]
  have hzm1 : ‖v-1‖=2*|Real.sin (Real.pi*β)| := by
    dsimp [v,phase]
    rw [show 2*Real.pi*Complex.I*(β:ℂ)=Complex.I*((2*Real.pi*β:ℝ):ℂ) by push_cast; ring]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show 2*Real.pi*β/2=Real.pi*β by ring]
    norm_num
  have hz : 0<‖v-1‖ := by
    rw [hzm1]
    linarith [Erdos10.GRH.abs_sin_ge β]
  have hne : v≠1 := by intro h; rw [h,sub_self,norm_zero] at hz; linarith
  unfold V
  rw [hAB]
  simp_rw [phase_nat_mul]
  change ‖∑ n∈Icc A B,v^n‖≤_
  have hsum : ∑ n∈Icc A B,v^n = v^A*(∑ i∈range (B+1-A),v^i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by rw [pow_add])
  rw [hsum,norm_mul,norm_pow,hv,one_pow,one_mul,geom_sum_eq hne,norm_div]
  have hnum : ‖v^(B+1-A)-1‖≤2 := by
    have hb := norm_sub_le (v^(B+1-A)) (1:ℂ)
    rw [norm_pow,hv,one_pow,norm_one] at hb
    norm_num at hb ⊢
    exact hb
  calc
    _ ≤ 2/‖v-1‖ := div_le_div_of_nonneg_right hnum hz.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hz (by positivity),hzm1]
      linarith [Erdos10.GRH.abs_sin_ge β]

lemma dZ_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β|≤1/2) : Erdos10.GRH.dZ β=|β| := by
  unfold Erdos10.GRH.dZ
  have hle : |β-(round β:ℝ)|≤|β| := by simpa using (round_le β (0:ℤ))
  have hge : |β|≤|β-(round β:ℝ)| := by
    by_cases h : round β=0
    · simp [h]
    · have ht : (1:ℝ)≤|(round β:ℝ)| := by
        exact_mod_cast (Int.one_le_abs h)
      have hh := abs_sub_abs_le_abs_sub (round β:ℝ) β
      rw [abs_sub_comm] at hh
      linarith only [ht,hh,hβ]
  exact le_antisymm hle hge

lemma norm_model_v_le_abs (w : Layout) (X β : ℝ) (hβ : 0 < |β|) (hβ' : |β| ≤ 1/2) :
    ‖V w X β‖ ≤ 1/(2 * |β|) := by
  have h := dZ_eq_abs_of_abs_le_half hβ'
  simpa only [h] using norm_model_v_le_dZ w X β (by rw [h]; exact hβ)

lemma model_v_one_period (w : Layout) (X : ℝ) : Function.Periodic (V w X) 1 := by
  intro t
  unfold V
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_add,mul_one,phase_eq_ex',ex_add,← phase_eq_ex',← phase_eq_ex']
  have h : phase (n:ℝ)=1 := by exact_mod_cast phase_int (n:ℤ)
  rw [h,mul_one]

lemma norm_model_v_even (w : Layout) (X t : ℝ) : ‖V w X (-t)‖=‖V w X t‖ := by
  have h : V w X (-t)=(starRingEnd ℂ) (V w X t) := by
    unfold V
    simp only [mul_neg,phase_eq_ex',map_sum,conj_ex]
  rw [h,Complex.norm_conj]

lemma model_half_energy (w : Layout) (X : ℝ) :
    (∫ β in Set.Icc (0:ℝ) (1/2),‖V w X β‖^2) = ((modelRange w X).card:ℝ)/2 ∧
    (∫ β in Set.Icc (-(1/2):ℝ) 0,‖V w X β‖^2) = ((modelRange w X).card:ℝ)/2 := by
  let f (β : ℝ) := ‖V w X β‖^2
  have hf : Continuous f := (cont_V w X).norm.pow 2
  have hp : Function.Periodic f 1 := fun β => by dsimp [f]; rw [model_v_one_period w X β]
  have htime := hp.intervalIntegral_add_eq (-(1/2)) 0
  norm_num at htime
  have hv : (∫ β in (0:ℝ)..1,f β)=((modelRange w X).card:ℝ) := by
    rw [intervalIntegral_eq_Icc]; exact integral_model_sq w X
  have hsym : (∫ β in (-(1/2):ℝ)..0,f β)=∫ β in (0:ℝ)..(1/2),f β := by
    have he (β : ℝ) : f (-β)=f β := by dsimp [f]; rw [norm_model_v_even]
    simpa only [he,neg_zero,neg_neg] using
      (intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := (1/2:ℝ))).symm
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-(1/2):ℝ) 0) (hf.intervalIntegrable (μ := volume) 0 (1/2))
  rw [htime,hv,hsym] at hsum
  have hu : (∫ β in (0:ℝ)..(1/2),f β)=((modelRange w X).card:ℝ)/2 := by
    linarith only [hsum]
  constructor
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact hu
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤0)]
    exact hsym.trans hu

end
end Erdos10.Explicit.Signed
