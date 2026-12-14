import E6.SignedModelGeometry
import E6.SignedArcGeometry

/-! # Freezing the lacunary sum at a reduced arc center -/

namespace Erdos10.Explicit.Signed

open Finset Filter Asymptotics Erdos10.Uncond
open scoped Classical Topology

noncomputable section

lemma phase_global_sub_one (x : ℝ) : ‖phase x-1‖ ≤ 4*Real.pi*|x| := by
  by_cases h : 2*Real.pi*|x|≤1
  · simpa only [← mul_assoc,show (2:ℝ)*2=4 by norm_num] using phase_sub_one_le x h
  · have hb := norm_sub_le (phase x) (1:ℂ)
    rw [phase_eq_ex',norm_ex,norm_one] at hb
    rw [phase_eq_ex']
    linarith only [hb,lt_of_not_ge h]

lemma phase_sub_le (x y : ℝ) : ‖phase (x+y)-phase x‖≤4*Real.pi*|y| := by
  simp only [phase_eq_ex',ex_add]
  rw [← mul_sub_one,norm_mul,norm_ex,one_mul]
  exact phase_global_sub_one y

lemma dyadic_shift_le (L : ℕ) (α β : ℝ) :
    ‖dyadic L (α+β)-dyadic L α‖ ≤ 4*Real.pi*((2^L:ℕ):ℝ)*|β| := by
  by_cases h : L=0
  · subst L; simp [dyadic]; positivity
  have hL : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold dyadic
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ ∑ i∈range L, ‖phase ((2^(i+1):ℕ)*(α+β))-phase ((2^(i+1):ℕ)*α)‖ := norm_sum_le _ _
    _ ≤ ∑ _∈range L, 4*Real.pi*((2^L:ℕ):ℝ)*|β| := by
      apply sum_le_sum
      intro i hi
      rw [mul_add]
      have hb := phase_sub_le (((2^(i+1):ℕ):ℝ)*α) (((2^(i+1):ℕ):ℝ)*β)
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤((2^(i+1):ℕ):ℝ))] at hb
      have hp : ((2^(i+1):ℕ):ℝ)≤((2^L:ℕ):ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [← mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (abs_nonneg _))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

lemma real_pow_diff (x y : ℝ) (hx0 : 0≤x) (hy0 : 0≤y) (hx : x≤1) (hy : y≤1) (n : ℕ) :
    |x^n-y^n|≤(n:ℝ)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1)=(x^n-y^n)*x+y^n*(x-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hx0,abs_of_nonneg (pow_nonneg hy0 _)]
    have h₁ := mul_le_mul ih hx hx0 (by positivity : 0≤(n:ℝ)*|x-y|)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hy0 hy (n := n)) (abs_nonneg (x-y))
    push_cast
    linarith

lemma dyadic_power_shift_le (L j : ℕ) (α β : ℝ) :
    |‖dyadic L (α+β)‖^(2*j)-‖dyadic L α‖^(2*j)| ≤
      ((2*j:ℕ):ℝ)*(4*Real.pi*((2^L:ℕ):ℝ)*|β|) := by
  have h := real_pow_diff ‖dyadic L (α+β)‖ ‖dyadic L α‖ (norm_nonneg _) (norm_nonneg _)
    (norm_dyadic_le _ _) (norm_dyadic_le _ _) (2*j)
  exact h.trans (mul_le_mul_of_nonneg_left
    ((abs_norm_sub_norm_le _ _).trans (dyadic_shift_le _ _ _)) (Nat.cast_nonneg _))

theorem log_weighted_shift_small (A : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^A*((2^bitLength X:ℕ):ℝ)≤ε*X := by
  let c := Real.log 2
  have hc : 0<c := by dsimp [c]; positivity
  let s (X : ℝ) := Real.sqrt (Real.logb 2 X)
  have hs : Tendsto s atTop atTop := by
    simp only [s,Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (Real.tendsto_logb_atTop (by norm_num))
  have hz : Tendsto (fun t : ℝ => c^A * (t^(2*A:ℕ)*Real.exp (-c*t))) atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*A:ℕ):ℝ) c hc
    simp_rw [Real.rpow_natCast] at h
    simpa using tendsto_const_nhds.mul h
  have hsmall := (tendsto_order.1 (hz.comp hs)).2 ε hε
  filter_upwards [hsmall,eventually_logb_ge 1] with X hsmall hX
  obtain ⟨hl,hX⟩ := hX
  have hl' : 1≤Real.logb 2 X := by exact_mod_cast hl
  have hS : s X ^2 = Real.logb 2 X := Real.sq_sqrt (by linarith)
  have hlog : Real.log X = c * s X^2 := by
    rw [hS,Real.logb,div_eq_mul_inv]
    dsimp [c]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
  have hpow : ((2^bitLength X:ℕ):ℝ) ≤ X * Real.exp (-c*s X) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc
      _ ≤ (2:ℝ)^(Real.logb 2 X-s X) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (bitLength_le X hl')
      _ = _ := by
        rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hX,
          Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        dsimp [c]; ring_nf
  rw [hlog,mul_pow,← pow_mul]
  calc
    _ ≤ (c^A*(s X)^(2*A:ℕ))*(X*Real.exp (-c*s X)) :=
      mul_le_mul_of_nonneg_left hpow (by dsimp [s]; positivity)
    _ = (c^A*((s X)^(2*A:ℕ)*Real.exp (-c*s X)))*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hX.le

lemma cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have hh := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (show (0:ℝ)<1/12 by norm_num)).eventuallyLE
  have hmono : ∀ᶠ X : ℝ in atTop, X^(1/4:ℝ)≤cutoff X := by
    filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with X h hX
    have hx : 0<X := by linarith
    have hl : 0<Real.log X := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    apply (le_div_iff₀ (pow_pos hl _)).2
    calc
      _ ≤ X^(1/4:ℝ)*X^(1/12:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  exact tendsto_atTop_mono' _ hmono (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num))

end
end Erdos10.Explicit.Signed
