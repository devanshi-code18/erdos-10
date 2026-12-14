import E6.SignedCompactCoreGeometry
import E6.SignedFullScale

/-! # Uniform compact-core freezing even with the full exponent range -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond
open scoped Topology Classical
noncomputable section

lemma sum_lacunary_le (L : ℕ) : (∑ i∈range L,(2^(i+1):ℕ))≤2*2^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (2*2^L)+2^(L+1) := Nat.add_le_add_right ih _
      _ = _ := by rw [pow_succ]; ring

lemma dyadic_avg_shift_le (L : ℕ) (hL : 0<L) (α β : ℝ) :
    ‖dyadic L (α+β)-dyadic L α‖ ≤ (8*Real.pi*((2^L:ℕ):ℝ)*|β|)/(L:ℝ) := by
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  unfold dyadic
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hL'.le
  calc
    _ ≤ ∑ i∈range L, ‖phase ((2^(i+1):ℕ)*(α+β))-phase ((2^(i+1):ℕ)*α)‖ := norm_sum_le _ _
    _ ≤ ∑ i∈range L, 4*Real.pi*(((2^(i+1):ℕ):ℝ)*|β|) := by
      apply sum_le_sum
      intro i _
      rw [mul_add]
      have h := phase_sub_le (((2^(i+1):ℕ):ℝ)*α) (((2^(i+1):ℕ):ℝ)*β)
      rwa [abs_mul,abs_of_nonneg (by positivity : 0≤((2^(i+1):ℕ):ℝ))] at h
    _ = (4*Real.pi*|β|)*(∑ i∈range L,((2^(i+1):ℕ):ℝ)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      have h : (∑ i∈range L,((2^(i+1):ℕ):ℝ))≤2*((2^L:ℕ):ℝ) := by exact_mod_cast sum_lacunary_le L
      calc
        _ ≤ (4*Real.pi*|β|)*(2*((2^L:ℕ):ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

lemma full_exponent_le {X : ℝ} (hX : 1≤X) : ((2^LL X:ℕ):ℝ)≤X := by
  have hx : 0<X := by linarith
  have hℓ : 0≤Real.logb 2 X := by rw [Real.logb]; exact div_nonneg (Real.log_nonneg hX) (Real.log_nonneg (by norm_num))
  have h := Nat.floor_le hℓ
  rw [Nat.cast_pow,show (↑(2:ℕ):ℝ)=2 by norm_num,← Real.rpow_natCast]
  rw [← Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hx]
  exact h

lemma core_length_freeze (L : ℝ→ℕ) (hLt : Tendsto L atTop atTop)
    (hLf : ∀ᶠ X : ℝ in atTop, L X≤LL X) (T : ℝ) (hT : 0≤T) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∀ α β : ℝ, |β|≤T/X →
      ‖dyadic (L X) (α+β)-dyadic (L X) α‖≤ε := by
  intro ε hε
  have hℓr : Tendsto (fun X : ℝ => (L X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hLt
  filter_upwards [hℓr.eventually_ge_atTop (max 1 (8*Real.pi*T/ε)),hLf,eventually_ge_atTop (1:ℝ)]
    with X hℓ hLf hX
  have hx : 0<X := by linarith
  have hq : (0:ℝ)<L X := by linarith [(le_max_left (1:ℝ) (8*Real.pi*T/ε)).trans hℓ]
  have hq' : 0<L X := by exact_mod_cast hq
  intro α β hβ
  refine (dyadic_avg_shift_le _ hq' α β).trans ?_
  have hh : ((2^L X:ℕ):ℝ)≤X :=
    (show ((2^L X:ℕ):ℝ)≤((2^LL X:ℕ):ℝ) by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hLf).trans
      (full_exponent_le hX)
  have hmul : ((2^L X:ℕ):ℝ)*|β|≤T := by
    calc
      _ ≤ X*(T/X) := mul_le_mul hh hβ (abs_nonneg _) hx.le
      _ = _ := by field_simp [hx.ne']
  apply (div_le_iff₀ hq).2
  have hh' : 8*Real.pi*T/ε≤(L X:ℝ) := (le_max_right _ _).trans hℓ
  have hh'' := (div_le_iff₀ hε).mp hh'
  nlinarith only [hh'',mul_le_mul_of_nonneg_left hmul (show 0≤8*Real.pi by positivity)]

lemma cpow_diff (u v : ℂ) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (j : ℕ) :
    ‖u^j-v^j‖ ≤ (j:ℝ)*‖u-v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u^(j+1)-v^(j+1)=(u^j-v^j)*u+v^j*(u-v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    have h₁ := mul_le_of_le_one_right (norm_nonneg (u^j-v^j)) hu
    have h₂ := mul_le_of_le_one_left (norm_nonneg (u-v)) (pow_le_one₀ (norm_nonneg _) hv (n := j))
    push_cast
    linarith only [h₁,h₂,ih]

def coeffDerivNorm (K : ℕ) (a : ℕ→ℝ) : ℝ := ∑ j∈range (K+1), |a j| * (j:ℝ)

lemma coeffDerivNorm_nonneg (K : ℕ) (a : ℕ→ℝ) : 0≤coeffDerivNorm K a := by
  unfold coeffDerivNorm
  exact sum_nonneg (fun _ _ => by positivity)

lemma polyEval_sub (K : ℕ) (a : ℕ→ℝ) {u v : ℂ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    ‖polyEval K a u-polyEval K a v‖≤coeffDerivNorm K a*‖u-v‖ := by
  unfold polyEval coeffDerivNorm
  rw [← sum_sub_distrib,Finset.sum_mul]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cpow_diff u v hu hv j) (abs_nonneg _)

lemma polyEval_sq_freeze (K : ℕ) (a : ℕ→ℝ) {u v : ℂ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    |‖polyEval K a u‖^2-‖polyEval K a v‖^2|≤(2*coeffNorm K a*coeffDerivNorm K a)*‖u-v‖ := by
  let x := ‖polyEval K a u‖
  let y := ‖polyEval K a v‖
  have hsum : x+y≤2*coeffNorm K a := by
    linarith only [norm_polyEval_le K a u hu,norm_polyEval_le K a v hv]
  have hdiff : |x-y|≤coeffDerivNorm K a*‖u-v‖ :=
    (abs_norm_sub_norm_le _ _).trans (polyEval_sub K a hu hv)
  have hxy : 0≤x+y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  change |x^2-y^2|≤_
  rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,abs_of_nonneg hxy]
  calc
    _ ≤ (coeffDerivNorm K a*‖u-v‖)*(2*coeffNorm K a) :=
      mul_le_mul hdiff hsum (by dsimp [x,y]; positivity)
        (mul_nonneg (coeffDerivNorm_nonneg _ _) (norm_nonneg _))
    _ = _ := by ring

end
end Erdos10.Explicit.Signed
