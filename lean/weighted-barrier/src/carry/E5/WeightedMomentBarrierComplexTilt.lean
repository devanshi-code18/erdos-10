import E5.WeightedMomentBarrierStatement

/-! # Transfer a real absolute tilted bound to small complex arguments -/

namespace Erdos10.WeightedBarrier
open Filter Finset
open scoped Classical Topology
noncomputable section

/-- The absolute variation, with no complex cancellation assumed. -/
def tiltVariation (w : Weights) (L : ℕ) (ρ : ℝ) : ℝ :=
  ∑ p∈(range (2^L)).filter Nat.Prime, |w p-1| *Real.log (p:ℝ)*ρ^(E4.wt p)

/-- A uniformly exponentially small real absolute variation across the tilt range. -/
def TiltVariationBound (w : Weights) : Prop :=
  ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ ρ : ℝ,
    0<ρ → (416/1000:ℝ)≤ρ/(1+ρ) → ρ/(1+ρ)≤584/1000 →
    tiltVariation w L ρ ≤ C*Real.exp (-δ*(L:ℝ))*(1+ρ)^L

lemma norm_tiltArg {ρ φ : ℝ} (hρ : 0≤ρ) : ‖tiltArg ρ φ‖=ρ := by
  rw [tiltArg,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_of_nonneg hρ,mul_one]

lemma norm_tilt_difference_le (w : Weights) (L : ℕ) {ρ φ : ℝ} (hρ : 0≤ρ) :
    ‖tiltSum w L (tiltArg ρ φ)-tiltSum unitWeights L (tiltArg ρ φ)‖≤tiltVariation w L ρ := by
  let S := (range (2^L)).filter Nat.Prime
  let z := tiltArg ρ φ
  have he : tiltSum w L z-tiltSum unitWeights L z =
      ∑ p∈S, (((w p-1)*Real.log (p:ℝ) : ℝ):ℂ)*z^(E4.wt p) := by
    unfold tiltSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun p hp=>?_)
    simp only [unitWeights, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  change ‖tiltSum w L z-tiltSum unitWeights L z‖≤tiltVariation w L ρ
  rw [he]
  calc
    _ ≤ ∑ p∈S,‖(((w p-1)*Real.log (p:ℝ) : ℝ):ℂ)*z^(E4.wt p)‖ := norm_sum_le _ _
    _ = _ := by
      unfold tiltVariation
      refine sum_congr rfl (fun p hp=>?_)
      rw [norm_mul,norm_pow,norm_tiltArg hρ,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (Real.log_natCast_nonneg p)]

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu : 0≤u) (hu' : u≤1/2) :
    Real.exp (-2*u)≤1-u := by
  have h₀ : 0<1-u := by linarith
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at hv
  have hi : (1-u)⁻¹-1≤2*u := by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ h₀]
    have h := mul_nonneg hu (show 0≤1-2*u by linarith)
    nlinarith only [h]
  have hh : -2*u≤Real.log (1-u) := by linarith only [hv,hi]
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log h₀)

/-- A uniform sector correction; the denominator of the main term also stays nonzero. -/
lemma tiltMain_norm_lower {T : ℝ} (hT : 0<T) {L : ℕ} (hL : 0<(L:ℝ)) (hLT : T^2≤(L:ℝ))
    {ρ φ : ℝ} (h : TiltRange T L ρ φ) :
    (Real.exp (-(T^2))/2)*(1+ρ)^L≤‖tiltMain L (tiltArg ρ φ)‖ := by
  obtain ⟨hρ,hq₁,hq₂,hφ⟩ := h
  let z := tiltArg ρ φ
  have hz : ‖z‖=ρ := norm_tiltArg hρ.le
  have hs : Real.sqrt (L:ℝ)>0 := Real.sqrt_pos.mpr hL
  have hφ' : |φ| *Real.sqrt (L:ℝ)≤T := (le_div_iff₀ hs).mp hφ
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs.le) hφ' 2
  rw [mul_pow,sq_abs,Real.sq_sqrt hL.le] at hsq
  have hφ₂ : φ^2≤1 := by
    apply le_of_mul_le_mul_right _ hL
    simpa only [one_mul] using hsq.trans hLT
  have hRe : z.re=ρ*Real.cos φ := by
    simp [z,tiltArg,Complex.mul_re,Complex.mul_im,Complex.exp_re]
  have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
  have hcos := mul_le_mul_of_nonneg_left hc hρ.le
  have hn : (1+ρ)*(1-φ^2/2)≤‖1+z‖ := by
    refine le_trans ?_ (Complex.re_le_norm (1+z))
    simp only [Complex.add_re,Complex.one_re,hRe]
    nlinarith only [hcos,sq_nonneg φ]
  have hu := exp_neg_two_mul_le_one_sub (u:=φ^2/2) (by positivity) (by linarith)
  have hlow : (1+ρ)*Real.exp (-φ^2)≤‖1+z‖ := by
    rw [show -φ^2= -2*(φ^2/2) by ring]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hn
  have hpos : 0<‖1+z‖ := lt_of_lt_of_le (by positivity) hlow
  have hhi : ‖1+z‖≤1+ρ := by simpa only [norm_one,hz] using norm_add_le (1:ℂ) z
  have hf : (1/2:ℝ)≤‖2*z/(1+z)‖ := by
    rw [norm_div,norm_mul,Complex.norm_ofNat,hz]
    have hq : (1/2:ℝ)≤2*ρ/(1+ρ) := by
      rw [mul_div_assoc]
      linarith only [hq₁]
    exact hq.trans (div_le_div_of_nonneg_left (by positivity) hpos hhi)
  have hp : (1+ρ)^L*Real.exp (-(T^2))≤‖1+z‖^L := by
    have h₁ := pow_le_pow_left₀ (show 0≤(1+ρ)*Real.exp (-φ^2) by positivity) hlow L
    rw [mul_pow,← Real.exp_nat_mul] at h₁
    have h₂ : Real.exp (-(T^2))≤Real.exp ((L:ℝ)*(-φ^2)) := Real.exp_le_exp.mpr (by linarith only [hsq])
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₁
  change _≤‖tiltMain L z‖
  rw [tiltMain,norm_mul,norm_pow]
  have hh := mul_le_mul hf hp (by positivity : 0≤(1+ρ)^L*Real.exp (-(T^2))) (norm_nonneg _)
  nlinarith only [hh]

/-- The real absolute bound suffices for both real and complex statements. -/
theorem tiltPerturbation_of_variation {w : Weights} (hw : TiltVariationBound w) : TiltPerturbation w := by
  intro T hT
  obtain ⟨δ,C,hδ,hC,hw⟩ := hw
  let b := Real.exp (-(T^2))/2
  have hb : 0<b := by dsimp [b]; positivity
  refine ⟨δ,C/b,hδ,by positivity,?_⟩
  have hLT := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max 1 (T^2))
  filter_upwards [hw,hLT] with L hvar hL ρ φ hr
  have hL₁ : (1:ℝ)≤L := (le_max_left _ _).trans hL
  have hT' : T^2≤(L:ℝ) := (le_max_right _ _).trans hL
  have hnorm := tiltMain_norm_lower hT (by linarith : 0<(L:ℝ)) hT' hr
  change b*(1+ρ)^L≤_ at hnorm
  have h0 := norm_tilt_difference_le w L (φ:=φ) hr.1.le
  have h1 := hvar ρ hr.1 hr.2.1 hr.2.2.1
  have h2 : (1+ρ)^L≤‖tiltMain L (tiltArg ρ φ)‖/b := by
    rw [le_div_iff₀ hb,mul_comm]
    exact hnorm
  calc
    _ ≤ tiltVariation w L ρ := h0
    _ ≤ _ := h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

end
end Erdos10.WeightedBarrier
