import E6.SignedFullScale
import E6.SignedPolyCircle
import E6.SignedMinorSup

/-! # Combining the complex and radial large-value bounds without changing lengths -/

namespace Erdos10.Explicit.Signed
open Finset Filter Asymptotics MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

lemma one_sub_log_taylor (x : ℝ) (hx : |x|<1) (n : ℕ) :
    -(∑ i∈range n,x^(i+1)/(i+1))- |x|^(n+1)/(1-|x|) ≤ Real.log (1-x) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  linarith only [(abs_le.mp h).1]

lemma deviationRate_uncond_witness : (6001/10000:ℝ)*Real.log 2 < deviationRate (8413/10000) := by
  unfold deviationRate
  have h₁ : (1+8413/10000:ℝ)=2*(1-1587/20000) := by norm_num
  have h₂ : (1-8413/10000:ℝ)=(1-(-337/1250))/2^3 := by norm_num
  rw [h₁,h₂,Real.log_mul (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_pow]
  have hA := one_sub_log_taylor (1587/20000) (by norm_num) 12
  have hB := one_sub_log_taylor (-337/1250) (by norm_num) 12
  have hL := Real.log_two_gt_d9
  norm_num [Finset.sum_range_succ] at hA hB hL ⊢
  nlinarith only [hA,hB,hL]

lemma deviationRate_grh_witness : (10001/20000:ℝ)*Real.log 2 < deviationRate (78/100) := by
  unfold deviationRate
  have h₁ : (1+78/100:ℝ)=2*(1-11/100) := by norm_num
  have h₂ : (1-78/100:ℝ)=(1-3/25)/2^2 := by norm_num
  rw [h₁,h₂,Real.log_mul (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_pow]
  have hA := one_sub_log_taylor (11/100) (by norm_num) 12
  have hB := one_sub_log_taylor (3/25) (by norm_num) 12
  have hL := Real.log_two_gt_d9
  norm_num [Finset.sum_range_succ] at hA hB hL ⊢
  nlinarith only [hA,hB,hL]

lemma LL_logb_ratio : Tendsto (fun X : ℝ => (LL X:ℝ)/Real.logb 2 X) atTop (nhds 1) := by
  simpa only [inv_div,inv_one] using (tendsto_logb_div_LL.inv₀ (by norm_num))

lemma log_power_margin (γ : ℝ) (hγ : 0<γ) (C : ℝ) (hC : 0≤C) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, C*X^(1-γ:ℝ)*(Real.log X)^8≤ε*X := by
  intro ε hε
  let d := ε/(C+1)
  have hd : 0<d := by dsimp [d]; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (8:ℝ) hγ).bound hd
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with X h hX
  have hX₀ : 0<X := by linarith
  have hL : 0≤Real.log X := Real.log_nonneg (by linarith)
  rw [show (8:ℝ)=(8:ℕ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hL _),Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _)] at h
  have hCd : C*d≤ε := by
    have hh : d*(C+1)=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hd.le]
  calc
    _ ≤ C*X^(1-γ:ℝ)*(d*X^γ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C*d*X := by
      rw [show C*X^(1-γ:ℝ)*(d*X^γ)=C*d*(X^(1-γ:ℝ)*X^γ) by ring,← Real.rpow_add hX₀]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCd hX₀.le

lemma log_power_exception (L : ℝ→ℕ)
    (hL : Tendsto (fun X : ℝ => (L X:ℝ)/Real.logb 2 X) atTop (nhds 1))
    (δ ρ C : ℝ) (hδ : 0≤δ) (hρ : δ<ρ) (hC : 0≤C) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      C*X^(1+δ:ℝ)*(Real.log X)^8*Real.exp (-(ρ*Real.log 2)*(L X:ℝ))≤ε*X := by
  intro ε hε
  let r := (δ+ρ)/2
  have hr : δ<r := by dsimp [r]; linarith
  have hρ₀ : 0<ρ := hδ.trans_lt hρ
  have ht : r/ρ<1 := (div_lt_iff₀ hρ₀).2 (by dsimp [r]; linarith)
  have hl := (tendsto_order.1 hL).1 (r/ρ) ht
  filter_upwards [hl,log_power_margin (r-δ) (sub_pos.mpr hr) C hC ε hε,eventually_logb_ge 2]
    with X hl hE hX
  have hx : 0<X := hX.2
  have hlogb : 0<Real.logb 2 X := by
    have hh : (2:ℝ)≤Real.logb 2 X := by exact_mod_cast hX.1
    linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlen := (lt_div_iff₀ hlogb).mp hl
  have hlen' := mul_le_mul_of_nonneg_left hlen.le (show 0≤ρ*Real.log 2 by positivity)
  have heq : ρ*Real.log 2*(r/ρ*Real.logb 2 X)=r*Real.log X := by
    rw [Real.logb]
    field_simp [hlog2.ne',hρ₀.ne']
    <;> ring
  rw [heq] at hlen'
  have hExp : Real.exp (-(ρ*Real.log 2)*(L X:ℝ))≤X^(-r:ℝ) := by
    rw [Real.rpow_def_of_pos hx,mul_comm (Real.log X)]
    exact Real.exp_le_exp.mpr (by linarith only [hlen'])
  calc
    _ ≤ C*X^(1+δ:ℝ)*(Real.log X)^8*X^(-r:ℝ) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = C*X^(1-(r-δ):ℝ)*(Real.log X)^8 := by
      rw [show C*X^(1+δ:ℝ)*(Real.log X)^8*X^(-r:ℝ)=C*(X^(1+δ:ℝ)*X^(-r:ℝ))*(Real.log X)^8 by ring,
        ← Real.rpow_add hx]
      congr 3 <;> ring
    _ ≤ _ := hE

/-- Radial bad set at the single full length `LL X`. The shortened argument will
use a larger radius on the complement of this same set. -/
def radialBad (R : ℝ) (X : ℝ) : Set ℝ :=
  {α | α∈unitInterval ∧ R<‖dyadic (LL X) α‖}

lemma radialBad_measurable (R X : ℝ) : MeasurableSet (radialBad R X) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const (cont_dyadic (LL X)).norm.measurable)

/-- Pintz--Ruzsa I, §7 Corollary 1 or 2 at full length. The exponent 97 is a
weaker common form of the logarithmic saving, sufficient here. -/
def PRRadialInput (R δ : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop,
    volume.real (radialBad R X)≤C*X^(-δ:ℝ)/(LL X:ℝ)^97

lemma radial_power_exception (R δ K : ℝ) (hK : 0≤K) (hP : PRRadialInput R δ) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, volume.real (radialBad R X)*(K*X^(1+δ:ℝ)*(Real.log X)^8)≤ε*X := by
  obtain ⟨C,hC,hP⟩ := hP
  intro ε hε
  have hL := (tendsto_order.1 tendsto_full_log_div_length).2 1 (by linarith [Real.log_two_lt_d9])
  have hi : Tendsto (fun X : ℝ => C*K / (LL X:ℝ)^89) atTop (nhds 0) := by
    have hpow : Tendsto (fun X : ℝ => (LL X:ℝ)^89) atTop atTop :=
      by
        change Tendsto ((fun x : ℝ => x^(89:ℕ)) ∘ (fun X : ℝ => (LL X:ℝ))) atTop atTop
        simpa only [show (89:ℝ)=(89:ℕ) by norm_num, Real.rpow_natCast]
          using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<89)).comp tendsto_LL_real
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C*K)).mul (tendsto_inv_atTop_zero.comp hpow)
  filter_upwards [hP,hL,(tendsto_order.1 hi).2 ε hε,full_length_pos,eventually_ge_atTop (2:ℝ)]
    with X hP hL hi hN hX
  have hx : 0<X := by linarith
  have hN' : (0:ℝ)<LL X := by exact_mod_cast hN
  have hL₀ : 0≤Real.log X := Real.log_nonneg (by linarith)
  have hL' : Real.log X≤(LL X:ℝ) := by simpa only [one_mul] using ((div_lt_iff₀ hN').mp hL).le
  have h₈ := pow_le_pow_left₀ hL₀ hL' 8
  have hC' : 0≤C*X^(-δ:ℝ)/(LL X:ℝ)^97 := by positivity
  calc
    _ ≤ (C*X^(-δ:ℝ)/(LL X:ℝ)^97)*(K*X^(1+δ:ℝ)*(Real.log X)^8) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ (C*X^(-δ:ℝ)/(LL X:ℝ)^97)*(K*X^(1+δ:ℝ)*(LL X:ℝ)^8) := by
      gcongr
    _ = (C*K/(LL X:ℝ)^89)*X := by
      have he : X^(-δ:ℝ)*X^(1+δ:ℝ)=X := by rw [← Real.rpow_add hx,show -δ+(1+δ)=1 by ring,Real.rpow_one]
      calc
        _ = (C*K*(LL X:ℝ)^8/(LL X:ℝ)^97)*(X^(-δ:ℝ)*X^(1+δ:ℝ)) := by ring
        _ = _ := by rw [he,show (97:ℕ)=8+89 by decide,pow_add]; field_simp [hN'.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi.le hx.le

def combinedBad (L : ℝ→ℕ) (lam R : ℝ) (X : ℝ) : Set ℝ :=
  exceptional lam (L X) ∪ radialBad R X

lemma combinedBad_thin (L : ℝ→ℕ) (hL : Tendsto (fun X : ℝ => (L X:ℝ)/Real.logb 2 X) atTop (nhds 1))
    (hpos : ∀ᶠ X : ℝ in atTop, 0<L X) {lam R δ ρ K : ℝ} (hLam : 0<lam) (hLam' : lam<1)
    (hδ : 0≤δ) (hρ : δ<ρ) (hR : ρ*Real.log 2<deviationRate lam) (hK : 0≤K)
    (hLi : LiLiuProp52) (hPR : PRRadialInput R δ) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      volume.real (combinedBad L lam R X)*(K*X^(1+δ:ℝ)*(Real.log X)^8)≤ε*X := by
  have hρ' : 0<ρ := hδ.trans_lt hρ
  obtain ⟨C,hC,hE⟩ := hLi lam hLam hLam' (ρ*Real.log 2) (by positivity) hR
  intro ε hε
  have hε' : 0<ε/2 := by positivity
  filter_upwards [hpos,log_power_exception L hL δ ρ (C*K) hδ hρ (by positivity) (ε/2) hε',
    radial_power_exception R δ K hK hPR (ε/2) hε',eventually_ge_atTop (1:ℝ)] with X hpos hC₁ hC₂ hX
  let B := K*X^(1+δ:ℝ)*(Real.log X)^8
  have hB : 0≤B := by dsimp [B]; positivity
  have hEc : volume.real (exceptional lam (L X))*B≤(ε/2)*X := by
    calc
      _ ≤ (C*Real.exp (-(ρ*Real.log 2)*(L X:ℝ)))*B := mul_le_mul_of_nonneg_right (hE _ hpos) hB
      _ = _ := by dsimp [B]; ring
      _ ≤ _ := hC₁
  have hu := mul_le_mul_of_nonneg_right (measureReal_union_le (μ := volume) (exceptional lam (L X)) (radialBad R X)) hB
  change volume.real (combinedBad L lam R X)*B≤_
  rw [add_mul] at hu
  change volume.real (radialBad R X)*B≤(ε/2)*X at hC₂
  unfold combinedBad
  linarith only [hu,hEc,hC₂]

end
end Erdos10.Explicit.Signed
