import E6.SignedPrimeModel
import E6.SignedPNT

/-! # The zero-twist prefix estimate gives the ordinary prime first moment -/

namespace Erdos10.Explicit.Signed

open Finset Filter Asymptotics
open scoped Classical Topology

noncomputable section

lemma prefix_S_zero (X : ℝ) : S .prefix X 0 = (thetaOdd X:ℂ) := by
  unfold S primeSpectrum thetaOdd oddPrimePrefix inputPrimes
  simp [phase,Complex.ofReal_sum]

lemma prefix_V_zero (X : ℝ) : V .prefix X 0=(⌊X⌋₊:ℂ) := by
  simp [V,modelRange,phase,Nat.card_Icc,nsmul_eq_mul]

lemma arcCoeff_one : arcCoeff 1=1 := by
  norm_num [arcCoeff, ArithmeticFunction.isMultiplicative_moebius.map_one]

lemma eventual_log_sq_le_sqrt (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ 2 ≤ ε*Real.sqrt X := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound hε
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hb hX
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0≤X) _),← Real.sqrt_eq_rpow] at hb
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using hb

theorem primeNumber_of_primeAdditive (h : PrimeAdditiveEstimate .prefix) : PrimeNumberInput := by
  obtain ⟨C,hC,h⟩ := h
  intro ε hε
  have hε' : 0<ε/(2*C) := by positivity
  filter_upwards [h,eventual_log_sq_le_sqrt _ hε',eventually_ge_atTop (4/ε),eventually_ge_atTop (1:ℝ)]
    with X hmodel hlog hXε hX
  have hx : 0≤X := by linarith
  have hq : (1:ℝ)≤Real.sqrt X := (Real.le_sqrt (by norm_num) hx).2 (by simpa using hX)
  have hh := hmodel 1 (by norm_num) (by exact_mod_cast hq) 0 (by simp) 0 (by simp [show 0≤Real.sqrt X from Real.sqrt_nonneg _])
  have hs : |thetaOdd X-(⌊X⌋₊:ℝ)|≤C*Real.sqrt X*Real.log X^2 := by
    have ht : ‖(thetaOdd X:ℂ)-(⌊X⌋₊:ℂ)‖≤C*Real.sqrt X*Real.log X^2 := by
      simpa [prefix_S_zero,prefix_V_zero,arcCoeff_one,Real.sqrt_one] using hh
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
    exact ht
  have hsmall : C*Real.sqrt X*Real.log X^2 ≤ (ε/2)*X := by
    calc
      _ ≤ (C*Real.sqrt X)*((ε/(2*C))*Real.sqrt X) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by
        have he : C*Real.sqrt X*(ε/(2*C)*Real.sqrt X)=(ε/2)*(Real.sqrt X)^2 := by
          field_simp [hC.ne'] <;> ring
        rw [he,Real.sq_sqrt hx]
  have hf : |(⌊X⌋₊:ℝ)-X|≤1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one X]
  have hη : (1:ℝ)≤(ε/2)*X := by
    have hb := (div_le_iff₀ hε).1 hXε
    nlinarith only [hb]
  calc
    _ = |(thetaOdd X-(⌊X⌋₊:ℝ))+((⌊X⌋₊:ℝ)-X)| := by congr 1; ring
    _ ≤ |thetaOdd X-(⌊X⌋₊:ℝ)|+|(⌊X⌋₊:ℝ)-X| := abs_add_le _ _
    _ ≤ _ := by linarith only [hs,hsmall,hf,hη]

end
end Erdos10.Explicit.Signed
