import E6.SignedPrimeModel
import E6.SignedLocalization
import E6.SignedParseval

/-! # The integral mass and length of the consecutive-integer major model -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Classical Topology

noncomputable section

lemma integral_model_sq (w : Layout) (X : ℝ) :
    (∫ β in unitInterval,‖V w X β‖^2) = ((modelRange w X).card:ℝ) := by
  let U := modelRange w X
  have hp := parseval U (fun _ => (1:ℝ)) (fun n => (n:ℤ))
  simp only [Int.cast_natCast,Complex.ofReal_one,one_mul] at hp
  simp only [unitInterval,← intervalIntegral_eq_Icc,V,phase_eq_ex',U]
  rw [hp]
  simp only [Int.natCast_inj,one_mul]
  simp_rw [Finset.sum_ite_eq]
  simp [U]

lemma model_length_bound (w : Layout) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    |((modelRange w X).card:ℝ)-X|≤ε*X := by
  intro ε hε
  let d : ℝ := min (1/20) (ε/20)
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_shift_small d hd,eventually_ge_atTop (2/ε),eventually_ge_atTop (1:ℝ)]
    with X hsmall hXε hX
  have hx : 0≤X := by linarith
  let H : ℝ := 10*((2^bitLength X:ℕ):ℝ)
  let Y := X-H
  have hH : 0≤H := by dsimp [H]; positivity
  have hHalf : H≤X/2 := by
    have ha := mul_le_mul_of_nonneg_right (min_le_left (1/20:ℝ) (ε/20)) hx
    have hb := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)
    dsimp [H]; linarith
  have ht : H≤(ε/2)*X := by
    have ha := mul_le_mul_of_nonneg_right (min_le_right (1/20:ℝ) (ε/20)) hx
    have hb := mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)
    dsimp [H]; linarith
  have hy : 0≤Y := by dsimp [Y]; linarith
  have hη : (1:ℝ)≤(ε/2)*X := by
    have h := (div_le_iff₀ hε).1 hXε
    nlinarith only [h]
  cases w
  · have hY : Y≤2*X := by dsimp [Y]; linarith
    have hfl : ⌊Y⌋₊≤⌊2*X⌋₊ := Nat.floor_le_floor hY
    change |(((Ioc ⌊Y⌋₊ ⌊2*X⌋₊).card:ℕ):ℝ)-X|≤ε*X
    rw [Nat.card_Ioc,Nat.cast_sub hfl]
    have hl := Nat.floor_le hy
    have hh := Nat.floor_le (show 0≤2*X by linarith)
    have h₁ := Nat.lt_floor_add_one Y
    have h₂ := Nat.lt_floor_add_one (2*X)
    apply abs_le.mpr
    dsimp [Y] at hl h₁
    constructor <;> linarith only [hl,hh,h₁,h₂,hη,hH,ht]
  · change |(((Icc 1 ⌊X⌋₊).card:ℕ):ℝ)-X|≤ε*X
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    have ha := Nat.floor_le hx
    have hb := Nat.lt_floor_add_one X
    apply abs_le.mpr
    constructor <;> linarith only [ha,hb,hη]

end
end Erdos10.Explicit.Signed
