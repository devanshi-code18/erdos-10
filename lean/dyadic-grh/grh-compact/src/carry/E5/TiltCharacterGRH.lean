import E5.TiltRestrictedInput
import DyadicGRH.TwistMain

/-! # Restricted character twists from the formalized GRH proof

The larger offsets of the unrestricted estimate are not used here. The extra
left-contour term in `twistEnvelope` is absorbed on `|β| √x ≤ 16`.
-/

namespace E5
open Finset ArithmeticFunction
open scoped Classical

lemma ee_eq_grhPhase (t : ℝ) : ee t = DyadicGRH.signedPhase t := rfl

lemma tilt_twistEnvelope_le {q : ℕ} {x β : ℝ} (hx : 1 ≤ x)
    (hβ : |β| * Real.sqrt x ≤ 16) :
    DyadicGRH.twistEnvelope q x β ≤
      6 * Real.sqrt x * Real.sqrt (1 + |β| * x) * Real.log ((q : ℝ) * x) ^ 2 := by
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hss := Real.sq_sqrt hx₀
  let y := 1 + |β| * x
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ 17 * Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg x)
    dsimp [y]
    nlinarith only [h,hss,hs,congrArg (fun z : ℝ => |β| * z) hss]
  have hsy : Real.sqrt y ≤ 5 * x ^ (2/5 : ℝ) := by
    calc
      _ ≤ Real.sqrt (17 * Real.sqrt x) := Real.sqrt_le_sqrt hy'
      _ = Real.sqrt 17 * x ^ (1/4 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 17), Real.sqrt_eq_rpow (Real.sqrt x),
          Real.sqrt_eq_rpow x, ← Real.rpow_mul hx₀]
        norm_num
      _ ≤ 5 * x ^ (2/5 : ℝ) := by
        have h17 : Real.sqrt 17 ≤ 5 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        exact mul_le_mul h17 (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
          (by positivity) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hsy (show 0 ≤ x ^ (1/10 : ℝ) * Real.sqrt y by positivity)
  have hprod : x ^ (1/10 : ℝ) * x ^ (2/5 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx₁,Real.sqrt_eq_rpow]
    norm_num
  have htail : x ^ (1/10 : ℝ) * y ≤ 5 * Real.sqrt x * Real.sqrt y := by
    calc
      _ = (x ^ (1/10 : ℝ) * Real.sqrt y) * Real.sqrt y := by
        rw [mul_assoc,← pow_two,Real.sq_sqrt hy]
      _ ≤ _ := hh.trans_eq (by rw [← hprod]; ring)
  have hh' := mul_le_mul_of_nonneg_right htail (sq_nonneg (Real.log ((q:ℝ)*x)))
  unfold DyadicGRH.twistEnvelope
  change Real.sqrt x * Real.sqrt y * _ + x ^ (1/10 : ℝ) * y * _ ≤ 6 * Real.sqrt x * Real.sqrt y * _
  nlinarith only [hh']

/-- The restricted input is a direct consequence of the principal and
nonprincipal character estimates, not of an average over the characters. -/
theorem lemmaGcharRestricted_of_twists (hN : DyadicGRH.NonprincipalTwistBound)
    (hP : DyadicGRH.PrincipalTwistBound) : LemmaGcharRestricted := by
  obtain ⟨CN,hCN,hN⟩ := hN
  obtain ⟨CP,hCP,hP⟩ := hP
  refine ⟨6*(CN+CP),?_⟩
  intro x hx q hq _ χ β hβ
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have henv := tilt_twistEnvelope_le (q:=q) (show (1:ℝ) ≤ x by linarith) hβ
  have henv₀ : 0 ≤ DyadicGRH.twistEnvelope q (x:ℝ) β := by unfold DyadicGRH.twistEnvelope; positivity
  have he : (∑ n ∈ Icc 1 x, (vonMangoldt n:ℂ)*χ (n:ZMod q)*ee ((n:ℝ)*β)) =
      DyadicGRH.twistedSum χ (x:ℝ) β := by
    simp only [DyadicGRH.twistedSum,Nat.floor_natCast,ee_eq_grhPhase]
  have hV : (∑ n ∈ Icc 1 x,ee ((n:ℝ)*β)) = DyadicGRH.signedPrefixV (x:ℝ) β := by
    simp only [DyadicGRH.signedPrefixV,Nat.floor_natCast,ee_eq_grhPhase]
  rw [he,hV]
  have hh : ‖DyadicGRH.twistedSum χ (x:ℝ) β - (if χ=1 then DyadicGRH.signedPrefixV (x:ℝ) β else 0)‖ ≤
      (CN+CP)*DyadicGRH.twistEnvelope q (x:ℝ) β := by
    by_cases hχ : χ=1
    · subst χ
      rw [if_pos rfl]
      exact (hP q hq (x:ℝ) hx' β).trans (mul_le_mul_of_nonneg_right (by linarith) henv₀)
    · rw [if_neg hχ,sub_zero]
      exact (hN q hq χ hχ (x:ℝ) hx' β).trans (mul_le_mul_of_nonneg_right (by linarith) henv₀)
  exact hh.trans ((mul_le_mul_of_nonneg_left henv (by linarith)).trans_eq (by ring))

/-- Lemma 6.17 in the restricted form used by its tilted-digit applications. -/
theorem lemmaGcharRestricted_grhLean : LemmaGcharRestricted :=
  lemmaGcharRestricted_of_twists DyadicGRH.nonprincipalTwistBound_grhLean DyadicGRH.principalTwistBound_grhLean

end E5
