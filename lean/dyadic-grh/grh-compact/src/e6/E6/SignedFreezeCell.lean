import E6.SignedPrincipalTight
import E6.SignedCutoffWeights
import E6.SignedModelRamanujan

/-! # Frozen center weights and one-cell error bound -/

namespace Erdos10.Explicit.Signed
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

def denSize (u : ℕ×ℕ) : ℝ := if u.1=1 then 1/2 else 1

def cellWeight (u : ℕ×ℕ) : ℝ := ‖arcCoeff u.1‖^2

def centerPower (L j : ℕ) (u : ℕ×ℕ) : ℝ := ‖dyadic L (center u)‖^(2*j)

def cellModel (w : Layout) (X : ℝ) (j : ℕ) (u : ℕ×ℕ) (U : Set ℝ) : ℝ :=
  ∫ β in U,‖arcCoeff u.1*V w X β‖^2*‖z X (center u+β)‖^(2*j)

def cellFrozen (w : Layout) (X : ℝ) (j : ℕ) (u : ℕ×ℕ) (U : Set ℝ) : ℝ :=
  cellWeight u * centerPower (bitLength X) j u * (∫ β in U,‖V w X β‖^2)

lemma half_energy (w : Layout) (X : ℝ) :
    (∫ β in Set.Icc (-(1/2):ℝ) (1/2),‖V w X β‖^2) = ((modelRange w X).card:ℝ) := by
  let f (β : ℝ) := ‖V w X β‖^2
  have hf : Continuous f := (cont_V w X).norm.pow 2
  have hi := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-(1/2):ℝ) 0) (hf.intervalIntegrable (μ := volume) 0 (1/2))
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤0),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
    intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤1/2),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hi
  change (∫ β in Set.Icc (-(1/2):ℝ) 0,‖V w X β‖^2)+
    (∫ β in Set.Icc (0:ℝ) (1/2),‖V w X β‖^2)=_
    at hi
  rw [(model_half_energy w X).1,(model_half_energy w X).2] at hi
  rw [← hi]
  ring

lemma centerPower_bounds (L j : ℕ) (u : ℕ×ℕ) : 0≤centerPower L j u ∧ centerPower L j u≤1 := by
  unfold centerPower
  exact ⟨by positivity,pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _)⟩

lemma cell_freeze (w : Layout) (X : ℝ) (j : ℕ) (u : ℕ×ℕ) (η : ℝ) (hη : 0<η) (U : Set ℝ)
    (hm : MeasurableSet U) (hU : U⊆Set.Icc (-(1/2):ℝ) (1/2)) :
    |cellModel w X j u U-cellFrozen w X j u U| ≤
      cellWeight u * ((((2*j:ℕ):ℝ)*(4*Real.pi*((2^bitLength X:ℕ):ℝ)*η))*
          ((modelRange w X).card:ℝ)+1/(2*η)) := by
  let f (β : ℝ) := ‖V w X β‖^2
  let g (β : ℝ) := ‖z X (center u+β)‖^(2*j)
  let z₀ := centerPower (bitLength X) j u
  let d : ℝ := ((2*j:ℕ):ℝ)*(4*Real.pi*((2^bitLength X:ℕ):ℝ)*η)
  have hf : Continuous f := (cont_V w X).norm.pow 2
  have hg : Continuous g := ((cont_z X).comp (continuous_const.add continuous_id)).norm.pow _
  have hff : IntegrableOn f U := hf.integrableOn_Icc.mono_set hU
  have hfg : IntegrableOn (fun β => f β*g β) U := (hf.mul hg).integrableOn_Icc.mono_set hU
  have hfd : IntegrableOn (fun β => f β*(g β-z₀)) U :=
    (hf.mul (hg.sub continuous_const)).integrableOn_Icc.mono_set hU
  have hdf : IntegrableOn (fun β => |f β*(g β-z₀)|) U := hfd.abs
  have hnorm : (∫ β in U,f β) ≤ ((modelRange w X).card:ℝ) := by
    rw [← half_energy w X]
    exact setIntegral_mono_set hf.integrableOn_Icc (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hU)
  let N := Set.Icc (-η) η
  have hn : MeasurableSet N := measurableSet_Icc
  have hN (β : ℝ) (hβ : β∈N) : |g β-z₀|≤d := by
    have he : |β|≤η := abs_le.mpr hβ
    have hh := dyadic_power_shift_le (bitLength X) j (center u) β
    exact hh.trans (by dsimp [d]; gcongr)
  have hG (β : ℝ) : 0≤g β ∧ g β≤1 := ⟨by dsimp [g]; positivity,pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _)⟩
  have hb (β : ℝ) : |g β-z₀|≤1 := by
    apply abs_le.mpr
    have hz := centerPower_bounds (bitLength X) j u
    exact ⟨by linarith [(hG β).1,hz.2],by linarith [(hG β).2,hz.1]⟩
  have hnear : (∫ β in U∩N, |f β*(g β-z₀)|)≤d*((modelRange w X).card:ℝ) := by
    calc
      _ ≤ ∫ β in U∩N,d*f β := by
        apply setIntegral_mono_on (hdf.mono_set Set.inter_subset_left)
          ((hff.mono_set Set.inter_subset_left).const_mul _) (hm.inter hn)
        intro β hβ
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖V w X β‖),mul_comm d]
        exact mul_le_mul_of_nonneg_left (hN β hβ.2) (sq_nonneg _)
      _ = d*(∫ β in U∩N,f β) := integral_const_mul _ _
      _ ≤ d*(∫ β in U,f β) := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hff (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall Set.inter_subset_left)) (by dsimp [d]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by dsimp [d]; positivity)
  have hfar : (∫ β in U\N, |f β*(g β-z₀)|)≤1/(2*η) := by
    calc
      _ ≤ ∫ β in U\N,f β := by
        apply setIntegral_mono_on (hdf.mono_set Set.sdiff_subset) (hff.mono_set Set.sdiff_subset) (hm.diff hn)
        intro β _
        rw [abs_mul,abs_of_nonneg (sq_nonneg ‖V w X β‖),← mul_one (f β)]
        exact mul_le_mul_of_nonneg_left (hb β) (sq_nonneg _)
      _ ≤ _ := model_energy_upper_tail w X η hη _ (hm.diff hn) (Set.sdiff_subset.trans hU)
        (fun β hβ => lt_of_not_ge (fun h => hβ.2 (abs_le.mp h)))
  have hsum := integral_inter_add_sdiff hn hdf
  have htotal : (∫ β in U, |f β*(g β-z₀)|) ≤ d*((modelRange w X).card:ℝ)+1/(2*η) := by
    rw [← hsum]
    exact add_le_add hnear hfar
  have hfrozen : cellModel w X j u U-cellFrozen w X j u U =
      cellWeight u * (∫ β in U, f β*(g β-z₀)) := by
    unfold cellModel cellFrozen
    have hn (β : ℝ) : ‖arcCoeff u.1*V w X β‖^2*‖z X (center u+β)‖^(2*j)=
        cellWeight u*(f β*g β) := by
      unfold cellWeight f g
      rw [norm_mul,mul_pow,mul_assoc]
    simp_rw [hn]
    rw [integral_const_mul, mul_assoc (cellWeight u), ← mul_sub]
    congr 1
    simp_rw [mul_sub]
    rw [integral_sub hfg (hff.mul_const _),integral_mul_const,mul_comm (∫ β in U,f β)]
  rw [hfrozen,abs_mul,abs_of_nonneg (by unfold cellWeight; positivity)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans htotal) (by unfold cellWeight; positivity)

end
end Erdos10.Explicit.Signed
