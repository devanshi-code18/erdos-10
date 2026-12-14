import DyadicGRH.Principal
import DyadicGRH.ZeroSum
import E5.CarryBound

/-! # From the Dirichlet contour to the named character input for the binary budget -/

namespace DyadicGRH

open Finset Real

lemma psiChi_eq_twist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    E5.Cyl.psiChi χ n = psiTwist χ n := rfl

lemma psiTwist_eq_of_pointwise {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {χ₀ : DirichletCharacter ℂ r} (h : ∀ n : ℕ, χ n = χ₀ n) (n : ℕ) :
    psiTwist χ n = psiTwist χ₀ n := by
  unfold psiTwist twistCoeff
  exact sum_congr rfl fun m _ => by rw [h m]

/-- Discharge `GRHchar2` from the ordinary zeta theorem and the primitive dyadic bound. -/
theorem grhchar2_of_primitive (hRH : RiemannHypothesis) (hPrim : PrimitiveTwistPNT) : E5.Cyl.GRHchar2 := by
  obtain ⟨C₁,hC₁,h₁⟩ := principal_twist_sqrt_of_RH hRH
  obtain ⟨C₂,hC₂,h₂⟩ := hPrim
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),fun k hk χ x hx => ?_⟩
  rw [psiChi_eq_twist]
  by_cases hc : χ=1
  · subst χ
    rw [ite_eq_left rfl]
    have hh : C₁ * Real.sqrt (x:ℝ) * Real.log (x:ℝ)^2 ≤
        max C₁ C₂ * Real.sqrt (x:ℝ) * Real.log (x:ℝ)^2 := by
      gcongr
      exact le_max_left _ _
    have hp := h₁ k x hk hx
    change ‖psiTwist (1 : DirichletCharacter ℂ (dyadic k)) x - (x:ℂ)‖ ≤
      C₁ * (Real.sqrt (x:ℝ) * Real.log (x:ℝ)^2) at hp
    rw [← mul_assoc] at hp
    exact hp.trans hh
  · rw [ite_eq_right hc,sub_zero]
    obtain ⟨j,hj,hjk,_,ψ,hjdiv,hprim,hnon,_,hpoint⟩ := exists_primitive_two_pow_of_ne_one χ hc
    have hqx : dyadic j≤x := (Nat.pow_le_pow_right (by decide) hjk).trans hx
    rw [psiTwist_eq_of_pointwise hpoint]
    exact (h₂ j hj ψ hprim hnon x hqx).trans (by gcongr; exact le_max_right _ _)

/-- All estimates after the local zero data are formal consequences of the three GRH statements. -/
theorem grhchar2_of_zeroData (hRH : RiemannHypothesis) (hgrh : DirichletLZerosOnLine)
    (hright : DirichletLNonvanishingRightOfHalf) (hd : PrimitiveZeroData) : E5.Cyl.GRHchar2 :=
  grhchar2_of_primitive hRH (primitiveTwistPNT_of_data hgrh hright hd.leftEdge hd.horizontal
    (zeroSum_bound hd.localCount))

end DyadicGRH
