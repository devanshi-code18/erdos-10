import E3.RoughUnionTV
import E3.RoughUnionExcess

/-! # Combining the five negligible contributions -/

namespace E3.R

open Finset Filter

open Classical in
noncomputable def excessSet (E : ℕ) (ε c : ℝ) : Finset ℕ :=
  (UB E ε c).filter (fun p => ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Ypar E ∧
    ℓ ^ ((Mlcm (Ypar E)).factorization ℓ + 1) ∣ p - 1)

/-- The negligible reciprocal mass of the unions associated to excess prime powers. -/
def ExcessMassR : Prop :=
  ∀ (ε c : ℝ) (Q : ℕ), 0 < c → c ≤ 1/100 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ E : ℕ in atTop,
      (∑ p ∈ excessSet E ε c, thetaR Q (Fp (Mlcm (Ypar E)) p) / (p:ℝ)) ≤ δ

/-- The full negligible union-bound mass, given the arithmetic-progression bound for excess
prime powers. No additional input is required for the other four contributions. -/
theorem uRestR_of_excess (hEx : ExcessMassR) : URestR := by
  classical
  intro ε hε hε' Q K C_A c η hA hc hc' hη
  have hη' : 0 < η/5 := by positivity
  have hEv := hEx ε c Q hc hc' (η/5) hη'
  have hU3 := u3_eventually (ε := ε) Q hc hc' hη'
  have hU4 := u4_eventually (ε := ε) (c := c) Q hη'
  have hU5 := u5_eventually (ε := ε) (c := c) Q hA hη'
  have hU6 := u6_eventually (ε := ε) Q K hc hc' hη'
  have hAll : ∀ᶠ E : ℕ in atTop,
      ∑ p ∈ UB E ε c \ U1set E ε c, thetaR Q (Fp (Mlcm (Ypar E)) p) / p
      + ∑ p ∈ UB E ε c, thetaR Q (Nat.gcd (ord2 p) (Mlcm (Ypar E))) *
          (C_A * (ord2 p:ℝ)^(-6:ℝ) + 2*K*ord2 p/((Mlcm (Ypar E):ℝ)*Jlen E))
      + ∑ p ∈ UB E ε c, 2*K*(ord2 p:ℝ)/(Jlen E:ℝ) ≤ η := by
    filter_upwards [ypar_eventually_ge 2,hEv,hU3,hU4,hU5,hU6] with E hY h2 h3 h4 h5 h6
    let P := UB E ε c
    let M := Mlcm (Ypar E)
    let P₂ := excessSet E ε c
    let P₃ := P.filter (fun p => Wcap E < ((tR M p).primeFactors.card:ℝ))
    let P₄ := P.filter (fun p => (ord2 p:ℝ) < (p:ℝ)^(1/3:ℝ))
    let w (p : ℕ) := thetaR Q (Fp M p)/(p:ℝ)
    have hw (p : ℕ) : 0 ≤ w p := div_nonneg (zero_le_one.trans (thetaR_one_le _ _)) (by positivity)
    have hsub : P \ U1set E ε c ⊆ P₂ ∪ P₃ ∪ P₄ := by
      intro p hp
      have hp' := (mem_sdiff.mp hp).1
      rcases ub_diff_u1_cases hY hp with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp',h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp',h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp',h⟩)
    have hu (A B : Finset ℕ) : ∑ p ∈ A∪B, w p ≤ (∑ p ∈ A, w p)+(∑ p ∈ B,w p) := by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
      have hi : 0 ≤ ∑ p ∈ A∩B, w p := sum_nonneg fun p _ => hw p
      linarith only [h,hi]
    have hmass : ∑ p ∈ P \ U1set E ε c, w p ≤ 3*(η/5) := by
      have h := (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)).trans
        ((hu (P₂ ∪ P₃) P₄).trans (add_le_add_left (hu P₂ P₃) _))
      change (∑ p ∈ P₂, w p) ≤ η/5 at h2
      change (∑ p ∈ P₃, w p) ≤ η/5 at h3
      change (∑ p ∈ P₄, w p) ≤ η/5 at h4
      linarith only [h,h2,h3,h4]
    simp only [mul_add, Finset.sum_add_distrib]
    linarith only [hmass,h5,h6]
  obtain ⟨E₀,hE₀⟩ := eventually_atTop.mp hAll
  refine ⟨(E₀:ℝ),fun E hE => hE₀ E (by exact_mod_cast hE)⟩

/-- The negligible contributions from U2--U6, using Brun--Titchmarsh to control
weighted progressions in U2. -/
theorem uRestR_of_BT (hBT : Erdos10.BrunTitchmarsh) : URestR := by
  apply uRestR_of_excess
  intro ε c Q hc hc' δ hδ
  obtain ⟨E₀,hE₀⟩ := excess_mass_eventually_le hBT Q ε c δ hc hc' hδ
  exact eventually_atTop.mpr ⟨⌈E₀⌉₊,fun E hE => hE₀ E ((Nat.le_ceil _).trans (by exact_mod_cast hE))⟩

end E3.R
