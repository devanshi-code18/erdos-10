import DyadicGRH.Contour
import E4RH.Explicit

/-! # The three non-Perron sides of the Dirichlet contour -/

namespace DyadicGRH

open Real Complex Finset Filter Topology

noncomputable section

lemma norm_integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0<x) (s : ℂ) :
    ‖integrand χ x s‖ = ‖dLogL χ s‖*(x^s.re/‖s‖) := by
  rw [integrand,norm_mul,norm_neg,E4RH.norm_pk x hx]

lemma horizontal_edge_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x T u M : ℝ}
    (hx : 1≤x) (hT : 0<T) (hu : |u|=T) (hM : 0≤M)
    (h : ∀ σ : ℝ, 1/10≤σ → σ≤2 → ‖dLogL χ ((σ:ℂ)+(u:ℂ)*I)‖≤M) :
    ‖HIntegral (integrand χ x) (1/10) 2 u‖ ≤ (19/10)*(M*x^2/T) := by
  unfold HIntegral
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1/10) (b := 2)
    (C := M*x^2/T) (f := fun σ : ℝ => integrand χ x ((σ:ℂ)+(u:ℂ)*I)) (by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      rw [norm_integrand χ (by linarith : 0<x)]
      have hre : ((σ:ℂ)+(u:ℂ)*I).re = σ := by simp
      rw [hre]
      have h1 := h σ hσ.1.le hσ.2
      have h2 : x^σ≤x^2 := (Real.rpow_le_rpow_of_exponent_le hx hσ.2).trans_eq (E4RH.rpow_two_eq x)
      have h3 : T≤‖(σ:ℂ)+(u:ℂ)*I‖ := by
        have h' := Complex.abs_im_le_norm ((σ:ℂ)+(u:ℂ)*I)
        simpa only [add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add,hu] using h'
      calc
        _ ≤ M*(x^2/T) := mul_le_mul h1
          ((div_le_div_of_nonneg_right h2 (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) hT h3)) (by positivity) hM
        _ = _ := by ring)
  rw [show |(2:ℝ)-1/10|=19/10 by norm_num] at hI
  exact hI.trans_eq (by ring)

lemma left_integral_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x T M : ℝ}
    (hx : 0<x) (hT : 0≤T) (hM : 0≤M)
    (h : ∀ u ∈ Set.Icc (-T) T, ‖dLogL χ ((1/10:ℂ)+(u:ℂ)*I)‖≤M) :
    ‖VIntegral (integrand χ x) (1/10) (-T) T‖ ≤
      M*x^(1/10:ℝ)*(2*Real.log (2*(T/(1/10))+1)) := by
  unfold VIntegral
  rw [norm_smul,Complex.norm_I,one_mul]
  have hb : ‖∫ u in -T..T, integrand χ x (((1/10:ℝ):ℂ) + u*I)‖ ≤
      ∫ u in -T..T, M*x^(1/10:ℝ)*(1/Real.sqrt ((1/10)^2+u^2)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · refine Eventually.of_forall fun u hu => ?_
      rw [Set.mem_Ioc] at hu
      rw [norm_integrand χ hx]
      have h1 := h u ⟨hu.1.le,hu.2⟩
      have hn : ‖(((1/10:ℝ):ℂ)+(u:ℂ)*I)‖ = Real.sqrt ((1/10)^2+u^2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
      have hre : ((((1/10:ℝ):ℂ)+(u:ℂ)*I) : ℂ).re=1/10 := by simp
      have he : (((1/10:ℝ):ℂ)+(u:ℂ)*I)=(1/10:ℂ)+(u:ℂ)*I := by push_cast; ring
      rw [← he] at h1
      rw [hre,hn]
      calc
        _ ≤ M*(x^(1/10:ℝ)/Real.sqrt ((1/10)^2+u^2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      apply ContinuousOn.div continuousOn_const
      · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
      · intro t _; positivity
  rw [intervalIntegral.integral_const_mul,E4RH.integral_inv_sqrt (1/10) T (by norm_num)] at hb
  have ha := E4RH.arsinh_le_log (T/(1/10)) (by positivity)
  exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by norm_num)) (by positivity))

/-- One truncated explicit formula, with separate bounds on the horizontal and the left sides. -/
theorem explicit_twist_at (hgrh : DirichletLZerosOnLine) (hright : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (x : ℕ) (hx : 2≤x) {T M L : ℝ} (hT : 2≤T) (hM : 0≤M) (hL : 0≤L)
    (S : Finset ℂ) (hS : (↑S:Set ℂ)=lineZeros χ (-T) T)
    (hgap : ∀ z ∈ lineZeros χ (-T) T, z.im≠T ∧ z.im≠ -T)
    (hH : ∀ σ : ℝ, 1/10≤σ → σ≤2 →
      ‖dLogL χ ((σ:ℂ)+(T:ℂ)*I)‖≤M ∧ ‖dLogL χ ((σ:ℂ)-(T:ℂ)*I)‖≤M)
    (hV : ∀ u ∈ Set.Icc (-T) T, ‖dLogL χ ((1/10:ℂ)+(u:ℂ)*I)‖≤L) :
    ‖psiTwist χ x + ∑ s ∈ S, E4RH.pk (x:ℝ) s*(zeroMult χ s:ℂ)‖ ≤
      E4RH.KΛ*(x:ℝ)^2*((x:ℝ)+1)/(Real.pi*T) + Real.log (x:ℝ)*(1+4*Real.log (T+1)/Real.pi) +
        1/(2*Real.pi)*(2*((19/10)*(M*(x:ℝ)^2/T))+
          L*(x:ℝ)^(1/10:ℝ)*(2*Real.log (2*(T/(1/10))+1))) := by
  have hx0 : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hx1 : 1≤(x:ℝ) := by exact_mod_cast (show 1≤x by omega)
  have hT0 : 0<T := by linarith
  let F := integrand χ (x:ℝ)
  let J := perronTwist χ (x:ℝ) T
  let Z := ∑ s ∈ S, E4RH.pk (x:ℝ) s*(zeroMult χ s:ℂ)
  have hR : RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T) = -Z :=
    rect_twist hgrh hright χ hχ hx0 hT S hS hgap
  have hJ : J = (1/(2*Real.pi*I)) • VIntegral F 2 (-T) T := rfl
  have hRdef : RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T) = (1/(2*Real.pi*I)) •
      (HIntegral F (1/10) 2 (-T) - HIntegral F (1/10) 2 T + VIntegral F 2 (-T) T - VIntegral F (1/10) (-T) T) := by
    simp only [RectangleIntegral',RectangleIntegral,E4RH.rz,E4RH.rw']
  have hsplit : psiTwist χ x+Z = (psiTwist χ x-J)+(1/(2*Real.pi*I)) •
      (HIntegral F (1/10) 2 T - HIntegral F (1/10) 2 (-T) + VIntegral F (1/10) (-T) T) := by
    have hZ : Z= -(RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T)) := by rw [hR,neg_neg]
    rw [hZ,hRdef,hJ]
    simp only [smul_eq_mul]
    ring
  have hH₁ := horizontal_edge_bound χ hx1 hT0 (abs_of_pos hT0) hM (fun σ h₁ h₂ => (hH σ h₁ h₂).1)
  have hH₂ := horizontal_edge_bound χ hx1 hT0 (by rw [abs_neg,abs_of_pos hT0]) hM
    (fun σ h₁ h₂ => by push_cast; rw [neg_mul,← sub_eq_add_neg]; exact (hH σ h₁ h₂).2)
  have hV' := left_integral_bound χ hx0 hT0.le hL hV
  rw [hsplit]
  calc
    _ ≤ ‖psiTwist χ x-J‖+‖(1/(2*Real.pi*I)) •
        (HIntegral F (1/10) 2 T-HIntegral F (1/10) 2 (-T)+VIntegral F (1/10) (-T) T)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,E4RH.norm_one_div_two_pi_I]
      apply add_le_add (psiTwist_perron_bound χ x T hx (by linarith))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ‖HIntegral F (1/10) 2 T‖+‖HIntegral F (1/10) 2 (-T)‖+‖VIntegral F (1/10) (-T) T‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by linarith only [hH₁,hH₂,hV']

end
end DyadicGRH
