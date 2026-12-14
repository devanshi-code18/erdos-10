import DyadicGRH.FormulaEdges

/-! # Uniform square-root scale for the primitive twisted explicit formula -/

namespace DyadicGRH

open Real Complex Finset

noncomputable section

/-- The norm bound obtained by summing reciprocal ordinates. This is derived from
`PrimitiveLocalCount`, not a new analytic assumption. -/
def PrimitiveRecipSum : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ (k : ℕ), 0<k → ∀ χ : DirichletCharacter ℂ (dyadic k),
    χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2≤T → ∃ S : Finset ℂ,
      (↑S : Set ℂ) = lineZeros χ (-T) T ∧
      (∑ s ∈ S, (zeroMult χ s:ℝ)/‖s‖) ≤ C*zeroScale (dyadic k) T*Real.log (T+2)

/-- The final uniform estimate for primitive, nonprincipal characters. -/
def PrimitiveTwistPNT : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ (k : ℕ), 0<k → ∀ χ : DirichletCharacter ℂ (dyadic k),
    χ.IsPrimitive → χ ≠ 1 → ∀ x : ℕ, dyadic k≤x →
      ‖psiTwist χ x‖ ≤ C*Real.sqrt (x:ℝ)*(Real.log (x:ℝ))^2

lemma log_envelopes {x T q : ℝ} (hx : 2≤x) (hT : x^3≤T) (hT' : T≤x^3+1) (hq : 0<q) (hqx : q≤x) :
    Real.log (T+1) ≤ 4*Real.log x ∧ Real.log (T+2) ≤ 4*Real.log x ∧
      Real.log (T+4) ≤ 4*Real.log x ∧ Real.log (q*(T+2)) ≤ 5*Real.log x ∧
      Real.log (2*(T/(1/10))+1) ≤ 8*Real.log x := by
  have hxp : 0<x := by linarith
  have hx3 : 8≤x^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx 3
    norm_num at this
    exact this
  have hT0 : 0<T := by linarith
  have h₄ : 2*x^3≤x^4 := by
    rw [show x^4=x*x^3 by ring]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h₈ : 32*x^3≤x^8 := by
    rw [show (8:ℕ)=5+3 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx 5
    norm_num at h
    exact h
  have hb : T+4≤x^4 := by linarith
  have hlog (z : ℝ) (m : ℕ) (hz : 0<z) (hzm : z≤x^m) : Real.log z ≤ (m:ℝ)*Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log hz hzm
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using hlog (T+1) 4 (by positivity) (by linarith)
  · simpa only [Nat.cast_ofNat] using hlog (T+2) 4 (by positivity) (by linarith)
  · simpa only [Nat.cast_ofNat] using hlog (T+4) 4 (by positivity) hb
  · have he : q*(T+2) ≤ x^5 := by
      rw [pow_succ]
      have ht : T+2≤x^4 := by linarith
      simpa only [mul_comm (T+2) q] using mul_le_mul ht hqx hq.le (by positivity)
    simpa only [Nat.cast_ofNat] using hlog (q*(T+2)) 5 (by positivity) he
  · simpa only [Nat.cast_ofNat] using hlog (2*(T/(1/10))+1) 8 (by positivity) (by linarith)

lemma root_le_for_pow {x : ℝ} (hx : 1≤x) : x^(1/10:ℝ) ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma norm_zero_terms {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x T : ℝ} (hx : 0<x)
    (S : Finset ℂ) (hS : (↑S:Set ℂ)=lineZeros χ (-T) T) :
    ‖∑ s ∈ S, E4RH.pk x s*(zeroMult χ s:ℂ)‖ ≤
      Real.sqrt x*(∑ s ∈ S, (zeroMult χ s:ℝ)/‖s‖) := by
  calc
    _ ≤ ∑ s ∈ S, ‖E4RH.pk x s*(zeroMult χ s:ℂ)‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have h : s ∈ lineZeros χ (-T) T := by rw [← hS]; exact hs
      have h₁ : s.re=1/2 := h.1
      rw [norm_mul,E4RH.norm_pk x hx,h₁,Complex.norm_natCast,Real.sqrt_eq_rpow]
      ring

/-- The explicit formula's contour error is at most a constant times the target square-root scale. -/
lemma edge_error_scale {x T MH ML : ℝ} (hx : 2≤x) (hT : x^3≤T)
    (hMH : 0≤MH) (hML : 0≤ML)
    (hlog₁ : Real.log (T+1) ≤ 4*Real.log x)
    (hlog₂ : Real.log (2*(T/(1/10))+1) ≤ 8*Real.log x) :
    E4RH.KΛ*x^2*(x+1)/(Real.pi*T)+Real.log x*(1+4*Real.log (T+1)/Real.pi)+
      1/(2*Real.pi)*(2*((19/10)*(MH*(5*Real.log x)^2*x^2/T))+
        ML*(5*Real.log x)*x^(1/10:ℝ)*(2*Real.log (2*(T/(1/10))+1))) ≤
    (2*E4RH.KΛ/(Real.pi*(Real.log 2)^2)+1/Real.log 2+16/Real.pi+
      (95*MH+80*ML)/(2*Real.pi))*Real.sqrt x*(Real.log x)^2 := by
  have hx0 : 0<x := by linarith
  have hT0 : 0<T := (pow_pos hx0 _).trans_le hT
  have hpi := Real.pi_pos
  have hK := E4RH.KΛ_nonneg
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2≤Real.log x := Real.log_le_log (by norm_num) hx
  have hl0 : 0≤Real.log x := hlog2.le.trans hlogx
  have hroot : 1≤Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤x by linarith)
  let L := Real.log x
  let R := Real.sqrt x
  have z₁ : E4RH.KΛ*x^2*(x+1)/(Real.pi*T) ≤ (2*E4RH.KΛ/(Real.pi*(Real.log 2)^2))*R*L^2 := by
    have hr : x^2*(x+1)≤2*T := by
      have h := mul_le_mul_of_nonneg_left (show x+1≤2*x by linarith) (show 0≤x^2 by positivity)
      have h' := mul_le_mul_of_nonneg_left hT (show (0:ℝ)≤2 by norm_num)
      nlinarith only [h,h']
    have hrat : x^2*(x+1)/T≤2 := (div_le_iff₀ hT0).2 hr
    calc
      _ = (E4RH.KΛ/Real.pi)*(x^2*(x+1)/T) := by ring
      _ ≤ (E4RH.KΛ/Real.pi)*2 := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = (2*E4RH.KΛ/(Real.pi*(Real.log 2)^2))*(1*(Real.log 2)^2) := by field_simp [hlog2.ne']
      _ ≤ (2*E4RH.KΛ/(Real.pi*(Real.log 2)^2))*R*L^2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hroot (pow_le_pow_left₀ hlog2.le hlogx _) (by positivity)
            ((zero_le_one : (0:ℝ)≤1).trans hroot)) (by positivity)
  have hL2 : L≤(1/Real.log 2)*L^2 := by
    have h : Real.log 2≤L := hlogx
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hlog2]
    nlinarith only [mul_le_mul_of_nonneg_left h hl0]
  have z₂ : L*(1+4*Real.log (T+1)/Real.pi) ≤ (1/Real.log 2+16/Real.pi)*R*L^2 := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog₁ (by norm_num : (0:ℝ)≤4)) hpi.le
    calc
      _ ≤ L*(1+4*(4*L)/Real.pi) := mul_le_mul_of_nonneg_left (add_le_add_right h 1) hl0
      _ = L+(16/Real.pi)*L^2 := by ring
      _ ≤ (1/Real.log 2)*L^2+(16/Real.pi)*L^2 := add_le_add_left hL2 _
      _ = (1/Real.log 2+16/Real.pi)*L^2 := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hroot) (by positivity)
  have z₃ : 2*((19/10)*(MH*(5*L)^2*x^2/T)) ≤ 95*MH*R*L^2 := by
    have hr : x^2/T≤1 := by
      apply (div_le_one hT0).2
      refine le_trans ?_ hT
      rw [pow_succ x 2]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    calc
      _ = (95*MH*L^2)*(x^2/T) := by ring
      _ ≤ (95*MH*L^2)*R := mul_le_mul_of_nonneg_left (hr.trans hroot) (by positivity)
      _ = _ := by ring
  have z₄ : ML*(5*L)*x^(1/10:ℝ)*(2*Real.log (2*(T/(1/10))+1)) ≤ 80*ML*R*L^2 := by
    have ht : 0≤Real.log (2*(T/(1/10))+1) := Real.log_nonneg (by linarith)
    calc
      _ ≤ ML*(5*L)*R*(2*(8*L)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (root_le_for_pow (by linarith)) (by positivity))
          (mul_le_mul_of_nonneg_left hlog₂ (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  have z₅ := mul_le_mul_of_nonneg_left (add_le_add z₃ z₄) (show 0≤(1:ℝ)/(2*Real.pi) by positivity)
  exact (add_le_add (add_le_add z₁ z₂) z₅).trans_eq (by dsimp only [L,R]; ring)

/-- Compose the contour formula and the local zero estimates at height `x^3`. -/
theorem primitiveTwistPNT_of_data (hgrh : DirichletLZerosOnLine) (hright : DirichletLNonvanishingRightOfHalf)
    (hleft : PrimitiveLeftEdge) (hhor : PrimitiveHorizontal) (hrec : PrimitiveRecipSum) : PrimitiveTwistPNT := by
  obtain ⟨CL,hCL,hL⟩ := hleft
  obtain ⟨CH,hCH,hH⟩ := hhor
  obtain ⟨CZ,hCZ,hZ⟩ := hrec
  have hpi := Real.pi_pos
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK := E4RH.KΛ_nonneg
  let C := 2*E4RH.KΛ/(Real.pi*(Real.log 2)^2)+1/Real.log 2+16/Real.pi+(95*CH+80*CL)/(2*Real.pi)
  refine ⟨C+20*CZ,by dsimp [C]; positivity,fun k hk χ hprim hχ x hqx => ?_⟩
  let q := dyadic k
  have hq : 2≤q := by
    exact (show 2^1≤(2:ℕ)^k from pow_le_pow_right₀ (by norm_num) hk).trans_eq rfl
  have hx : 2≤x := hq.trans hqx
  have hx' : 2≤(x:ℝ) := by exact_mod_cast hx
  have hxp : 0<(x:ℝ) := by linarith
  have hx3 : 3≤(x:ℝ)^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx' 3
    norm_num at h
    linarith
  obtain ⟨T,hT,hT',hgap,hHor⟩ := hH k hk χ hprim hχ ((x:ℝ)^3) hx3
  have hT2 : 2≤T := by linarith
  obtain ⟨S,hS,hrec⟩ := hZ k hk χ hprim hχ T hT2
  have hqp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hqx' : (q:ℝ)≤x := by exact_mod_cast hqx
  obtain ⟨hlog₁,hlogT,_,hlogQ,hlog₂⟩ := log_envelopes hx' hT hT' hqp hqx'
  have hscale : zeroScale q T ≤ 5*Real.log (x:ℝ) := by
    unfold zeroScale
    rwa [abs_of_nonneg (by linarith)]
  have hscale0 : 0≤zeroScale q T := by
    unfold zeroScale
    apply Real.log_nonneg
    have := abs_nonneg T
    nlinarith
  have hscope (u : ℝ) (hu : u∈Set.Icc (-T) T) :
      ‖dLogL χ ((1/10:ℂ)+(u:ℂ)*I)‖≤CL*(5*Real.log (x:ℝ)) := by
    have hb := hL k hk χ hprim hχ u
    have hcmp : zeroScale q u≤zeroScale q T := by
      unfold zeroScale
      rw [abs_of_nonneg (by linarith : 0≤T)]
      exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
        (add_le_add_left (abs_le.mpr hu) _) hqp.le)
    exact hb.trans (mul_le_mul_of_nonneg_left (hcmp.trans hscale) hCL)
  have hH' (σ : ℝ) (h₁ : 1/10≤σ) (h₂ : σ≤2) :
      ‖dLogL χ ((σ:ℂ)+(T:ℂ)*I)‖≤CH*(5*Real.log (x:ℝ))^2 ∧
      ‖dLogL χ ((σ:ℂ)-(T:ℂ)*I)‖≤CH*(5*Real.log (x:ℝ))^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscale0 hscale 2) hCH
    exact ⟨(hHor σ h₁ h₂).1.trans h,(hHor σ h₁ h₂).2.trans h⟩
  have hExp := explicit_twist_at hgrh hright χ hχ x hx hT2 (by positivity : 0≤CH*(5*Real.log (x:ℝ))^2)
    (by positivity : 0≤CL*(5*Real.log (x:ℝ))) S hS hgap hH' hscope
  have hExp' := hExp.trans (edge_error_scale hx' hT hCH hCL hlog₁ hlog₂)
  have hzero : ‖∑ s ∈ S, E4RH.pk (x:ℝ) s*(zeroMult χ s:ℂ)‖ ≤ 20*CZ*Real.sqrt (x:ℝ)*(Real.log (x:ℝ))^2 := by
    refine (norm_zero_terms χ hxp S hS).trans ?_
    calc
      _ ≤ Real.sqrt (x:ℝ)*(CZ*zeroScale q T*Real.log (T+2)) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ Real.sqrt (x:ℝ)*(CZ*(5*Real.log (x:ℝ))*(4*Real.log (x:ℝ))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hscale hCZ) hlogT
          (Real.log_nonneg (by linarith)) (by positivity)) (by positivity)
      _ = _ := by ring
  have h := norm_sub_le (psiTwist χ x + ∑ s ∈ S, E4RH.pk (x:ℝ) s*(zeroMult χ s:ℂ))
    (∑ s ∈ S, E4RH.pk (x:ℝ) s*(zeroMult χ s:ℂ))
  rw [add_sub_cancel_right] at h
  exact h.trans ((add_le_add hExp' hzero).trans_eq (by dsimp only [C]; ring))

end
end DyadicGRH
