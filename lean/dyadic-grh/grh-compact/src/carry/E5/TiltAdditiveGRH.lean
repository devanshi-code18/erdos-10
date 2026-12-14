import E5.TiltCharacterGRH

/-! # The additive consequence on the same restricted offsets -/

namespace E5
open Finset ArithmeticFunction DyadicGRH
open scoped Classical

/-- The additive consequence of the restricted character estimate, with the
same offset range. This does not assert the older unrestricted `LemmaG`. -/
def LemmaGRestricted : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x → ∀ a : ℤ, Int.gcd a q = 1 →
    ∀ β : ℝ, |β| * Real.sqrt (x : ℝ) ≤ 16 →
      ‖(∑ n ∈ Icc 1 x, (vonMangoldt n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / q + β))) -
        (moebius q : ℂ) / (q.totient : ℂ) * ∑ n ∈ Icc 1 x, ee ((n : ℝ) * β)‖ ≤
      C * Real.sqrt (q : ℝ) * Real.sqrt (x : ℝ) * Real.sqrt (1 + |β| * (x : ℝ)) *
        Real.log ((q : ℝ) * (x : ℝ)) ^ 2

/-- The same character expansion works on all of the restricted offsets, not
just the smaller Dirichlet arcs of the separate additive bridge. -/
theorem lemmaGRestricted_of_character (hC : LemmaGcharRestricted) : LemmaGRestricted := by
  obtain ⟨C,hC⟩ := hC
  refine ⟨|C|+12,?_⟩
  intro x hx q hq hqx a ha β hβ
  haveI : NeZero q := ⟨by omega⟩
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  let u := (a:ℝ)/q+β
  let V := signedPrefixV (x:ℝ) β
  let H (χ : DirichletCharacter ℂ q) := χ⁻¹ (a : ZMod q)*gaussSum χ ZMod.stdAddChar
  let D (χ : DirichletCharacter ℂ q) := if χ=1 then V else 0
  let E (χ : DirichletCharacter ℂ q) := twistedSum χ (x:ℝ) β-D χ
  let nonunit := ∑ n ∈ (Icc 1 ⌊(x:ℝ)⌋₊).filter (fun n : ℕ => ¬n.Coprime q),
    (vonMangoldt n:ℂ)*signedPhase ((n:ℝ)*u)
  let W : ℝ := Real.sqrt (x:ℝ)*Real.sqrt (1+|β| *(x:ℝ))*Real.log ((q:ℝ)*(x:ℝ))^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ha' : IsUnit (a : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime,Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm]
    exact_mod_cast ha
  have hc (χ : DirichletCharacter ℂ q) : ‖E χ‖ ≤ |C| *W := by
    have h := hC x hx q hq hqx χ β hβ
    simp only [ee_eq_grhPhase] at h
    have h' : ‖E χ‖ ≤ C*W := by
      dsimp [E,D,V,W,twistedSum,signedPrefixV]
      rw [Nat.floor_natCast]
      convert h using 1 <;> ring
    exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hW)
  have hprin : (∑ χ : DirichletCharacter ℂ q, H χ*D χ)=(moebius q:ℂ)*V := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp only [H,D,inv_one,MulChar.one_apply ha',one_mul,if_pos rfl,DyadicGRH.gaussSum_one_eq_moebius]
    · intro χ _ hχ
      simp [D,hχ]
  have hsum : (∑ χ : DirichletCharacter ℂ q, H χ*twistedSum χ⁻¹ (x:ℝ) β)=
      (∑ χ : DirichletCharacter ℂ q,H χ*E χ⁻¹)+(moebius q:ℂ)*V := by
    rw [← hprin,← sum_add_distrib]
    apply sum_congr rfl
    intro χ _
    have hD : D χ⁻¹ = D χ := by simp [D,inv_eq_one]
    dsimp only [E]
    rw [hD]
    ring
  have hf : signedPrefixLambda (x:ℝ) u - (moebius q:ℂ)/(q.totient:ℂ)*V =
      (q.totient:ℂ)⁻¹*(∑ χ : DirichletCharacter ℂ q,H χ*E χ⁻¹)+nonunit := by
    rw [DyadicGRH.TwistA.prefix_expand q a ha' (x:ℝ) β,hsum]
    change (q.totient:ℂ)⁻¹*((∑ χ : DirichletCharacter ℂ q,H χ*E χ⁻¹)+(moebius q:ℂ)*V)+nonunit - _ = _
    rw [div_eq_mul_inv]
    ring
  have hsumτ : ‖∑ χ : DirichletCharacter ℂ q,H χ*E χ⁻¹‖ ≤ (q.totient:ℝ)*Real.sqrt (q:ℝ)*(|C| *W) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q,‖gaussSum χ ZMod.stdAddChar‖*(|C| *W) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul,show ‖H χ‖=‖χ⁻¹ (a:ZMod q)‖*‖gaussSum χ ZMod.stdAddChar‖ by exact norm_mul _ _]
        apply mul_le_mul _ (hc χ⁻¹) (norm_nonneg _) (norm_nonneg _)
        exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) hW)
        exact TwistG.sum_norm_gaussSum_le.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)) hφ.le)
  have hbound : ‖(q.totient:ℂ)⁻¹*(∑ χ : DirichletCharacter ℂ q,H χ*E χ⁻¹)‖≤|C| *Real.sqrt (q:ℝ)*W := by
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hsumτ (by positivity)).trans_eq (by field_simp <;> ring)
  have hrest : ‖nonunit‖ ≤ 12 * Real.sqrt (q:ℝ) * W := by
    have h₁ := (TwistA.norm_nonunit_part q (x:ℝ) u).trans (TwistP.nonunitLambda_le_env q hq (x:ℝ) hx')
    have h₂ : 1 ≤ Real.sqrt (q:ℝ) := Real.one_le_sqrt.mpr hq'
    have h₃ : 1 ≤ Real.sqrt (1+|β| *(x:ℝ)) := Real.one_le_sqrt.mpr
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
    have h₄ := mul_le_mul h₂ h₃ (by norm_num : (0:ℝ) ≤ 1) (Real.sqrt_nonneg _)
    have h₅ : 0≤12*Real.sqrt (x:ℝ)*Real.log ((q:ℝ)*(x:ℝ))^2 := by positivity
    refine h₁.trans ?_
    dsimp [W]
    nlinarith only [mul_le_mul_of_nonneg_right h₄ h₅]
  have ht : ‖signedPrefixLambda (x:ℝ) u - (moebius q:ℂ)/(q.totient:ℂ)*V‖≤(|C|+12)*Real.sqrt (q:ℝ)*W := by
    rw [hf]
    exact (norm_add_le _ _).trans ((add_le_add hbound hrest).trans_eq (by ring))
  simp only [u,V, W, signedPrefixLambda,signedPrefixV,Nat.floor_natCast,← ee_eq_grhPhase] at ht
  convert ht using 1 <;> ring

/-- The restricted additive consequence on the pinned formalized GRH proof. -/
theorem lemmaGRestricted_grhLean : LemmaGRestricted :=
  lemmaGRestricted_of_character lemmaGcharRestricted_grhLean

end E5
