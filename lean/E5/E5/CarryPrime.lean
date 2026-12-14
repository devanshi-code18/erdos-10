import E5.CarryFourier
import E5.CarryPrimePNT

/-! # Weighted prime mass for the paired dyadic sphere -/

namespace E5.Carry

open Finset DirichletCharacter

open Classical in
noncomputable def primeMass (n r lo hi t : ℕ) : ℝ :=
  ∑ p ∈ (Ioc lo hi).filter Nat.Prime,
    if (p : ZMod (modulus r)) = residue n r t then Real.log (p:ℝ) else 0

noncomputable def primeCharMass (r lo hi : ℕ) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ p ∈ (Ioc lo hi).filter Nat.Prime,
    (Real.log (p:ℝ):ℂ)*χ (p:ZMod (modulus r))

lemma primeMass_chars (n r lo hi t : ℕ) (hn : Odd n) :
    ((modulus r).totient : ℂ) * (primeMass n r lo hi t : ℂ) =
      ∑ χ : DirichletCharacter ℂ (modulus r), χ ((residue n r t)⁻¹)*primeCharMass r lo hi χ := by
  classical
  unfold primeMass primeCharMass
  simp only [Complex.ofReal_sum]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (DirichletCharacter ℂ (modulus r))))]
  refine sum_congr rfl fun p _ => ?_
  have horth := sum_char_inv_mul_char_eq ℂ (residue_isUnit n r t hn) (p : ZMod (modulus r))
  calc
    _ = (Real.log (p:ℝ):ℂ)*(∑ χ : DirichletCharacter ℂ (modulus r),
      χ ((residue n r t)⁻¹)*χ (p:ZMod (modulus r))) := by
        rw [horth]
        by_cases hc : (p:ZMod (modulus r)) = residue n r t
        · simp only [if_pos hc,if_pos hc.symm]; ring
        · simp only [if_neg hc,if_neg (Ne.symm hc),Complex.ofReal_zero,mul_zero]
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

lemma pairCoeffInv_one (n r K : ℕ) (hn : Odd n) :
    pairCoeffInv n r K 1 = ((sphere r K).card : ℂ)^2 := by
  unfold pairCoeffInv
  have ha (s t : ℕ) : (1 : DirichletCharacter ℂ (modulus r)) ((residue n r ((s+t)%base r))⁻¹) = 1 := by
    let u := (residue_isUnit n r ((s+t)%base r) hn).unit
    change (1 : DirichletCharacter ℂ (modulus r)) ((u : ZMod (modulus r))⁻¹) = 1
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply (u⁻¹).isUnit
  simp only [ha,sum_const,nsmul_eq_mul,mul_one,pow_two]

/-- From the separate-character interval estimate, an exact sphere pair loses only `1/M`
in the square-root error, rather than the Cauchy--Schwarz error for an arbitrary residue union. -/
theorem pairPrimeMass_lower (hP : DyadicPrimeCharInterval) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n r K lo hi : ℕ), Odd n → 0 < r → K ≤ r → modulus r ≤ lo → lo ≤ hi →
      ((hi-lo:ℕ):ℝ)/(modulus r).totient -
        C*Real.sqrt (hi:ℝ)*(Real.log (2*(hi:ℝ)))^2/(sphere r K).card ≤
        pairAverage r K (primeMass n r lo hi) := by
  obtain ⟨C,hC,he⟩ := hP
  refine ⟨C,hC,?_⟩
  intro n r K lo hi hn hr hK hlo hhi
  classical
  let q := modulus r
  let S := sphere r K
  let M : ℝ := S.card
  let φ : ℝ := q.totient
  let N : ℝ := (hi-lo:ℕ)
  let W : ℝ := ∑ s ∈ S, ∑ t ∈ S, primeMass n r lo hi ((s+t)%base r)
  let err : ℝ := C*Real.sqrt (hi:ℝ)*(Real.log (2*(hi:ℝ)))^2
  have hφ : 0 < φ := by
    change 0 < (q.totient:ℝ)
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by dsimp [q]; positivity)
  have hM : 0 < M := by
    dsimp only [M,S]
    rw [sphere_card]
    exact_mod_cast Nat.choose_pos hK
  let E (χ : DirichletCharacter ℂ q) : ℂ := primeCharMass r lo hi χ - if χ=1 then (N:ℂ) else 0
  have hE (χ : DirichletCharacter ℂ q) : ‖E χ‖ ≤ err := by
    have h := he (2*r) (by omega) χ lo hi hlo hhi
    simpa only [E,N,primeCharMass,Nat.cast_ofNat,Complex.ofReal_natCast] using h
  have hchars : (φ:ℂ)*(W:ℂ) =
      ∑ χ : DirichletCharacter ℂ q, pairCoeffInv n r K χ * primeCharMass r lo hi χ := by
    let F (s t : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
      χ ((residue n r ((s+t)%base r))⁻¹)*primeCharMass r lo hi χ
    calc
      _ = ∑ s ∈ S, ∑ t ∈ S, ∑ χ : DirichletCharacter ℂ q, F s t χ := by
        dsimp only [W]
        simp only [Complex.ofReal_sum,Finset.mul_sum]
        exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => primeMass_chars n r lo hi _ hn
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ S, ∑ t ∈ S, F s t χ := by
        simp_rw [sum_comm (s := S) (t := (univ : Finset (DirichletCharacter ℂ q)))]
      _ = _ := by
        unfold pairCoeffInv
        simp only [Finset.sum_mul]
        rfl
  have hprincipal : (∑ χ : DirichletCharacter ℂ q,
      pairCoeffInv n r K χ * (if χ=1 then (N:ℂ) else 0)) = ((M:ℝ):ℂ)^2*(N:ℂ) := by
    rw [sum_eq_single (1:DirichletCharacter ℂ q)]
    · simp only [ite_true,pairCoeffInv_one n r K hn,M,S,Complex.ofReal_natCast]
    · intro χ _ hχ; simp [hχ]
    · intro h; exact (h (mem_univ _)).elim
  have hsplit : (φ:ℂ)*(W:ℂ)-((M:ℝ):ℂ)^2*(N:ℂ) =
      ∑ χ : DirichletCharacter ℂ q, pairCoeffInv n r K χ*E χ := by
    rw [hchars,← hprincipal,← Finset.sum_sub_distrib]
    exact sum_congr rfl fun χ _ => by dsimp only [E]; ring
  have hnorm : ‖∑ χ : DirichletCharacter ℂ q, pairCoeffInv n r K χ*E χ‖ ≤ err*φ*M := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖pairCoeffInv n r K χ*E χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖pairCoeffInv n r K χ‖*err := by
        refine sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hE χ) (norm_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        simp_rw [pairCoeffInv_norm n r K hn]
        rw [sum_pairCoeff_norm n r K hn]
        change (φ*M)*err=err*φ*M
        ring
  have hr := calc
    |φ*W-M^2*N| = ‖((φ*W-M^2*N:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ = ‖∑ χ : DirichletCharacter ℂ q, pairCoeffInv n r K χ*E χ‖ := by push_cast; rw [hsplit]
    _ ≤ _ := hnorm
  have hlin : M^2*N ≤ (W+err*M)*φ := by
    have h := (abs_le.mp hr).1
    linear_combination h
  have hd := (div_le_iff₀ hφ).2 hlin
  change N/φ-err/M ≤ W/M^2
  apply (le_div_iff₀ (pow_pos hM _)).2
  calc
    _ = (M^2*N)/φ-err*M := by field_simp [hM.ne',hφ.ne'] <;> ring
    _ ≤ W := by linarith only [hd]

end E5.Carry
