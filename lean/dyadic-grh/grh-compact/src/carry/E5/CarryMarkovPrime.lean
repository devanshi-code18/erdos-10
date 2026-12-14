import E5.CarryMarkovFourier
import E5.CarryPrime

/-! # Uniform dyadic character estimate for weighted pairs of words -/

namespace E5.Carry.Markov

open Finset DirichletCharacter

noncomputable section

lemma pairedCoeffInv_one (n r : ℕ) (hn : Odd n) (μ : WordLaw r) : pairedCoeffInv n r μ 1=1 := by
  have h (s t : ℕ) : (1:DirichletCharacter ℂ (modulus r)) ((residue n r ((s+t)%base r))⁻¹)=1 := by
    let u := (residue_isUnit n r ((s+t)%base r) hn).unit
    change (1:DirichletCharacter ℂ (modulus r)) ((u:ZMod (modulus r))⁻¹)=1
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply (u⁻¹).isUnit
  have htotal : (∑ s ∈ range (base r), (μ.mass s:ℂ))=1 := by exact_mod_cast μ.total
  unfold pairedCoeffInv
  simp_rw [h,mul_one,← Finset.mul_sum,htotal,mul_one]
  exact htotal

lemma weighted_prime_chars (n r lo hi : ℕ) (hn : Odd n) (μ : WordLaw r) :
    ((modulus r).totient:ℂ)*(pairAvg μ (primeMass n r lo hi):ℂ) =
      ∑ χ : DirichletCharacter ℂ (modulus r), pairedCoeffInv n r μ χ*primeCharMass r lo hi χ := by
  classical
  let S := range (base r)
  let q := modulus r
  let G (s t : ℕ) : ℂ := (μ.mass s:ℂ)*(μ.mass t:ℂ)
  let F (s t : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
    χ ((residue n r ((s+t)%base r))⁻¹)*primeCharMass r lo hi χ
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, G s t*(∑ χ : DirichletCharacter ℂ q, F s t χ) := by
      unfold pairAvg
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]
      rw [show (∑ χ : DirichletCharacter ℂ q, F s t χ)=
        (q.totient:ℂ)*(primeMass n r lo hi ((s+t)%base r):ℂ) from (primeMass_chars n r lo hi _ hn).symm]
      dsimp only [G,q,base]
      ring
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ s ∈ S, ∑ t ∈ S, G s t*F s t χ := by
      simp only [Finset.mul_sum]
      simp_rw [sum_comm (s := S) (t := (univ : Finset (DirichletCharacter ℂ q)))]
    _ = _ := by
      unfold pairedCoeffInv
      simp only [Finset.sum_mul]
      refine sum_congr rfl fun χ _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      dsimp only [G,F]
      ring

/-- Weighted prime mass with its collision-entropy error, with no restrictions on the shape of the law. -/
theorem weighted_prime_mass_lower (hP : DyadicPrimeCharInterval) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n r lo hi : ℕ), Odd n → 0 < r → modulus r ≤ lo → lo ≤ hi → ∀ μ : WordLaw r,
      ((hi-lo:ℕ):ℝ)/(modulus r).totient -
        C*Real.sqrt (hi:ℝ)*(Real.log (2*(hi:ℝ)))^2*collision μ ≤
        pairAvg μ (primeMass n r lo hi) := by
  obtain ⟨C,hC,he⟩ := hP
  refine ⟨C,hC,?_⟩
  intro n r lo hi hn hr hlo hhi μ
  classical
  let q := modulus r
  let φ : ℝ := q.totient
  let N : ℝ := (hi-lo:ℕ)
  let W : ℝ := pairAvg μ (primeMass n r lo hi)
  let err : ℝ := C*Real.sqrt (hi:ℝ)*(Real.log (2*(hi:ℝ)))^2
  have hφ : 0 < φ := by
    change 0 < (q.totient:ℝ)
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by dsimp [q]; positivity)
  let E (χ : DirichletCharacter ℂ q) : ℂ := primeCharMass r lo hi χ - if χ=1 then (N:ℂ) else 0
  have hE (χ : DirichletCharacter ℂ q) : ‖E χ‖ ≤ err := by
    have h := he (2*r) (by omega) χ lo hi hlo hhi
    simpa only [E,N,primeCharMass,Nat.cast_ofNat,Complex.ofReal_natCast] using h
  have hchars : (φ:ℂ)*(W:ℂ) = ∑ χ : DirichletCharacter ℂ q, pairedCoeffInv n r μ χ * primeCharMass r lo hi χ := by
    simpa only [φ,q,W,Complex.ofReal_natCast] using weighted_prime_chars n r lo hi hn μ
  have hprincipal : (∑ χ : DirichletCharacter ℂ q,
      pairedCoeffInv n r μ χ * (if χ=1 then (N:ℂ) else 0)) = (N:ℂ) := by
    rw [sum_eq_single (1:DirichletCharacter ℂ q)]
    · simp [pairedCoeffInv_one n r hn μ]
    · intro χ _ hχ; simp [hχ]
    · intro h; exact (h (mem_univ _)).elim
  have hsplit : (φ:ℂ)*(W:ℂ)-(N:ℂ) = ∑ χ : DirichletCharacter ℂ q, pairedCoeffInv n r μ χ*E χ := by
    rw [hchars,← hprincipal,← Finset.sum_sub_distrib]
    exact sum_congr rfl fun χ _ => by dsimp only [E]; ring
  have hnorm : ‖∑ χ : DirichletCharacter ℂ q, pairedCoeffInv n r μ χ*E χ‖ ≤ err*φ*collision μ := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖pairedCoeffInv n r μ χ*E χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖pairedCoeffInv n r μ χ‖*err := by
        refine sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hE χ) (norm_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul,sum_pairedCoeffInv_norm n r hn μ]
        change (φ*collision μ)*err=err*φ*collision μ
        ring
  have hb := calc
    |φ*W-N| = ‖((φ*W-N:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ = ‖∑ χ : DirichletCharacter ℂ q, pairedCoeffInv n r μ χ*E χ‖ := by push_cast; rw [hsplit]
    _ ≤ _ := hnorm
  have hlin : N ≤ (W+err*collision μ)*φ := by linear_combination (abs_le.mp hb).1
  have hd := (div_le_iff₀ hφ).2 hlin
  change N/φ-err*collision μ≤W
  linarith only [hd]

end
end E5.Carry.Markov
