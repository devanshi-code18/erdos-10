import E5.CylGen
import E5.CarrySphere

/-! # Exact Fourier norm for the paired dyadic sphere -/

namespace E5.Carry

open Finset
open scoped ComplexConjugate

abbrev base (r : ℕ) : ℕ := 2^r
abbrev modulus (r : ℕ) : ℕ := 2^(2*r)

lemma modulus_eq (r : ℕ) : modulus r = base r * base r := by
  simp only [modulus, base, two_mul, pow_add]

lemma base_pos (r : ℕ) : 0 < base r := by positivity

/-- The translated residue corresponding to middle block `t`. -/
def residue (n r t : ℕ) : ZMod (modulus r) := (n : ZMod (modulus r)) - (base r : ℕ)*t

lemma base_sq_zero (r : ℕ) : ((base r : ℕ) : ZMod (modulus r))^2 = 0 := by
  rw [← Nat.cast_pow, pow_two, ← modulus_eq, ZMod.natCast_self]

lemma residue_period (n r t : ℕ) : residue n r (t % base r) = residue n r t := by
  have ht : (t : ZMod (modulus r)) = ((t%base r:ℕ):ZMod (modulus r)) +
      (base r:ℕ)*((t/base r:ℕ):ZMod (modulus r)) := by
    have he := congrArg (fun a : ℕ => (a : ZMod (modulus r))) (Nat.mod_add_div t (base r)).symm
    simpa only [Nat.cast_add,Nat.cast_mul] using he
  symm
  calc
    _ = residue n r (t % base r) - ((base r:ℕ):ZMod (modulus r))^2*((t/base r:ℕ):ZMod (modulus r)) := by
      unfold residue
      nth_rw 1 [ht]
      ring
    _ = _ := by rw [base_sq_zero,zero_mul,sub_zero]

lemma residue_mul (n r s t : ℕ) : residue n r s * residue n r t =
    (n : ZMod (modulus r)) * residue n r ((s+t)%base r) := by
  rw [residue_period]
  calc
    _ = (n : ZMod (modulus r))*residue n r (s+t) + ((base r:ℕ):ZMod (modulus r))^2*s*t := by
      unfold residue; push_cast; ring
    _ = _ := by rw [base_sq_zero,zero_mul,zero_mul,add_zero]

lemma nat_isUnit (n r : ℕ) (hn : Odd n) : IsUnit (n : ZMod (modulus r)) := by
  have h : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn
  exact (ZMod.isUnit_iff_coprime _ _).2 (h.pow_right _)

lemma residue_isUnit (n r t : ℕ) (hn : Odd n) : IsUnit (residue n r t) := by
  let D := base r
  let u := D-t%D
  have hsum : (t+u)%D = 0 := by
    have htt : t%D < D := Nat.mod_lt t (base_pos r)
    have he : t%D+u=D := by dsimp [u]; omega
    have ht : t+u = (t%D+u)+D*(t/D) := by
      calc
        _ = (t%D+D*(t/D))+u := congrArg (·+u) (Nat.mod_add_div t D).symm
        _ = _ := by ring
    rw [ht,Nat.add_mul_mod_self_left,he,Nat.mod_self]
  have h : IsUnit (residue n r t * residue n r u) := by
    rw [residue_mul,hsum,show residue n r 0 = (n:ZMod (modulus r)) by simp [residue]]
    exact (nat_isUnit n r hn).mul (nat_isUnit n r hn)
  exact isUnit_of_mul_isUnit_left h

lemma residue_inj (n r : ℕ) {s t : ℕ} (hs : s < base r) (ht : t < base r)
    (h : residue n r s = residue n r t) : s = t := by
  have hh : ((base r*s : ℕ) : ZMod (modulus r)) = ((base r*t : ℕ) : ZMod (modulus r)) := by
    simp only [Nat.cast_mul]
    unfold residue at h
    exact sub_right_injective h
  have he := (ZMod.natCast_eq_natCast_iff' (base r*s) (base r*t) (modulus r)).mp hh
  have hD := base_pos r
  rw [Nat.mod_eq_of_lt (modulus_eq r ▸ Nat.mul_lt_mul_of_pos_left hs hD),
    Nat.mod_eq_of_lt (modulus_eq r ▸ Nat.mul_lt_mul_of_pos_left ht hD)] at he
  exact Nat.eq_of_mul_eq_mul_left hD he

lemma mem_sphere_lt {r K t : ℕ} (h : t ∈ sphere r K) : t < base r :=
  mem_range.mp (mem_filter.mp h).1

/-- Uniform average over the two sphere entries, with reduction to the middle block. -/
noncomputable def pairAverage (r K : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ s ∈ sphere r K, ∑ t ∈ sphere r K, f ((s+t)%base r)) / ((sphere r K).card : ℝ)^2

/-- Natural representative of the translated residue. -/
def residueNat (n r s : ℕ) : ℕ := (residue n r s).val

lemma residueNat_cast (n r s : ℕ) : ((residueNat n r s : ℕ) : ZMod (modulus r)) = residue n r s :=
  ZMod.natCast_zmod_val _

lemma residueNat_lt (n r s : ℕ) : residueNat n r s < modulus r := ZMod.val_lt _

noncomputable def pairCoeff (n r K : ℕ) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ sphere r K, ∑ t ∈ sphere r K, χ (residue n r ((s+t)%base r))

noncomputable def sphereCoeff (n r K : ℕ) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ sphere r K, χ (residue n r s)

lemma pairCoeff_factor (n r K : ℕ) (χ : DirichletCharacter ℂ (modulus r)) :
    χ (n : ZMod (modulus r)) * pairCoeff n r K χ = sphereCoeff n r K χ ^ 2 := by
  unfold pairCoeff sphereCoeff
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have h := congrArg (fun a : ZMod (modulus r) => χ a) (residue_mul n r s t)
  simpa only [map_mul] using h.symm

lemma pairCoeff_norm (n r K : ℕ) (hn : Odd n) (χ : DirichletCharacter ℂ (modulus r)) :
    ‖pairCoeff n r K χ‖ = ‖sphereCoeff n r K χ‖^2 := by
  let un := (nat_isUnit n r hn).unit
  have h : ‖χ (n : ZMod (modulus r))‖ = 1 := χ.unit_norm_eq_one un
  have he := congrArg (fun z : ℂ => ‖z‖) (pairCoeff_factor n r K χ)
  simpa only [norm_mul,h,one_mul,norm_pow] using he

/-- Exact unnormalized character Fourier `ℓ¹` norm of the paired sphere. -/
theorem sum_pairCoeff_norm (n r K : ℕ) (hn : Odd n) :
    (∑ χ : DirichletCharacter ℂ (modulus r), ‖pairCoeff n r K χ‖) =
      ((modulus r).totient : ℝ)*(sphere r K).card := by
  classical
  simp only [pairCoeff_norm n r K hn]
  let A := (sphere r K).image (residueNat n r)
  have hu : ∀ a ∈ A, IsUnit (a : ZMod (modulus r)) := by
    intro a ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    rw [residueNat_cast]
    exact residue_isUnit n r s hn
  have hi : ∀ a ∈ A, ∀ b ∈ A, (a:ZMod (modulus r)) = (b:ZMod (modulus r)) → a=b := by
    intro a ha b hb he
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp hb
    rw [residueNat_cast,residueNat_cast] at he
    exact congrArg ZMod.val he
  have hinj (s : ℕ) (hs : s ∈ sphere r K) (t : ℕ) (ht : t ∈ sphere r K)
      (he : residueNat n r s = residueNat n r t) : s=t := by
    apply residue_inj n r (mem_sphere_lt hs) (mem_sphere_lt ht)
    rw [← residueNat_cast n r s,← residueNat_cast n r t,he]
  have hcard : A.card = (sphere r K).card := card_image_of_injOn (fun _ hs _ ht he => hinj _ hs _ ht he)
  have hpars := E5.Cyl.parseval_chars A hu hi
  rw [hcard] at hpars
  rw [← hpars]
  refine sum_congr rfl fun χ _ => ?_
  congr 1
  unfold sphereCoeff
  rw [show (∑ b ∈ A, χ ((b : ZMod (modulus r))⁻¹)) =
      ∑ s ∈ sphere r K, χ ((residue n r s)⁻¹) by
    unfold A
    rw [Finset.sum_image (fun s hs t ht he => hinj s hs t ht he)]
    simp only [residueNat_cast]]
  have hc : conj (∑ s ∈ sphere r K, χ ((residue n r s)⁻¹)) =
      ∑ s ∈ sphere r K, χ (residue n r s) := by
    rw [map_sum]
    exact sum_congr rfl fun t _ => E5.Cyl.conj_chi_inv χ (residue_isUnit n r t hn).unit
  rw [← hc,Complex.norm_conj]

/-- Inverse-character coefficient used by progression inversion. -/
noncomputable def pairCoeffInv (n r K : ℕ) (χ : DirichletCharacter ℂ (modulus r)) : ℂ :=
  ∑ s ∈ sphere r K, ∑ t ∈ sphere r K, χ ((residue n r ((s+t)%base r))⁻¹)

lemma pairCoeffInv_norm (n r K : ℕ) (hn : Odd n) (χ : DirichletCharacter ℂ (modulus r)) :
    ‖pairCoeffInv n r K χ‖ = ‖pairCoeff n r K χ‖ := by
  have h : conj (pairCoeffInv n r K χ) = pairCoeff n r K χ := by
    unfold pairCoeffInv pairCoeff
    simp only [map_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ =>
      E5.Cyl.conj_chi_inv χ (residue_isUnit n r ((s+t)%base r) hn).unit
  rw [← h,Complex.norm_conj]

end E5.Carry
