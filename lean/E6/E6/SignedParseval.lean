import E6.SignedCount

/-! # Finite Parseval for the signed combination of the two shift families -/

namespace Erdos10.Explicit.Signed

open Finset MeasureTheory Erdos10.Uncond
open scoped Classical

noncomputable section

lemma phase_eq_ex (t : ℝ) : phase t=ex t := rfl

/-- An elementary finite coefficient extractor. -/
def coeff {ι : Type*} (I : Finset ι) (w : ι→ℝ) (ν : ι→ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ I, if ν i=n then w i else 0

lemma coeff_spectrum {ι : Type*} (I : Finset ι) (w : ι→ℝ) (ν : ι→ℕ) {T : Finset ℕ}
    (hT : ∀ i∈I, ν i∈T) (α : ℝ) :
    (∑ n∈T,(coeff I w ν n:ℂ)*phase ((n:ℝ)*α))=
      ∑ i∈I,(w i:ℂ)*phase ((ν i:ℝ)*α) := by
  unfold coeff
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (ν i) (hT i hi)]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]

lemma coeff_parseval_le {ι : Type*} (I : Finset ι) (w : ι→ℝ) (ν : ι→ℕ) (T : Finset ℕ) :
    (∑ n∈T,coeff I w ν n ^2) ≤
      ∫ α in (0:ℝ)..1, ‖∑ i∈I,(w i:ℂ)*phase ((ν i:ℝ)*α)‖^2 := by
  let U := T ∪ I.image ν
  have hU : ∀ i∈I, ν i∈U := fun i hi => mem_union_right _ (mem_image_of_mem _ hi)
  have hp := Erdos10.Uncond.parseval U (coeff I w ν) (fun n => (n:ℤ))
  simp only [Int.cast_natCast] at hp
  have hc : (∑ n∈U,∑ m∈U,if (n:ℤ)=m then coeff I w ν n*coeff I w ν m else 0)=
      ∑ n∈U,coeff I w ν n^2 := by
    refine sum_congr rfl fun n hn => ?_
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp [pow_two]
    · intro m _ hm
      simp [Ne.symm hm]
  rw [hc] at hp
  calc
    _ ≤ ∑ n∈U, coeff I w ν n^2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [← hp]; simp_rw [← phase_eq_ex,coeff_spectrum I w ν hU]

lemma dyadic_fin (L : ℕ) (α : ℝ) : dyadic L α=(∑ i : Fin L, phase ((2^((i:ℕ)+1):ℕ)*α))/(L:ℂ) := by
  unfold dyadic
  exact congrArg (fun a : ℂ => a/(L:ℂ))
    (Fin.sum_univ_eq_sum_range (fun i => phase ((2^(i+1):ℕ)*α)) L).symm

lemma dyadic_pow (L j : ℕ) (α : ℝ) : dyadic L α^j=
    (∑ a : Fin j → Fin L, phase ((sa a:ℝ)*α))/(L:ℂ)^j := by
  rw [dyadic_fin,div_pow]
  congr 1
  rw [← Fin.prod_const,Finset.prod_univ_sum,Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  simp only [phase_eq_ex]
  rw [← ex_sum]
  congr 1
  unfold sa
  push_cast
  rw [Finset.sum_mul]

abbrev Family (L : ℕ) := (ℕ × (Fin 10→Fin L)) ⊕ (ℕ × (Fin 9→Fin L))

def family (A : Finset ℕ) (L : ℕ) : Finset (Family L) :=
  (A ×ˢ univ).disjSum (A ×ˢ univ)

def freq {L : ℕ} : Family L → ℕ :=
  Sum.elim (fun i => i.1+sa i.2) (fun i => i.1+sa i.2)

def weight (L : ℕ) : Family L → ℝ :=
  Sum.elim (fun i => Real.log (i.1:ℝ)/(L:ℝ)^10/(1-correction))
    (fun i => -(correction*(Real.log (i.1:ℝ)/(L:ℝ)^9))/(1-correction))

lemma signedCount_eq_coeff (w : Layout) (X : ℝ) (n : ℕ) :
    signedCount w X n=coeff (family (inputPrimes w X) (bitLength X)) (weight (bitLength X)) freq n := by
  unfold signedCount count coeff family weight freq
  rw [Finset.sum_disjSum,Finset.sum_product,Finset.sum_product]
  simp only [Sum.elim_inl,Sum.elim_inr]
  simp only [div_eq_mul_inv,sub_eq_add_neg,add_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  simp_rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  all_goals
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro a ha
    split_ifs <;> ring

lemma signedSpectrum_eq (A : Finset ℕ) (L : ℕ) (α : ℝ) :
    (∑ i∈family A L,(weight L i:ℂ)*phase ((freq i:ℝ)*α)) =
      primeSpectrum A α*signedPoly (dyadic L α) := by
  have hc : (1:ℂ)-(correction:ℂ)≠0 := by norm_num [correction]
  have hP : signedPoly (dyadic L α)=
      ((dyadic L α)^10-(correction:ℂ)*(dyadic L α)^9)/(1-(correction:ℂ)) := by
    unfold signedPoly
    ring
  rw [hP,dyadic_pow L 10,dyadic_pow L 9]
  unfold family weight freq primeSpectrum
  rw [Finset.sum_disjSum,Finset.sum_product,Finset.sum_product]
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [Nat.cast_add,add_mul,phase_eq_ex,ex_add]
  rw [← mul_div_assoc, mul_sub, sub_div]
  simp only [sub_eq_add_neg]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← Finset.sum_neg_distrib,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro a _
    ring
  · apply sum_congr rfl
    intro p _
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    ring

theorem signedCount_sq_le_integral (w : Layout) (X : ℝ) :
    (∑ n∈outputTargets w X,signedCount w X n^2) ≤
      ∫ α in Set.Icc (0:ℝ) 1, ‖S w X α‖^2*‖signedPoly (z X α)‖^2 := by
  simp_rw [signedCount_eq_coeff]
  refine (coeff_parseval_le _ _ _ _).trans_eq ?_
  simp_rw [signedSpectrum_eq,norm_mul,mul_pow]
  exact Erdos10.Uncond.intervalIntegral_eq_Icc _

end
end Erdos10.Explicit.Signed
