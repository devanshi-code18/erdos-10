import E3.HeadLift

/-!
# Chinese-remainder blocks indexed by sets of exponent primes
-/

namespace E3

open Finset

/-- The part of `M` supported on the primes in `I`. -/
noncomputable def blockOf (M : ℕ) (I : Finset ℕ) : ℕ :=
  ∏ ℓ ∈ M.primeFactors.filter (· ∈ I), ℓ ^ M.factorization ℓ

/-- The part of `M` supported on the primes outside `I`. -/
noncomputable def coblockOf (M : ℕ) (I : Finset ℕ) : ℕ :=
  ∏ ℓ ∈ M.primeFactors.filter (· ∉ I), ℓ ^ M.factorization ℓ

lemma prod_primeFactors_pow (M : ℕ) (hM : M ≠ 0) : ∏ ℓ ∈ M.primeFactors, ℓ ^ M.factorization ℓ = M := by
  exact (Nat.prod_primeFactors_pow_factorization hM).symm

lemma coblock_mul_block (M : ℕ) (hM : M ≠ 0) (I : Finset ℕ) : coblockOf M I * blockOf M I = M := by
  unfold coblockOf blockOf
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not, prod_primeFactors_pow M hM]

lemma coprime_coblock_block (M : ℕ) (I : Finset ℕ) : Nat.Coprime (coblockOf M I) (blockOf M I) := by
  unfold coblockOf blockOf
  apply Nat.Coprime.prod_left
  intro a ha
  apply Nat.Coprime.prod_right
  intro b hb
  rw [mem_filter] at ha hb
  have hab : a ≠ b := fun h => ha.2 (h ▸ hb.2)
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors ha.1)
    (Nat.prime_of_mem_primeFactors hb.1) hab

lemma blockOf_pos (M : ℕ) (I : Finset ℕ) : 0 < blockOf M I :=
  Finset.prod_pos (fun ℓ hℓ => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1).pos _)

lemma coblockOf_pos (M : ℕ) (I : Finset ℕ) : 0 < coblockOf M I :=
  Finset.prod_pos (fun ℓ hℓ => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1).pos _)

lemma blockOf_dvd (d M : ℕ) (hM : M ≠ 0) (hd : d ∣ M) (I : Finset ℕ) : blockOf d I ∣ blockOf M I := by
  have hd0 : d ≠ 0 := fun h => hM (by rw [h] at hd; exact Nat.eq_zero_of_zero_dvd hd)
  unfold blockOf
  have hsub : d.primeFactors.filter (· ∈ I) ⊆ M.primeFactors.filter (· ∈ I) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono hd hM)
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun ℓ => ℓ ^ d.factorization ℓ) hsub).trans ?_
  apply Finset.prod_dvd_prod_of_dvd
  intro ℓ _
  exact pow_dvd_pow ℓ ((Nat.factorization_le_iff_dvd hd0 hM).2 hd ℓ)

lemma coblockOf_dvd (d M : ℕ) (hM : M ≠ 0) (hd : d ∣ M) (I : Finset ℕ) : coblockOf d I ∣ coblockOf M I := by
  have hd0 : d ≠ 0 := fun h => hM (by rw [h] at hd; exact Nat.eq_zero_of_zero_dvd hd)
  unfold coblockOf
  have hsub : d.primeFactors.filter (· ∉ I) ⊆ M.primeFactors.filter (· ∉ I) :=
    Finset.filter_subset_filter _ (Nat.primeFactors_mono hd hM)
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun ℓ => ℓ ^ d.factorization ℓ) hsub).trans ?_
  apply Finset.prod_dvd_prod_of_dvd
  intro ℓ _
  exact pow_dvd_pow ℓ ((Nat.factorization_le_iff_dvd hd0 hM).2 hd ℓ)

/-- A divisor of `M` with no prime factor in `I` divides the coblock. -/
lemma dvd_coblock_of_disjoint (d M : ℕ) (hM : M ≠ 0) (hd : d ∣ M) (I : Finset ℕ)
    (hI : ∀ ℓ ∈ I, ¬ ℓ ∣ d) : d ∣ coblockOf M I := by
  have hd0 : d ≠ 0 := fun h => hM (by rw [h] at hd; exact Nat.eq_zero_of_zero_dvd hd)
  have h1 : blockOf d I = 1 := by
    unfold blockOf
    rw [Finset.filter_false_of_mem]
    · simp
    · intro ℓ hℓ hI'
      exact hI ℓ hI' (Nat.dvd_of_mem_primeFactors hℓ)
  have h2 := coblock_mul_block d hd0 I
  rw [h1, mul_one] at h2
  rw [← h2]
  exact coblockOf_dvd d M hM hd I

/-- The `Y`-rough part is the block of the large primes. -/
lemma roughPart_eq_blockOf (Y : ℝ) (d : ℕ) :
    roughPart Y d = blockOf d (d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ))) := by
  unfold roughPart blockOf
  congr 1
  ext ℓ
  simp only [mem_filter]
  tauto

end E3
