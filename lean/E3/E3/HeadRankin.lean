import E3.HeadNPE1

/-!
# Rankin's bound for sums over `Y`-smooth integers (finite form)

`∑_{s ∈ S} s^θ ≤ ∏_{ℓ ≤ Y prime} (1 - ℓ^θ)⁻¹` for `θ < 0` and a finite set `S` of positive integers
all of whose prime factors are at most `Y`.
-/

namespace E3

open Finset Real

lemma smooth_eq_prod (Y s : ℕ) (hs : 0 < s) (hY : ∀ ℓ ∈ s.primeFactors, ℓ ≤ Y) :
    s = ∏ ℓ ∈ (Finset.range (Y + 1)).filter Nat.Prime, ℓ ^ s.factorization ℓ := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hs.ne']
  apply Finset.prod_subset
  · intro ℓ hℓ
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (hY ℓ hℓ), Nat.prime_of_mem_primeFactors hℓ⟩
  · intro ℓ _ hℓ
    rw [Nat.factorization_eq_zero_of_not_dvd, pow_zero]
    intro hdvd
    apply hℓ
    simp only [mem_filter, mem_range] at *
    exact Nat.mem_primeFactors.2 ⟨by simp_all, hdvd, hs.ne'⟩

lemma factorization_le_self (s ℓ : ℕ) (hs : 0 < s) : s.factorization ℓ ≤ s := by
  by_cases hℓ : ℓ.Prime
  · have h1 : ℓ ^ s.factorization ℓ ∣ s := Nat.ordProj_dvd s ℓ
    have h2 := Nat.le_of_dvd hs h1
    have h3 : s.factorization ℓ < 2 ^ s.factorization ℓ := Nat.lt_two_pow_self
    have h4 : 2 ^ s.factorization ℓ ≤ ℓ ^ s.factorization ℓ := Nat.pow_le_pow_left hℓ.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime s hℓ]; omega

theorem smooth_sum_le (Y : ℕ) (θ : ℝ) (hθ : θ < 0) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ ∀ ℓ ∈ s.primeFactors, ℓ ≤ Y) :
    ∑ s ∈ S, (s : ℝ) ^ θ ≤ ∏ ℓ ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 - (ℓ : ℝ) ^ θ)⁻¹ := by
  classical
  set Pr := (Finset.range (Y + 1)).filter Nat.Prime with hPr
  set N := S.sup id with hN
  set a : ℕ → ℝ := fun ℓ => (ℓ : ℝ) ^ θ with ha
  have ha01 : ∀ ℓ ∈ Pr, 0 < a ℓ ∧ a ℓ < 1 := by
    intro ℓ hℓ
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (mem_filter.1 hℓ).2.two_le
    exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hθ⟩
  -- s^θ = ∏ a_ℓ^{v_ℓ(s)}
  have hsθ : ∀ s ∈ S, (s : ℝ) ^ θ = ∏ ℓ ∈ Pr, a ℓ ^ s.factorization ℓ := by
    intro s hs
    have h1 := smooth_eq_prod Y s (hS s hs).1 (hS s hs).2
    rw [← hPr] at h1
    conv_lhs => rw [h1]
    push_cast
    rw [prod_rpow_nonneg _ _ (fun ℓ _ => by positivity)]
    refine prod_congr rfl (fun ℓ _ => ?_)
    rw [ha]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  -- reindex over the subtype
  set ι := {ℓ // ℓ ∈ Pr}
  set F : (ι → ℕ) → ℝ := fun e => ∏ i : ι, a i ^ e i with hF
  set v : ℕ → (ι → ℕ) := fun s i => s.factorization i with hv
  have hsθ' : ∀ s ∈ S, (s : ℝ) ^ θ = F (v s) := by
    intro s hs
    rw [hsθ s hs, hF, hv]; simp only
    rw [← Finset.prod_coe_sort Pr]
  have hvinj : Set.InjOn v S := by
    intro s hs s' hs' h
    have h1 := smooth_eq_prod Y s (hS s hs).1 (hS s hs).2
    have h2 := smooth_eq_prod Y s' (hS s' hs').1 (hS s' hs').2
    rw [h1, h2]
    rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (s := (Finset.range (Y + 1)).filter Nat.Prime)]
    refine prod_congr rfl (fun i _ => ?_)
    exact congrArg (fun e => (i : ℕ) ^ e) (congrFun h i)
  have hvmem : ∀ s ∈ S, v s ∈ Fintype.piFinset (fun _ : ι => Finset.range (N + 1)) := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range, Nat.lt_succ_iff]
    exact le_trans (factorization_le_self s i (hS s hs).1) (Finset.le_sup (f := id) hs)
  have hF0 : ∀ e, 0 ≤ F e := fun e => Finset.prod_nonneg (fun i _ => pow_nonneg (ha01 i i.2).1.le _)
  calc ∑ s ∈ S, (s : ℝ) ^ θ = ∑ s ∈ S, F (v s) := sum_congr rfl hsθ'
    _ = ∑ e ∈ S.image v, F e := (Finset.sum_image hvinj).symm
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : ι => Finset.range (N + 1)), F e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
          exact hvmem s hs
        · intro e _ _; exact hF0 e
    _ = ∏ i : ι, ∑ k ∈ Finset.range (N + 1), a i ^ k := by
        rw [Finset.prod_univ_sum]
    _ ≤ ∏ i : ι, (1 - a i)⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg (fun k _ => pow_nonneg (ha01 i i.2).1.le _)
        · intro i _
          obtain ⟨h0, h1⟩ := ha01 i i.2
          rw [geom_sum_eq h1.ne (N + 1)]
          have hpos : 0 < 1 - a i := by linarith
          rw [div_le_iff_of_neg (by linarith)]
          have : 0 ≤ a i ^ (N + 1) := pow_nonneg h0.le _
          have e : (1 - a i)⁻¹ * (a i - 1) = -1 := by field_simp; ring
          linarith
    _ = ∏ ℓ ∈ Pr, (1 - (ℓ : ℝ) ^ θ)⁻¹ := by
        rw [← Finset.prod_coe_sort Pr]

end E3
