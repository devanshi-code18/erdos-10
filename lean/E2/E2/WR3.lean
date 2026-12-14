import E2.WR2

/-!
# Proposition 6.16(i), part 3: the weighted count of good primes

Under `GRHchar2`, for `μ ≥ 0` supported on the units of `ZMod (2^K)` with `Σ μ = 1`, `2^K ≤ n < 2^{K+m}`:
`φ Σ_{p ≤ n prime, wt(⌊(n−p)/2^K⌋) ≤ θm} μ(p) log p ≥ n − A(μ)(C√n log² n + NP(n)) − φ log n · #heavy`,
with `NP(n) = (⌊√n⌋+1)(log₂ n + 1) log n` (`good_sum_lower`). Kernel proofs.
-/

open Finset ArithmeticFunction

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

/-- The bound for the non-prime part of `Λ`. -/
noncomputable def NPb (n : ℕ) : ℝ := ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℕ) * Real.log n

theorem mu_le_A {K : ℕ} (hK : 1 ≤ K) (μ : ZMod (2 ^ K) → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsupp : ∀ a, ¬ IsUnit a → μ a = 0) (a : ZMod (2 ^ K)) :
    μ a ≤ Amass μ / ((2 ^ K).totient : ℝ) := by
  have hφ : (0 : ℝ) < (2 ^ K).totient := by exact_mod_cast Nat.totient_pos.mpr (by positivity)
  rw [le_div_iff₀ hφ]
  by_cases hu : IsUnit a
  · rw [mul_comm]; exact linf_floor μ a hu
  · rw [hsupp a hu, zero_mul]; unfold Amass; positivity

theorem good_sum_lower (hG : GRHchar2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ (μ : ZMod (2 ^ K) → ℝ),
    (∀ a, 0 ≤ μ a) → (∀ a, ¬ IsUnit a → μ a = 0) → ∑ a, μ a = 1 →
    ∀ (n m : ℕ), 2 ^ K ≤ n → n < 2 ^ (K + m) → ∀ θ : ℝ,
      (n : ℝ) - Amass μ * (C * √n * Real.log n ^ 2 + NPb n) -
          ((2 ^ K).totient : ℝ) * Real.log n * ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card ≤
        ((2 ^ K).totient : ℝ) * ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ ¬ θ * m < (wt ((n - p) / 2 ^ K) : ℝ)),
          μ (p : ZMod (2 ^ K)) * Real.log p := by
  obtain ⟨C, hC0, hC⟩ := wsum_grh hG
  refine ⟨C, hC0, fun K hK μ hμ hsupp hμ1 n m hKn hnm θ => ?_⟩
  set φ : ℝ := ((2 ^ K).totient : ℝ) with hφdef
  have hφ : 0 < φ := by
    rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr (by positivity : 0 < 2 ^ K)
  have hA0 : 0 ≤ Amass μ := by unfold Amass; positivity
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- GRH
  have hW := hC K hK μ hsupp n hKn
  rw [hμ1, one_mul] at hW
  have hW' : (n : ℝ) - Amass μ * (C * √n * Real.log n ^ 2) ≤ φ * wsum μ n := by
    have := (abs_le.mp hW).1; linarith
  -- split the weighted sum
  set R := range (n + 1)
  set heavy : ℕ → Prop := fun p => θ * m < (wt ((n - p) / 2 ^ K) : ℝ)
  have hsplit : wsum μ n = ∑ p ∈ R.filter (fun p => p.Prime ∧ ¬ heavy p), μ (p : ZMod (2 ^ K)) * Real.log p +
      ∑ p ∈ R.filter (fun p => p.Prime ∧ heavy p), μ (p : ZMod (2 ^ K)) * Real.log p +
      ∑ p ∈ R.filter (fun p => ¬ p.Prime), (vonMangoldt p : ℝ) * μ (p : ZMod (2 ^ K)) := by
    unfold wsum
    rw [← Finset.sum_filter_add_sum_filter_not R (fun p => p.Prime)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (R.filter (fun p => p.Prime)) heavy, Finset.filter_filter,
      Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro p hp
      rw [vonMangoldt_apply_prime (mem_filter.mp hp).2.1]; ring
    · apply Finset.sum_congr rfl; intro p hp
      rw [vonMangoldt_apply_prime (mem_filter.mp hp).2.1]; ring
  -- the non-prime part
  have hnp : ∑ p ∈ R.filter (fun p => ¬ p.Prime), (vonMangoldt p : ℝ) * μ (p : ZMod (2 ^ K)) ≤
      NPb n * (Amass μ / φ) := by
    calc ∑ p ∈ R.filter (fun p => ¬ p.Prime), (vonMangoldt p : ℝ) * μ (p : ZMod (2 ^ K))
        ≤ ∑ p ∈ R.filter (fun p => ¬ p.Prime), (vonMangoldt p : ℝ) * (Amass μ / φ) := by
          apply Finset.sum_le_sum; intro p _
          exact mul_le_mul_of_nonneg_left (mu_le_A hK μ hμ hsupp _) vonMangoldt_nonneg
      _ = (∑ p ∈ R.filter (fun p => ¬ p.Prime), (vonMangoldt p : ℝ)) * (Amass μ / φ) := by rw [Finset.sum_mul]
      _ ≤ NPb n * (Amass μ / φ) := mul_le_mul_of_nonneg_right (nonprime_mass n) (by positivity)
  -- the heavy part
  have hhv : ∑ p ∈ R.filter (fun p => p.Prime ∧ heavy p), μ (p : ZMod (2 ^ K)) * Real.log p ≤
      Real.log n * ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card := by
    calc ∑ p ∈ R.filter (fun p => p.Prime ∧ heavy p), μ (p : ZMod (2 ^ K)) * Real.log p
        ≤ ∑ p ∈ R.filter (fun p => p.Prime ∧ heavy p), μ (p : ZMod (2 ^ K)) * Real.log n := by
          apply Finset.sum_le_sum; intro p hp
          simp only [R, mem_filter, mem_range] at hp
          apply mul_le_mul_of_nonneg_left _ (hμ _)
          exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
      _ ≤ ∑ p ∈ R.filter heavy, μ (p : ZMod (2 ^ K)) * Real.log n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
          · intro p _ _; exact mul_nonneg (hμ _) hlogn
      _ = Real.log n * ∑ p ∈ R.filter heavy, μ (p : ZMod (2 ^ K)) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ Real.log n * (((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card * ∑ a, μ a) :=
          mul_le_mul_of_nonneg_left (heavy_weight μ hμ n m hnm θ) hlogn
      _ = Real.log n * ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card := by rw [hμ1, mul_one]
  rw [hsplit] at hW'
  have e : φ * (NPb n * (Amass μ / φ)) = Amass μ * NPb n := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hnp hφ.le
  have h2 := mul_le_mul_of_nonneg_left hhv hφ.le
  rw [e] at h1
  nlinarith

end Erdos10.E2.WG
