import E2.WGC3

/-!
# Proposition 6.16(i), part 1: the weighted GRH sum

`GRHchar2` and `psiChi` are copied verbatim from E5 (`E5/CylGen.lean`, named input: GRH for the
Dirichlet `L`-functions modulo `2^K`, character form; discharged by the dyadic bridge in
`lean/dyadic-grh`). For `μ ≥ 0` supported on the units of `ZMod (2^K)`:
`φ(2^K) Σ_{m ≤ x} Λ(m) μ(m) = Σ_χ μ̂(χ) ψ(x, χ)` (`wsum_chars`), hence under `GRHchar2`
`|φ Σ_{m≤x} Λ(m) μ(m) − (Σ μ) x| ≤ A(μ) C √x log² x` (`wsum_grh`). The non-prime part of `Λ` up to
`x` is at most `(√x + 1)(log₂ x + 1) log x` (`nonprime_mass`). Kernel proofs.
-/

open Finset ArithmeticFunction

namespace Erdos10.E2.WG

/-- `ψ(x, χ) = Σ_{n ≤ x} Λ(n) χ(n)` (verbatim from E5). -/
noncomputable def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ range (x + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- **Named input (GRH for the Dirichlet `L`-functions modulo `2^K`, character form)**, verbatim from
E5 (`E5.Cyl.GRHchar2`): `|ψ(x, χ) − δ_χ x| ≤ C x^{1/2} log² x` uniformly in `2^K ≤ x`. -/
def GRHchar2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ χ : DirichletCharacter ℂ (2 ^ K), ∀ x : ℕ, 2 ^ K ≤ x →
    ‖psiChi χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ C * √x * Real.log x ^ 2

variable {K : ℕ}

/-- The weighted prime-power sum. -/
noncomputable def wsum (μ : ZMod (2 ^ K) → ℝ) (x : ℕ) : ℝ :=
  ∑ m ∈ range (x + 1), (vonMangoldt m : ℝ) * μ (m : ZMod (2 ^ K))

theorem wsum_chars (μ : ZMod (2 ^ K) → ℝ) (hsupp : ∀ a, ¬ IsUnit a → μ a = 0) (x : ℕ) :
    ((2 ^ K).totient : ℂ) * (wsum μ x : ℂ) =
      ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun a => (μ a : ℂ)) χ * psiChi χ x := by
  unfold wsum psiChi
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  have h := inversion (fun a => (μ a : ℂ)) (m : ZMod (2 ^ K))
  have e : ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun a => (μ a : ℂ)) χ * ((vonMangoldt m : ℂ) * χ (m : ZMod (2 ^ K))) =
      (vonMangoldt m : ℂ) * ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun a => (μ a : ℂ)) χ * χ (m : ZMod (2 ^ K)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; ring
  rw [e, h]
  split_ifs with hu
  · ring
  · rw [hsupp _ hu]; simp

theorem fhat_one (μ : ZMod (2 ^ K) → ℝ) (hsupp : ∀ a, ¬ IsUnit a → μ a = 0) :
    fhat (fun a => (μ a : ℂ)) (1 : DirichletCharacter ℂ (2 ^ K)) = ((∑ a, μ a : ℝ) : ℂ) := by
  unfold fhat; push_cast
  apply Finset.sum_congr rfl; intro a _
  by_cases hu : IsUnit a
  · rw [MulChar.one_apply hu, map_one, mul_one]
  · rw [hsupp a hu]; simp

/-- **The weighted GRH sum.** -/
theorem wsum_grh (hG : GRHchar2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ (μ : ZMod (2 ^ K) → ℝ),
    (∀ a, ¬ IsUnit a → μ a = 0) → ∀ x : ℕ, 2 ^ K ≤ x →
      |((2 ^ K).totient : ℝ) * wsum μ x - (∑ a, μ a) * x| ≤ Amass μ * (C * √x * Real.log x ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hG
  refine ⟨C, hC0, fun K hK μ hsupp x hx => ?_⟩
  have key : (((2 ^ K).totient : ℝ) * wsum μ x - (∑ a, μ a) * x : ℝ) =
      (∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun a => (μ a : ℂ)) χ *
        (psiChi χ x - (if χ = 1 then (x : ℂ) else 0)) : ℂ) := by
    push_cast
    rw [wsum_chars μ hsupp x]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [fhat_one μ hsupp]; push_cast; ring
  have : |((2 ^ K).totient : ℝ) * wsum μ x - (∑ a, μ a) * x| =
      ‖(∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun a => (μ a : ℂ)) χ *
        (psiChi χ x - (if χ = 1 then (x : ℂ) else 0)) : ℂ)‖ := by
    rw [← key, Complex.norm_real, Real.norm_eq_abs]
  rw [this]
  refine (norm_sum_le _ _).trans ?_
  unfold Amass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro χ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC K hK χ x hx) (norm_nonneg _)

/-- The non-prime part of `Λ`. -/
theorem nonprime_mass (x : ℕ) :
    ∑ m ∈ (range (x + 1)).filter (fun m => ¬ m.Prime), (vonMangoldt m : ℝ) ≤
      ((Nat.sqrt x + 1) * (Nat.log 2 x + 1) : ℕ) * Real.log x := by
  set S := (range (x + 1)).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hsplit : ∑ m ∈ (range (x + 1)).filter (fun m => ¬ m.Prime), (vonMangoldt m : ℝ) =
      ∑ m ∈ S, (vonMangoldt m : ℝ) := by
    rw [show S = ((range (x + 1)).filter (fun m => ¬ m.Prime)).filter IsPrimePow by
      ext m; simp [S, and_assoc]]
    refine (Finset.sum_filter_of_ne (fun m _ hm => ?_)).symm
    by_contra hp
    exact hm (by rw [vonMangoldt_apply, if_neg hp])
  rw [hsplit]
  have hS : S ⊆ ((range (Nat.sqrt x + 1)) ×ˢ (range (Nat.log 2 x + 1))).image (fun pk => pk.1 ^ pk.2) := by
    intro m hm
    simp only [S, mem_filter, mem_range] at hm
    obtain ⟨hmx, hnp, hpp⟩ := hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra h; have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    simp only [mem_image, mem_product, mem_range, Prod.exists]
    refine ⟨p, k, ⟨?_, ?_⟩, rfl⟩
    · apply Nat.lt_succ_of_le; rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ x := by omega
    · apply Nat.lt_succ_of_le; apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ x := by omega
  have hcard : S.card ≤ (Nat.sqrt x + 1) * (Nat.log 2 x + 1) := by
    refine (Finset.card_le_card hS).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  calc ∑ m ∈ S, (vonMangoldt m : ℝ) ≤ ∑ _m ∈ S, Real.log x := by
        apply Finset.sum_le_sum; intro m hm
        simp only [S, mem_filter, mem_range] at hm
        refine vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg x
        · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast (by omega : m ≤ x))
    _ = S.card * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt x + 1) * (Nat.log 2 x + 1) : ℕ) * Real.log x := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · subst h0; simp
        · exact Real.log_nonneg (by exact_mod_cast hpos)

end Erdos10.E2.WG
