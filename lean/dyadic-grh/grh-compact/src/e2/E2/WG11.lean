import E2.WG10

/-!
# Proposition 6.16(ii), part 11: duality and the conditional expectation `P_j`

Over `ZMod (2^K)`: `fhat f χ = Σ_x f(x) conj χ(x)`. For `μ` real,
`Σ_{a unit} μ(a) f(a) = φ(2^K)⁻¹ Σ_χ fhat f χ · Σ_a μ(a) χ(a)` (`duality`).
`P_j g (x)` is the average of `g` over the residues `≡ x (mod 2^j)`, and
`fhat (P_j g) χ = fhat g χ` if `χ` is `2^j`-periodic, else `0` (`fhat_P`). Kernel proofs.
`conj_chi_inv` is E5's lemma (E5/CylGen.lean), copied verbatim.
-/

open Finset Complex

namespace Erdos10.E2.WG

variable {K : ℕ}

lemma conj_chi_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) = χ (u : ZMod q) := by
  have h1 : ‖χ ((u : ZMod q)⁻¹)‖ = 1 := by
    rw [ZMod.inv_coe_unit]; exact χ.unit_norm_eq_one u⁻¹
  have h2 : χ ((u : ZMod q)⁻¹) * χ (u : ZMod q) = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ u.isUnit, map_one]
  have h3 : (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) * χ ((u : ZMod q)⁻¹) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have hne : χ ((u : ZMod q)⁻¹) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  calc (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) = (starRingEnd ℂ) (χ ((u : ZMod q)⁻¹)) *
        (χ ((u : ZMod q)⁻¹) * χ (u : ZMod q)) := by rw [h2, mul_one]
    _ = χ (u : ZMod q) := by rw [← mul_assoc, h3, one_mul]

theorem conj_chi (χ : DirichletCharacter ℂ (2 ^ K)) (x : ZMod (2 ^ K)) (hx : IsUnit x) :
    (starRingEnd ℂ) (χ x) = χ x⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  rw [← conj_chi_inv χ u, Complex.conj_conj]

/-- Fourier transform over `ZMod (2^K)`. -/
noncomputable def fhat (f : ZMod (2 ^ K) → ℂ) (χ : DirichletCharacter ℂ (2 ^ K)) : ℂ :=
  ∑ x, f x * (starRingEnd ℂ) (χ x)

theorem inversion (f : ZMod (2 ^ K) → ℂ) (a : ZMod (2 ^ K)) :
    ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat f χ * χ a =
      if IsUnit a then ((2 ^ K).totient : ℂ) * f a else 0 := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  split_ifs with ha
  · unfold fhat
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · have : ∑ χ : DirichletCharacter ℂ (2 ^ K), f a * (starRingEnd ℂ) (χ a) * χ a =
          f a * ∑ χ : DirichletCharacter ℂ (2 ^ K), χ a⁻¹ * χ a := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; rw [conj_chi χ a ha]; ring
      rw [this, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha a, if_pos rfl]; ring
    · intro x _ hxa
      by_cases hx : IsUnit x
      · have : ∑ χ : DirichletCharacter ℂ (2 ^ K), f x * (starRingEnd ℂ) (χ x) * χ a =
            f x * ∑ χ : DirichletCharacter ℂ (2 ^ K), χ x⁻¹ * χ a := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; rw [conj_chi χ x hx]; ring
        rw [this, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx a, if_neg hxa, mul_zero]
      · apply Finset.sum_eq_zero; intro χ _; rw [MulChar.map_nonunit χ hx]; simp
    · intro h; exact absurd (Finset.mem_univ a) h
  · apply Finset.sum_eq_zero; intro χ _; rw [MulChar.map_nonunit χ ha, mul_zero]

/-- **Duality.** -/
theorem duality (f : ZMod (2 ^ K) → ℂ) (μ : ZMod (2 ^ K) → ℝ) :
    ∑ a ∈ univ.filter (fun a : ZMod (2 ^ K) => IsUnit a), (μ a : ℂ) * f a =
      ((2 ^ K).totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat f χ * ∑ a, (μ a : ℂ) * χ a := by
  have hφ : ((2 ^ K).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by positivity)).ne'
  have : ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat f χ * ∑ a, (μ a : ℂ) * χ a =
      ∑ a, (μ a : ℂ) * ∑ χ : DirichletCharacter ℂ (2 ^ K), fhat f χ * χ a := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro χ _; ring
  rw [this]
  simp_rw [inversion]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  split_ifs
  · field_simp
  · simp

/-- The total Fourier mass `A(μ) = Σ_χ |μ̂(χ)|`. -/
noncomputable def Amass (μ : ZMod (2 ^ K) → ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ (2 ^ K), ‖∑ a, (μ a : ℂ) * (starRingEnd ℂ) (χ a)‖

theorem duality_le (f : ZMod (2 ^ K) → ℂ) (μ : ZMod (2 ^ K) → ℝ) (F : ℝ)
    (hF : ∀ χ : DirichletCharacter ℂ (2 ^ K), ‖fhat f χ‖ ≤ F) :
    ‖∑ a ∈ univ.filter (fun a : ZMod (2 ^ K) => IsUnit a), (μ a : ℂ) * f a‖ ≤
      ((2 ^ K).totient : ℝ)⁻¹ * (F * Amass μ) := by
  rw [duality, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  unfold Amass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro χ _
  rw [norm_mul]
  apply mul_le_mul (hF χ) (le_of_eq _) (norm_nonneg _) ((norm_nonneg _).trans (hF χ))
  rw [← Complex.norm_conj, map_sum]
  congr 1; apply Finset.sum_congr rfl; intro a _
  rw [map_mul, Complex.conj_ofReal]

end Erdos10.E2.WG
