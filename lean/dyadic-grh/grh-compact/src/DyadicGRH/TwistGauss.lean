import Mathlib

/-!
# Gauss sums mod `q`: the character expansion of `e(u/q)`, Parseval, Cauchy–Schwarz

For `q ≥ 1`, `ψ = ZMod.stdAddChar` (`ψ(a) = e(a/q)`) and `τ(χ) = gaussSum χ ψ`:
* `orth_unit`, `orth_nonunit`: `Σ_χ χ⁻¹(b) χ(a) = φ(q)·[b = a]` for a unit `b`, and `0` otherwise.
* `expand_unit`: `ψ(u) = φ(q)⁻¹ Σ_χ χ⁻¹(u) τ(χ)` for a unit `u`.
* `parseval`: `Σ_χ ‖τ(χ)‖² = φ(q)²` (no primitivity needed).
* `sum_norm_gaussSum_le`: `Σ_χ ‖τ(χ)‖ ≤ φ(q)·√φ(q)`.
-/

namespace DyadicGRH.TwistG

noncomputable section

open Finset

variable {q : ℕ} [NeZero q]

lemma inv_apply_unit (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    χ⁻¹ b = χ b⁻¹ := by
  rw [MulChar.inv_apply_eq_inv']
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hb b).2 rfl, map_one]

lemma orth_unit {b : ZMod q} (hb : IsUnit b) (a : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ a = if b = a then (q.totient : ℂ) else 0 := by
  simp only [inv_apply_unit _ hb]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a

lemma orth_nonunit {b : ZMod q} (hb : ¬ IsUnit b) (a : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ a = 0 :=
  sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hb, zero_mul]

lemma totient_ne_zero_complex : (q.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'

/-- `e(u/q) = φ(q)⁻¹ Σ_χ χ⁻¹(u) τ(χ)` for a unit `u`. -/
lemma expand_unit {u : ZMod q} (hu : IsUnit u) :
    (ZMod.stdAddChar u : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ u * gaussSum χ ZMod.stdAddChar := by
  rw [eq_inv_mul_iff_mul_eq₀ totient_ne_zero_complex]
  unfold gaussSum
  simp_rw [mul_sum]
  rw [sum_comm]
  have h : ∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ⁻¹ u * (χ a * ZMod.stdAddChar a) =
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ u * χ a) * ZMod.stdAddChar a := by
    intro a; rw [sum_mul]; apply sum_congr rfl; intro χ _; ring
  simp_rw [h, orth_unit hu, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

lemma stdAddChar_mul_star (a : ZMod q) :
    (ZMod.stdAddChar a : ℂ) * star (ZMod.stdAddChar a : ℂ) = 1 := by
  rw [ZMod.stdAddChar_apply, RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
  simp

/-- **Parseval** for Gauss sums: `Σ_χ ‖τ(χ)‖² = φ(q)²`. -/
lemma parseval :
    ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q.totient : ℝ) ^ 2 := by
  classical
  have hstar : ∀ χ : DirichletCharacter ℂ q, star (gaussSum χ ZMod.stdAddChar) =
      ∑ b, χ⁻¹ b * star (ZMod.stdAddChar b : ℂ) := by
    intro χ; unfold gaussSum; rw [star_sum]; apply sum_congr rfl; intro b _
    rw [star_mul', MulChar.star_apply']
  have hC : ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ ZMod.stdAddChar * star (gaussSum χ ZMod.stdAddChar) = (q.totient : ℂ) ^ 2 := by
    simp_rw [hstar]
    unfold gaussSum
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    have step : ∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ b : ZMod q,
        χ a * ZMod.stdAddChar a * (χ⁻¹ b * star (ZMod.stdAddChar b : ℂ)) =
        if IsUnit a then (q.totient : ℂ) else 0 := by
      intro a
      rw [sum_comm]
      have : ∀ b : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          χ a * ZMod.stdAddChar a * (χ⁻¹ b * star (ZMod.stdAddChar b : ℂ)) =
          (ZMod.stdAddChar a * star (ZMod.stdAddChar b : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ a := by
        intro b; rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
      simp_rw [this]
      by_cases ha : IsUnit a
      · rw [if_pos ha, sum_eq_single a]
        · rw [orth_unit ha, if_pos rfl, stdAddChar_mul_star, one_mul]
        · intro b _ hba
          by_cases hb : IsUnit b
          · rw [orth_unit hb, if_neg hba, mul_zero]
          · rw [orth_nonunit hb, mul_zero]
        · intro h; exact absurd (mem_univ a) h
      · rw [if_neg ha]
        apply sum_eq_zero
        intro b _
        by_cases hb : IsUnit b
        · rw [orth_unit hb, if_neg (fun h => ha (by rw [← h]; exact hb)), mul_zero]
        · rw [orth_nonunit hb, mul_zero]
    simp_rw [step]
    have hcount : ∑ a : ZMod q, (if IsUnit a then (q.totient : ℂ) else 0) =
        (q.totient : ℂ) * ∑ a : ZMod q, (1 : MulChar (ZMod q) ℂ) a := by
      rw [mul_sum]; apply sum_congr rfl; intro a _
      by_cases ha : IsUnit a
      · rw [if_pos ha, MulChar.one_apply ha, mul_one]
      · rw [if_neg ha, MulChar.map_nonunit _ ha, mul_zero]
    rw [hcount, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    ring
  have hR : ((∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) =
      ((q.totient : ℝ) ^ 2 : ℝ) := by
    push_cast
    rw [← hC]
    apply sum_congr rfl
    intro χ _
    rw [RCLike.star_def, Complex.mul_conj']
  exact_mod_cast hR

lemma card_dirichletCharacter :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

/-- **Cauchy–Schwarz**: `Σ_χ ‖τ(χ)‖ ≤ φ(q)·√φ(q)`. -/
lemma sum_norm_gaussSum_le :
    ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun _ => (1 : ℝ)) (fun χ => ‖gaussSum χ ZMod.stdAddChar‖)
  simp only [one_mul, one_pow, sum_const, card_dirichletCharacter, nsmul_eq_mul, mul_one] at hcs
  rw [parseval] at hcs
  have h0 : 0 ≤ ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  have hφ : (0 : ℝ) ≤ q.totient := Nat.cast_nonneg _
  have hs : Real.sqrt q.totient * Real.sqrt q.totient = q.totient := Real.mul_self_sqrt hφ
  have h1 : 0 ≤ (q.totient : ℝ) * Real.sqrt q.totient := by positivity
  rw [← pow_le_pow_iff_left₀ h0 h1 (two_ne_zero)]
  calc (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ZMod.stdAddChar‖) ^ 2 ≤ (q.totient : ℝ) * (q.totient : ℝ) ^ 2 := hcs
    _ = ((q.totient : ℝ) * Real.sqrt q.totient) ^ 2 := by
      rw [mul_pow, sq (Real.sqrt _), hs]; ring

end

end DyadicGRH.TwistG
