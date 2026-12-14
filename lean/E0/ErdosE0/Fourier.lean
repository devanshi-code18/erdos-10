import ErdosE0.Defs

/-!
# Finite Fourier analysis on `ZMod p` for sums of elements of cosets of a subgroup

For a subgroup `H ≤ (ZMod p)ˣ` of size `d`, multipliers `x : Fin K → ZMod p` and a target `c`,
`cnt H x c` is the number of `h ∈ H^K` with `∑ x_i h_i = c`; so `cnt H x c / d^K` is
`Pr(X_1 + ⋯ + X_K = c)` for independent `X_i` uniform on the cosets `x_i H`.

* `cnt_fourier`: `cnt = p⁻¹ ∑_t e(-tc/p) ∏_i ∑_{h ∈ H} e(t x_i h / p)`.
* `prob_le_fourier`: `Pr ≤ 1/p + p⁻¹ ∑_{t ≠ 0} ∏_i |μ̂(t x_i)|`, `μ̂(s) = d⁻¹ ∑_{h ∈ H} e(sh/p)`.
* `prob_le_moment`: for unit multipliers, `Pr ≤ 1/p + p⁻¹ ∑_{t ≠ 0} |μ̂(t)|^K` (AM–GM and the
  bijection `t ↦ x_i t`), the reduction step of the paper's proof of Lemma 9.1.
-/

namespace Erdos10.E0

open Finset

variable {p : ℕ} [NeZero p]

/-- `#{h ∈ H^K : ∑ x_i h_i = c}`. -/
noncomputable def cnt (H : Subgroup (ZMod p)ˣ) {K : ℕ} (x : Fin K → ZMod p) (c : ZMod p) : ℕ :=
  ((Fintype.piFinset fun _ : Fin K => subFinset H).filter
    (fun h => ∑ i, x i * ((h i : (ZMod p)ˣ) : ZMod p) = c)).card

/-- Normalized Fourier coefficient `μ̂_H(s) = |H|⁻¹ ∑_{h ∈ H} e(sh/p)` (as a real absolute value). -/
noncomputable def muHat (H : Subgroup (ZMod p)ˣ) (s : ZMod p) : ℝ :=
  ‖expSum H s‖ / (Nat.card H : ℝ)

theorem card_subFinset (H : Subgroup (ZMod p)ˣ) : (subFinset H).card = Nat.card H := by
  classical
  rw [show Nat.card H = Nat.card (H : Set (ZMod p)ˣ) from rfl, Nat.card_eq_card_toFinset]
  congr 1
  ext x
  simp [subFinset]

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

theorem nat_card_pos (H : Subgroup (ZMod p)ˣ) : 0 < Nat.card H := Nat.card_pos

theorem indicator_eq_fourier (b : ZMod p) :
    (if b = 0 then (1 : ℂ) else 0) = (p : ℂ)⁻¹ * ∑ t : ZMod p, ZMod.stdAddChar (t * b) := by
  classical
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) b
    (ZMod.isPrimitive_stdAddChar p)
  rw [h, ZMod.card]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  split_ifs <;> simp [hp]

theorem cnt_fourier (H : Subgroup (ZMod p)ˣ) {K : ℕ} (x : Fin K → ZMod p) (c : ZMod p) :
    (cnt H x c : ℂ) = (p : ℂ)⁻¹ * ∑ t : ZMod p, ZMod.stdAddChar (-(t * c)) *
      ∏ i, expSum H (t * x i) := by
  classical
  unfold cnt
  rw [Finset.card_filter, Nat.cast_sum]
  have step1 : ∀ h : Fin K → (ZMod p)ˣ,
      (((if ∑ i, x i * ((h i : (ZMod p)ˣ) : ZMod p) = c then 1 else 0 : ℕ)) : ℂ) =
        (p : ℂ)⁻¹ * ∑ t : ZMod p,
          ZMod.stdAddChar (-(t * c)) * ∏ i, ZMod.stdAddChar (t * x i * (h i : ZMod p)) := by
    intro h
    have e1 := indicator_eq_fourier (p := p) (∑ i, x i * ((h i : (ZMod p)ˣ) : ZMod p) - c)
    simp only [sub_eq_zero] at e1
    push_cast
    rw [e1]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← char_sum, ← AddChar.map_add_eq_mul]
    congr 1
    rw [mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  simp_rw [step1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold expSum
  rw [Finset.prod_univ_sum]

theorem expSum_zero (H : Subgroup (ZMod p)ˣ) : expSum H 0 = (Nat.card H : ℂ) := by
  unfold expSum
  simp [card_subFinset]

theorem norm_expSum_le (H : Subgroup (ZMod p)ˣ) (s : ZMod p) :
    ‖expSum H s‖ ≤ Nat.card H := by
  unfold expSum
  calc ‖∑ h ∈ subFinset H, ZMod.stdAddChar (s * (h : ZMod p))‖
      ≤ ∑ h ∈ subFinset H, ‖ZMod.stdAddChar (s * (h : ZMod p))‖ := norm_sum_le _ _
    _ = Nat.card H := by
        simp only [ZMod.stdAddChar_apply, Circle.norm_coe, Finset.sum_const, card_subFinset,
          nsmul_eq_mul, mul_one]

theorem muHat_nonneg (H : Subgroup (ZMod p)ˣ) (s : ZMod p) : 0 ≤ muHat H s := by
  unfold muHat; positivity

theorem muHat_le_one (H : Subgroup (ZMod p)ˣ) (s : ZMod p) : muHat H s ≤ 1 := by
  unfold muHat
  rw [div_le_one (by exact_mod_cast nat_card_pos H)]
  exact norm_expSum_le H s

theorem muHat_zero (H : Subgroup (ZMod p)ˣ) : muHat H 0 = 1 := by
  unfold muHat
  rw [expSum_zero]
  have : (0 : ℝ) < Nat.card H := by exact_mod_cast nat_card_pos H
  rw [Complex.norm_natCast]; field_simp

/-- `Pr(∑ X_i = c) ≤ 1/p + p⁻¹ ∑_{t ≠ 0} ∏_i |μ̂(t x_i)|`. -/
theorem prob_le_fourier (H : Subgroup (ZMod p)ˣ) {K : ℕ} (x : Fin K → ZMod p) (c : ZMod p) :
    (cnt H x c : ℝ) / (Nat.card H : ℝ) ^ K ≤
      1 / p + (1 / p) * ∑ t ∈ (Finset.univ.erase (0 : ZMod p)), ∏ i, muHat H (t * x i) := by
  classical
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast nat_card_pos H
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hF := cnt_fourier H x c
  have hnorm : (cnt H x c : ℝ) = ‖(cnt H x c : ℂ)‖ := by
    rw [Complex.norm_natCast]
  rw [hnorm, hF, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul]
  have h0 : ∏ i : Fin K, expSum H 0 = (Nat.card H : ℂ) ^ K := by
    rw [expSum_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h0]
  calc ‖(p : ℂ)⁻¹ * ((Nat.card H : ℂ) ^ K + ∑ t ∈ univ.erase 0,
          ZMod.stdAddChar (-(t * c)) * ∏ i, expSum H (t * x i))‖ / (Nat.card H : ℝ) ^ K
      ≤ (p : ℝ)⁻¹ * ((Nat.card H : ℝ) ^ K + ∑ t ∈ univ.erase 0,
          ∏ i, ‖expSum H (t * x i)‖) / (Nat.card H : ℝ) ^ K := by
        gcongr
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_prod]
    _ = 1 / p + (1 / p) * ∑ t ∈ univ.erase 0, ∏ i, muHat H (t * x i) := by
        unfold muHat
        simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hdK : (0 : ℝ) < (Nat.card H : ℝ) ^ K := by positivity
        rw [← Finset.sum_div]
        field_simp

/-- AM–GM: `∏_{i < K} a_i ≤ K⁻¹ ∑_i a_i^K` for `a_i ≥ 0`. -/
theorem prod_le_mean_pow {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ (K : ℝ)⁻¹ * ∑ i, a i ^ K := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ : Fin K => (K : ℝ)⁻¹)
    (fun i => a i ^ K) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ => pow_nonneg (ha i) K)
  have e : ∀ i, (a i ^ K) ^ ((K : ℝ)⁻¹) = a i := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), mul_inv_cancel₀ hKR.ne', Real.rpow_one]
  simp only [e] at h
  rw [Finset.mul_sum]
  exact h

theorem sum_erase_mul_unit (f : ZMod p → ℝ) (u : (ZMod p)ˣ) :
    ∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f (t * u) = ∑ t ∈ (Finset.univ.erase (0 : ZMod p)), f t := by
  have hall : ∑ t : ZMod p, f (t * u) = ∑ t : ZMod p, f t :=
    Fintype.sum_equiv (Units.mulRight u) _ _ (fun t => rfl)
  have h1 := Finset.add_sum_erase Finset.univ (fun t => f (t * u)) (Finset.mem_univ (0 : ZMod p))
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p))
  simp only [zero_mul] at h1
  linarith

/-- Reduction step of Lemma 9.1: for unit multipliers `x_i`,
`Pr(∑ X_i = c) ≤ 1/p + p⁻¹ ∑_{t ≠ 0} |μ̂(t)|^K`. -/
theorem prob_le_moment (H : Subgroup (ZMod p)ˣ) {K : ℕ} (hK : 0 < K) (x : Fin K → (ZMod p)ˣ)
    (c : ZMod p) :
    (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
      1 / p + (1 / p) * ∑ t ∈ (Finset.univ.erase (0 : ZMod p)), muHat H t ^ K := by
  have h1 := prob_le_fourier H (fun i => (x i : ZMod p)) c
  have h2 : ∑ t ∈ univ.erase (0 : ZMod p), ∏ i, muHat H (t * x i)
      ≤ ∑ t ∈ univ.erase (0 : ZMod p), (K : ℝ)⁻¹ * ∑ i, muHat H (t * x i) ^ K :=
    Finset.sum_le_sum fun t _ => prod_le_mean_pow hK _ (fun i => muHat_nonneg H _)
  have h3 : ∑ t ∈ univ.erase (0 : ZMod p), (K : ℝ)⁻¹ * ∑ i, muHat H (t * x i) ^ K
      = ∑ t ∈ univ.erase (0 : ZMod p), muHat H t ^ K := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ i : Fin K, ∑ t ∈ univ.erase (0 : ZMod p), muHat H (t * x i) ^ K =
        ∑ t ∈ univ.erase (0 : ZMod p), muHat H t ^ K :=
      fun i => sum_erase_mul_unit (fun t => muHat H t ^ K) (x i)
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < K := by exact_mod_cast hK
    field_simp
  have hp : (0 : ℝ) ≤ 1 / p := by positivity
  calc _ ≤ _ := h1
    _ ≤ 1 / p + (1 / p) * ∑ t ∈ univ.erase (0 : ZMod p), muHat H t ^ K := by
        rw [← h3]; gcongr

end Erdos10.E0
