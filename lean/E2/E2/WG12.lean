import E2.WG11

/-!
# Proposition 6.16(ii), part 12: the conditional expectation `P_j`

`cls j x = {x' : x' ≡ x (mod 2^j)}`, `Pj j g x = |cls j x|⁻¹ Σ_{x' ∈ cls j x} g x'`.
`fhat (Pj j g) χ = fhat g χ` if `Per χ j`, else `0` (`fhat_P`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

variable {K : ℕ}

/-- Reduction modulo `2^j`. -/
noncomputable def red (j : ℕ) (x : ZMod (2 ^ K)) : ZMod (2 ^ j) := ((x.val : ℤ) : ZMod (2 ^ j))

theorem red_intCast (j : ℕ) (hj : j ≤ K) (x : ℤ) : red j (x : ZMod (2 ^ K)) = (x : ZMod (2 ^ j)) := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  unfold red
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 := ZMod.val_intCast (n := 2 ^ K) x
  have h2 : ((2 ^ j : ℕ) : ℤ) ∣ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast pow_dvd_pow 2 hj
  rw [h1]
  refine h2.trans ?_
  exact ⟨x / ((2 ^ K : ℕ) : ℤ), by rw [Int.emod_def]; ring⟩

theorem red_mul (j : ℕ) (hj : j ≤ K) (x y : ZMod (2 ^ K)) : red j (x * y) = red j x * red j y := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hx : x = ((x.val : ℤ) : ZMod (2 ^ K)) := by simp
  have hy : y = ((y.val : ℤ) : ZMod (2 ^ K)) := by simp
  rw [hx, hy, ← Int.cast_mul, red_intCast j hj, red_intCast j hj, red_intCast j hj]; push_cast; ring

theorem red_one (j : ℕ) (hj : j ≤ K) : red j (1 : ZMod (2 ^ K)) = 1 := by
  have := red_intCast (K := K) j hj 1; simpa using this

/-- The class of `x` modulo `2^j`. -/
noncomputable def cls (j : ℕ) (x : ZMod (2 ^ K)) : Finset (ZMod (2 ^ K)) :=
  univ.filter (fun x' => red j x' = red j x)

theorem mem_cls_self (j : ℕ) (x : ZMod (2 ^ K)) : x ∈ cls j x := by simp [cls]

theorem cls_eq (j : ℕ) (x x' : ZMod (2 ^ K)) (h : x' ∈ cls j x) : cls j x' = cls j x := by
  simp only [cls, mem_filter, mem_univ, true_and] at h
  ext z; simp only [cls, mem_filter, mem_univ, true_and]; rw [h]

/-- The conditional expectation. -/
noncomputable def Pj (j : ℕ) (g : ZMod (2 ^ K) → ℂ) (x : ZMod (2 ^ K)) : ℂ :=
  (∑ x' ∈ cls j x, g x') / (cls j x).card

theorem per_red (χ : DirichletCharacter ℂ (2 ^ K)) (j : ℕ) (hj : j ≤ K) (hχ : Per χ j)
    (x x' : ZMod (2 ^ K)) (h : red j x' = red j x) : χ x' = χ x := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hx : x = ((x.val : ℤ) : ZMod (2 ^ K)) := by simp
  have hx' : x' = ((x'.val : ℤ) : ZMod (2 ^ K)) := by simp
  rw [hx, hx']
  apply hχ
  unfold red at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  push_cast at h
  have := dvd_neg.mpr h; rwa [neg_sub] at this

theorem nonper_shift (χ : DirichletCharacter ℂ (2 ^ K)) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ K) (hχ : ¬ Per χ j) :
    ∃ h : ZMod (2 ^ K), IsUnit h ∧ red j h = 1 ∧ χ h ≠ 1 := by
  have hK : 1 ≤ K := le_trans hj1 hj
  unfold Per at hχ; push Not at hχ
  obtain ⟨x, y, hxy, hne⟩ := hχ
  have h2 : (2 : ℤ) ∣ x - y := (dvd_pow_self 2 (by omega : j ≠ 0)).trans hxy
  have hxo : ¬ 2 ∣ x := by
    intro hx
    have hy : 2 ∣ y := by have := dvd_sub hx h2; simpa using this
    exact hne (by rw [chi_even χ hK x hx, chi_even χ hK y hy])
  have hyo : ¬ 2 ∣ y := by
    intro hy
    have hx : 2 ∣ x := by have := dvd_add h2 hy; simpa using this
    exact hxo hx
  set X : ZMod (2 ^ K) := Int.cast x with hXd
  set Y : ZMod (2 ^ K) := Int.cast y with hYd
  have hX := isUnit_odd (K := K) x hxo
  have hY := isUnit_odd (K := K) y hyo
  refine ⟨Y * X⁻¹, hY.mul (IsUnit.of_mul_eq_one X (ZMod.inv_mul_of_unit X hX)), ?_, ?_⟩
  · have hXY : red j X = red j Y := by
      simp only [X, Y]; rw [red_intCast j hj, red_intCast j hj, ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast; rw [← dvd_neg, neg_sub]; exact hxy
    rw [red_mul j hj, ← hXY, ← red_mul j hj, ZMod.mul_inv_of_unit X hX, red_one j hj]
  · intro h1
    apply hne
    have hinv : χ X * χ X⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit X hX, map_one]
    rw [map_mul] at h1
    change χ X = χ Y
    calc χ X = χ X * (χ Y * χ X⁻¹) := by rw [h1, mul_one]
      _ = χ Y * (χ X * χ X⁻¹) := by ring
      _ = χ Y := by rw [hinv, mul_one]

theorem sum_cls_zero (χ : DirichletCharacter ℂ (2 ^ K)) (j : ℕ) (hj : j ≤ K) (h : ZMod (2 ^ K))
    (hu : IsUnit h) (hr : red j h = 1) (hχ : χ h ≠ 1) (z : ZMod (2 ^ K)) :
    ∑ x ∈ cls j z, χ x = 0 := by
  have hinv : h * h⁻¹ = 1 := ZMod.mul_inv_of_unit h hu
  have hinv' : h⁻¹ * h = 1 := by rw [mul_comm, hinv]
  have hr' : red j h⁻¹ = 1 := by
    have := congrArg (red j) hinv'
    rw [red_mul j hj, hr, mul_one, red_one j hj] at this; exact this
  have hshift : ∑ x ∈ cls j z, χ x = ∑ x ∈ cls j z, χ (h * x) := by
    apply Finset.sum_nbij' (fun x => h⁻¹ * x) (fun x => h * x)
    · intro x hx; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hx ⊢
      rw [red_mul j hj, hr', one_mul, hx]
    · intro x hx; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hx ⊢
      rw [red_mul j hj, hr, one_mul, hx]
    · intro x _; rw [← mul_assoc, hinv, one_mul]
    · intro x _; rw [← mul_assoc, hinv', one_mul]
    · intro x _; rw [← mul_assoc, hinv, one_mul]
  have : ∑ x ∈ cls j z, χ (h * x) = χ h * ∑ x ∈ cls j z, χ x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; rw [map_mul]
  rw [this] at hshift
  have h2 : (1 - χ h) * ∑ x ∈ cls j z, χ x = 0 := by linear_combination hshift
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by linear_combination -h3) hχ
  · exact h3

open Classical in
theorem fhat_P (χ : DirichletCharacter ℂ (2 ^ K)) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ K) (g : ZMod (2 ^ K) → ℂ) :
    fhat (Pj j g) χ = if Per χ j then fhat g χ else 0 := by
  have hswap : fhat (Pj j g) χ = ∑ x' : ZMod (2 ^ K), g x' / (cls j x').card * ∑ x ∈ cls j x', (starRingEnd ℂ) (χ x) := by
    unfold fhat Pj
    simp_rw [Finset.sum_div, Finset.sum_mul]
    simp only [cls, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : red j x' = red j x
    · rw [if_pos hx, if_pos hx.symm]
      have : ((univ : Finset (ZMod (2 ^ K))).filter (fun x'' => red j x'' = red j x)) =
          ((univ : Finset (ZMod (2 ^ K))).filter (fun x'' => red j x'' = red j x')) := by
        rw [hx]
      rw [this]
    · rw [if_neg hx, if_neg (Ne.symm hx)]; ring
  rw [hswap]
  split_ifs with hper
  · unfold fhat
    apply Finset.sum_congr rfl; intro x' _
    have : ∑ x ∈ cls j x', (starRingEnd ℂ) (χ x) = (cls j x').card * (starRingEnd ℂ) (χ x') := by
      rw [Finset.sum_congr rfl (fun x hx => by
        rw [per_red χ j hj hper x' x (by simp only [cls, mem_filter, mem_univ, true_and] at hx; exact hx)])]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [this]
    have hc : ((cls j x').card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x', mem_cls_self j x'⟩).ne'
    field_simp
  · obtain ⟨h, hu, hr, hχ⟩ := nonper_shift χ j hj1 hj hper
    apply Finset.sum_eq_zero; intro x' _
    rw [← map_sum, sum_cls_zero χ j hj h hu hr hχ x', map_zero, mul_zero]

end Erdos10.E2.WG
