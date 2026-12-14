import Mathlib

/-!
# Theorem 10.22, Bernoulli sharpness, part 1: the product measure on words

`μ_p(w) = Π_i (p if w_i else 1 − p)` on `{0,1}^T`. Expectations of products of one-coordinate
functions factor (`expect_prod`); total mass `1`; the weight `|w|` has mean `pT` and variance
`T p (1−p)` (`expect_sq_dev`); Chebyshev for the lower tail (`lower_tail`).
-/

open Finset

namespace Erdos10.E2.Bernoulli

/-- One coordinate. -/
def mp (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The product measure. -/
def mu (p : ℝ) {T : ℕ} (w : Fin T → Bool) : ℝ := ∏ i, mp p (w i)

/-- Weight `|w|`. -/
def wt {T : ℕ} (w : Fin T → Bool) : ℕ := (univ.filter fun i => w i = true).card

theorem mu_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : ℕ} (w : Fin T → Bool) : 0 ≤ mu p w :=
  Finset.prod_nonneg (fun i _ => by unfold mp; split_ifs <;> linarith)

/-- Expectations of products of one-coordinate functions factor. -/
theorem expect_prod {R : Type*} [CommRing R] (p : ℝ) (f : ℝ →+* R) {T : ℕ} (g : Fin T → Bool → R) :
    ∑ w : Fin T → Bool, f (mu p w) * ∏ i, g i (w i) = ∏ i, (f (1 - p) * g i false + f p * g i true) := by
  have : ∀ w : Fin T → Bool, f (mu p w) * ∏ i, g i (w i) = ∏ i, (f (mp p (w i)) * g i (w i)) := by
    intro w
    rw [mu, map_prod, ← Finset.prod_mul_distrib]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i b => f (mp p b) * g i b)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [mp]
  ring

theorem expect_prod_real (p : ℝ) {T : ℕ} (g : Fin T → Bool → ℝ) :
    ∑ w : Fin T → Bool, mu p w * ∏ i, g i (w i) = ∏ i, ((1 - p) * g i false + p * g i true) :=
  expect_prod p (RingHom.id ℝ) g

theorem total_mass (p : ℝ) (T : ℕ) : ∑ w : Fin T → Bool, mu p w = 1 := by
  have := expect_prod_real p (T := T) (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; simp

theorem wt_eq_sum {T : ℕ} (w : Fin T → Bool) : (wt w : ℝ) = ∑ i, (if w i then (1 : ℝ) else 0) := by
  unfold wt
  rw [Finset.card_filter]
  push_cast
  simp

/-- `E(|w| − pT)² = T p (1−p)`. -/
theorem expect_sq_dev (p : ℝ) (T : ℕ) :
    ∑ w : Fin T → Bool, mu p w * ((wt w : ℝ) - p * T) ^ 2 = T * p * (1 - p) := by
  classical
  set X : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
  have hdev : ∀ w : Fin T → Bool, (wt w : ℝ) - p * T = ∑ i, X (w i) := by
    intro w
    rw [wt_eq_sum]
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hsq : ∀ w : Fin T → Bool, ((wt w : ℝ) - p * T) ^ 2 = ∑ i, ∑ j, X (w i) * X (w j) := by
    intro w; rw [hdev, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  have hswap : ∑ w : Fin T → Bool, ∑ i, ∑ j, mu p w * (X (w i) * X (w j)) =
      ∑ i, ∑ j, ∑ w : Fin T → Bool, mu p w * (X (w i) * X (w j)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [hswap]
  have hterm : ∀ i j : Fin T, ∑ w : Fin T → Bool, mu p w * (X (w i) * X (w j)) =
      if i = j then p * (1 - p) else 0 := by
    intro i j
    have key := expect_prod_real p (T := T)
      (fun l b => (if l = i then X b else 1) * (if l = j then X b else 1))
    have hl : ∀ w : Fin T → Bool, ∏ l, (if l = i then X (w l) else 1) * (if l = j then X (w l) else 1) =
        X (w i) * X (w j) := by
      intro w
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [hl] at key
    rw [key]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.prod_eq_single i]
      · simp [X]; ring
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hij]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hij, X]; ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Chebyshev, lower tail.** -/
theorem lower_tail (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∑ w ∈ univ.filter (fun w : Fin T → Bool => (wt w : ℝ) < p * T - lam), mu p w ≤
      T * p * (1 - p) / lam ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← expect_sq_dev p T, Finset.sum_mul]
  calc ∑ w ∈ univ.filter (fun w : Fin T → Bool => (wt w : ℝ) < p * T - lam), mu p w * lam ^ 2
      ≤ ∑ w ∈ univ.filter (fun w : Fin T → Bool => (wt w : ℝ) < p * T - lam),
          mu p w * ((wt w : ℝ) - p * T) ^ 2 := by
        apply Finset.sum_le_sum
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        apply mul_le_mul_of_nonneg_left _ (mu_nonneg p hp0 hp1 w)
        nlinarith
    _ ≤ ∑ w : Fin T → Bool, mu p w * ((wt w : ℝ) - p * T) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun w _ _ => mul_nonneg (mu_nonneg p hp0 hp1 w) (sq_nonneg _))

/-- `μ_p(w) = (1−p)^T (p/(1−p))^{|w|}`. -/
theorem mu_eq (p : ℝ) {T : ℕ} (w : Fin T → Bool) : mu p w = p ^ wt w * (1 - p) ^ (T - wt w) := by
  classical
  unfold mu mp wt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  rw [Finset.filter_not, Finset.card_univ_diff, Fintype.card_fin]

end Erdos10.E2.Bernoulli
