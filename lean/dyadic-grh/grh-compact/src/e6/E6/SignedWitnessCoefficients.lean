import Mathlib

/-! # Exact real-coefficient witnesses for the signed fixed-budget bounds -/

namespace Erdos10.Explicit.Signed

open Finset

/-- Polynomial with real coefficients, retaining degrees from zero to `K`. -/
noncomputable def polyEval (K : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (K + 1), (a j : ℂ) * z ^ j

/-- Polynomial encoded by rational coefficients, index equal to degree. -/
noncomputable def ratPoly (c : List ℚ) (z : ℂ) : ℂ :=
  ∑ j ∈ range c.length, ((c.getD j 0 : ℚ) : ℂ) * z ^ j

noncomputable def coeffsOf (c : List ℚ) (j : ℕ) : ℝ := (c.getD j 0 : ℚ)

def uncondWitness : List ℚ :=
  [0, 0, 237/100000000, 58143/10000000, -622227/25000000, 0, 0, 59351297/100000000,
    0, -449783937/100000000, 492339881/100000000]

def grhPrefixWitness : List ℚ :=
  [0, 0, -777/2500000, 0, -128299/100000000, 0, 0, 24293403/100000000,
    0, -268916879/100000000, 68956571/20000000]

def grhWindowWitness : List ℚ :=
  [0, 0, 3031/12500000, 0, -529931/100000000, 0, 0, 28314981/100000000,
    0, -283130903/100000000, 71064321/20000000]

lemma polyEval_eq_ratPoly {K : ℕ} {c : List ℚ} (h : c.length = K + 1) (z : ℂ) :
    polyEval K (coeffsOf c) z = ratPoly c z := by
  unfold polyEval ratPoly coeffsOf
  rw [h]
  simp only [Complex.ofReal_ratCast]

lemma ratPoly_one_of_sum_eq_one {c : List ℚ} (h : c.sum = 1) : ratPoly c 1 = 1 := by
  unfold ratPoly
  simp only [one_pow, mul_one, ← Rat.cast_sum]
  rw [← Rat.cast_one (α := ℂ), ← h]
  congr 1
  clear h
  induction c with
  | nil => simp
  | cons x s ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
    linarith

@[simp] lemma uncondWitness_length : uncondWitness.length = 11 := rfl
@[simp] lemma grhPrefixWitness_length : grhPrefixWitness.length = 11 := rfl
@[simp] lemma grhWindowWitness_length : grhWindowWitness.length = 11 := rfl

lemma uncondWitness_sum : uncondWitness.sum = 1 := by norm_num [uncondWitness, List.sum_cons]
lemma grhPrefixWitness_sum : grhPrefixWitness.sum = 1 := by norm_num [grhPrefixWitness, List.sum_cons]
lemma grhWindowWitness_sum : grhWindowWitness.sum = 1 := by norm_num [grhWindowWitness, List.sum_cons]

lemma uncondWitness_sum_one : ratPoly uncondWitness 1 = 1 := ratPoly_one_of_sum_eq_one uncondWitness_sum
lemma grhPrefixWitness_sum_one : ratPoly grhPrefixWitness 1 = 1 := ratPoly_one_of_sum_eq_one grhPrefixWitness_sum
lemma grhWindowWitness_sum_one : ratPoly grhWindowWitness 1 = 1 := ratPoly_one_of_sum_eq_one grhWindowWitness_sum

lemma coeffsOf_sum_eq_one {K : ℕ} {c : List ℚ} (h : c.length = K+1) (hs : c.sum = 1) :
    (∑ j ∈ range (K+1), coeffsOf c j) = 1 := by
  have hp := (polyEval_eq_ratPoly h 1).trans (ratPoly_one_of_sum_eq_one hs)
  unfold polyEval at hp
  simp only [one_pow, mul_one, ← Complex.ofReal_sum] at hp
  exact_mod_cast hp

end Erdos10.Explicit.Signed
