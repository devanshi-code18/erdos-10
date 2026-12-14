import E3.MSnatNum

/-!
# Theorem 10.31 assembly: weighted estimates
-/

namespace E3

namespace MS

open Finset Real

/-- Weighted sum of termwise estimates (nonmixed). -/
lemma weighted_est (T : Finset (Finset ℕ)) (coef b : Finset ℕ → ℝ) (Ind : Finset ℕ → Prop)
    [DecidablePred Ind] (U0 A Cc e₀ : ℝ) (hA : 0 ≤ A) (hCc : 0 ≤ Cc) (he₀ : 0 ≤ e₀)
    (hcoef : ∀ S ∈ T, |coef S| ≤ 1)
    (hInd : ∀ S ∈ T, Ind S → |b S - U0 * pS S| ≤ A * (pS S * (1 + S.card)) + e₀)
    (hNon : ∀ S ∈ T, ¬ Ind S → |b S| ≤ Cc * pS S + e₀) :
    |∑ S ∈ T, coef S * b S - U0 * ∑ S ∈ T.filter Ind, coef S * pS S|
      ≤ A * ∑ S ∈ T, pS S * (1 + S.card) + Cc * ∑ S ∈ T.filter (fun S => ¬ Ind S), pS S + T.card * e₀ := by
  have hp0 : ∀ S : Finset ℕ, 0 ≤ pS S := fun S => Finset.prod_nonneg (fun q _ => by positivity)
  have e1 : ∑ S ∈ T, coef S * b S - U0 * ∑ S ∈ T.filter Ind, coef S * pS S
      = ∑ S ∈ T, coef S * (b S - if Ind S then U0 * pS S else 0) := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun S _ => ?_)
    split_ifs <;> ring
  rw [e1]
  have hterm : ∀ S ∈ T, |coef S * (b S - if Ind S then U0 * pS S else 0)|
      ≤ A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀ := by
    intro S hS
    rw [abs_mul]
    have hc := hcoef S hS
    have hx : |b S - if Ind S then U0 * pS S else 0|
        ≤ A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀ := by
      by_cases h : Ind S
      · rw [if_pos h, if_pos h, add_zero]; exact hInd S hS h
      · rw [if_neg h, if_neg h, sub_zero]
        have := hNon S hS h
        have : 0 ≤ A * (pS S * (1 + S.card)) := mul_nonneg hA (mul_nonneg (hp0 S) (by positivity))
        linarith
    calc |coef S| * |b S - if Ind S then U0 * pS S else 0| ≤ 1 * |b S - if Ind S then U0 * pS S else 0| :=
          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hx
  calc |∑ S ∈ T, coef S * (b S - if Ind S then U0 * pS S else 0)|
      ≤ ∑ S ∈ T, |coef S * (b S - if Ind S then U0 * pS S else 0)| :=
        Finset.abs_sum_le_sum_abs (fun S => coef S * (b S - if Ind S then U0 * pS S else 0)) T
    _ ≤ ∑ S ∈ T, (A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀) := sum_le_sum hterm
    _ = A * ∑ S ∈ T, pS S * (1 + S.card) + Cc * ∑ S ∈ T.filter (fun S => ¬ Ind S), pS S + T.card * e₀ := by
        have h1 : ∑ S ∈ T, (if Ind S then 0 else Cc * pS S) = Cc * ∑ S ∈ T.filter (fun S => ¬ Ind S), pS S := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine sum_congr rfl (fun S _ => ?_)
          by_cases h : Ind S <;> simp [h]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, nsmul_eq_mul]

/-- Weighted sum of termwise estimates (mixed, divided by `N`). -/
lemma weighted_est_mixed (T : Finset (Finset ℕ)) (coef b bJ : Finset ℕ → ℝ) (Ind : Finset ℕ → Prop)
    [DecidablePred Ind] (N A Cc e₀ : ℝ) (hN : 0 < N) (hA : 0 ≤ A) (hCc : 0 ≤ Cc) (he₀ : 0 ≤ e₀)
    (hcoef : ∀ S ∈ T, |coef S| ≤ 1)
    (hInd : ∀ S ∈ T, Ind S → |bJ S - b S / N| ≤ (A * (pS S * (1 + S.card)) + e₀) / N)
    (hNon : ∀ S ∈ T, ¬ Ind S → |bJ S - b S / N| ≤ (Cc * pS S + e₀) / N) :
    |∑ S ∈ T, coef S * bJ S - (∑ S ∈ T, coef S * b S) / N|
      ≤ (A * ∑ S ∈ T, pS S * (1 + S.card) + Cc * ∑ S ∈ T.filter (fun S => ¬ Ind S), pS S + T.card * e₀) / N := by
  have hp0 : ∀ S : Finset ℕ, 0 ≤ pS S := fun S => Finset.prod_nonneg (fun q _ => by positivity)
  have e1 : ∑ S ∈ T, coef S * bJ S - (∑ S ∈ T, coef S * b S) / N = ∑ S ∈ T, coef S * (bJ S - b S / N) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun S _ => by ring)
  rw [e1]
  have hterm : ∀ S ∈ T, |coef S * (bJ S - b S / N)|
      ≤ (A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀) / N := by
    intro S hS
    rw [abs_mul]
    have hx : |bJ S - b S / N| ≤ (A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀) / N := by
      by_cases h : Ind S
      · rw [if_pos h, add_zero]; exact hInd S hS h
      · rw [if_neg h]
        have h1 := hNon S hS h
        have : 0 ≤ A * (pS S * (1 + S.card)) := mul_nonneg hA (mul_nonneg (hp0 S) (by positivity))
        refine le_trans h1 (div_le_div_of_nonneg_right (by linarith) hN.le)
    calc |coef S| * |bJ S - b S / N| ≤ 1 * |bJ S - b S / N| := mul_le_mul_of_nonneg_right (hcoef S hS) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hx
  calc |∑ S ∈ T, coef S * (bJ S - b S / N)| ≤ ∑ S ∈ T, |coef S * (bJ S - b S / N)| :=
        Finset.abs_sum_le_sum_abs (fun S => coef S * (bJ S - b S / N)) T
    _ ≤ ∑ S ∈ T, (A * (pS S * (1 + S.card)) + (if Ind S then 0 else Cc * pS S) + e₀) / N := sum_le_sum hterm
    _ = _ := by
        rw [← Finset.sum_div]
        have h1 : ∑ S ∈ T, (if Ind S then 0 else Cc * pS S) = Cc * ∑ S ∈ T.filter (fun S => ¬ Ind S), pS S := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine sum_congr rfl (fun S _ => ?_)
          by_cases h : Ind S <;> simp [h]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, nsmul_eq_mul]

end MS

end E3
