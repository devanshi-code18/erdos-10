import E3.MSnatWeighted

/-!
# Theorem 10.31 assembly: per-weight estimates
-/

namespace E3

namespace MS

open Finset Real

open Classical in
/-- Per-weight estimates in the box law, from the termwise estimates. -/
lemma weight_bounds (K H : ℕ) (Q P₀ : Finset ℕ) (t : ℕ → ℕ) (w : SieveWeight) (Ind Bad : Finset ℕ → Prop)
    (U0 A Cc e₀ Mass NonMass X : ℝ) (hA : 0 ≤ A) (hCc : 0 ≤ Cc) (he₀ : 0 ≤ e₀) (hX : 0 ≤ X)
    (hsupp : ∀ S ∈ w.supp, S ⊆ Q ∧ (∏ q ∈ S, (q : ℝ)) ≤ X ∧ |w.coef S| ≤ 1 ∧ (Ind S ∨ Bad S))
    (hQ : ∀ q ∈ Q, q.Prime)
    (hInd : ∀ S ∈ w.supp, Ind S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x) - U0 * pS S| ≤ A * (pS S * (1 + S.card)) + e₀)
    (hNon : ∀ S ∈ w.supp, ¬ Ind S → boxMean K H (xS S t) ≤ Cc * pS S + e₀)
    (hMass : ∑ S ∈ Q.powerset, pS S * (1 + S.card) ≤ Mass)
    (hNonMass : ∑ S ∈ Q.powerset.filter Bad, pS S ≤ NonMass) :
    |boxMean K H (fun x => avoidI P₀ t x * w.eval t x) - U0 * ∑ S ∈ w.supp.filter Ind, w.coef S * pS S|
      ≤ A * Mass + Cc * NonMass + X * e₀ := by
  have hp0 : ∀ S : Finset ℕ, 0 ≤ pS S := fun S => Finset.prod_nonneg (fun q _ => by positivity)
  rw [boxMean_wsum]
  have hNon' : ∀ S ∈ w.supp, ¬ Ind S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x)| ≤ Cc * pS S + e₀ := by
    intro S hS hI
    have h0 : 0 ≤ boxMean K H (fun x => avoidI P₀ t x * xS S t x) :=
      boxMean_nonneg K H _ (fun x => mul_nonneg (avoidI_mem K P₀ t x).1 (xS_mem K S t x).1)
    have h1 : boxMean K H (fun x => avoidI P₀ t x * xS S t x) ≤ boxMean K H (xS S t) :=
      boxMean_mono K H _ _ (fun x => by
        have := avoidI_mem K P₀ t x; have := xS_mem K S t x; nlinarith)
    rw [abs_of_nonneg h0]; linarith [hNon S hS hI]
  have h := weighted_est w.supp w.coef (fun S => boxMean K H (fun x => avoidI P₀ t x * xS S t x)) Ind U0 A Cc e₀
    hA hCc he₀ (fun S hS => (hsupp S hS).2.2.1) hInd hNon'
  have hs1 : ∑ S ∈ w.supp, pS S * (1 + S.card) ≤ Mass := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.2 (hsupp S hS).1)
      (fun S _ _ => mul_nonneg (hp0 S) (by positivity))) hMass
  have hs2 : ∑ S ∈ w.supp.filter (fun S => ¬ Ind S), pS S ≤ NonMass := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => hp0 S)) hNonMass
    rw [mem_filter] at hS ⊢
    refine ⟨Finset.mem_powerset.2 (hsupp S hS.1).1, ?_⟩
    rcases (hsupp S hS.1).2.2.2 with h | h
    · exact absurd h hS.2
    · exact h
  have hs3 : (w.supp.card : ℝ) ≤ X :=
    card_supp_le w.supp X hX (fun S hS => ⟨fun q hq => hQ q ((hsupp S hS).1 hq), (hsupp S hS).2.1⟩)
  calc _ ≤ A * ∑ S ∈ w.supp, pS S * (1 + S.card) + Cc * ∑ S ∈ w.supp.filter (fun S => ¬ Ind S), pS S
        + w.supp.card * e₀ := h
    _ ≤ A * Mass + Cc * NonMass + X * e₀ := by
        have := mul_le_mul_of_nonneg_left hs1 hA
        have := mul_le_mul_of_nonneg_left hs2 hCc
        have := mul_le_mul_of_nonneg_right hs3 he₀
        linarith

open Classical in
/-- Per-weight mixed estimate in the box law. -/
lemma weight_bounds_mixed (K H : ℕ) (Q P₀ J : Finset ℕ) (t tJ : ℕ → ℕ) (w : SieveWeight)
    (Ind Bad : Finset ℕ → Prop)
    (A Cc e₀ Mass NonMass X : ℝ) (hA : 0 ≤ A) (hCc : 0 ≤ Cc) (he₀ : 0 ≤ e₀) (hX : 0 ≤ X) (hN : 0 < NJ J)
    (hsupp : ∀ S ∈ w.supp, S ⊆ Q ∧ (∏ q ∈ S, (q : ℝ)) ≤ X ∧ |w.coef S| ≤ 1 ∧ (Ind S ∨ Bad S))
    (hQ : ∀ q ∈ Q, q.Prime)
    (hInd : ∀ S ∈ w.supp, Ind S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)
        - boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J| ≤ (A * (pS S * (1 + S.card)) + e₀) / NJ J)
    (hNon : ∀ S ∈ w.supp, ¬ Ind S → boxMean K H (xS S t) ≤ Cc * pS S + e₀)
    (hNonJ : ∀ S ∈ w.supp, ¬ Ind S → boxMean K H (fun x => xS S t x * xS J tJ x) ≤ (Cc * pS S + 2 * e₀) / NJ J)
    (hMass : ∑ S ∈ Q.powerset, pS S * (1 + S.card) ≤ Mass)
    (hNonMass : ∑ S ∈ Q.powerset.filter Bad, pS S ≤ NonMass) :
    |boxMean K H (fun x => avoidI P₀ t x * w.eval t x * xS J tJ x)
        - boxMean K H (fun x => avoidI P₀ t x * w.eval t x) / NJ J|
      ≤ (A * Mass + 2 * Cc * NonMass + X * (3 * e₀)) / NJ J := by
  have hp0 : ∀ S : Finset ℕ, 0 ≤ pS S := fun S => Finset.prod_nonneg (fun q _ => by positivity)
  rw [boxMean_wsum' K H w t (fun x => avoidI P₀ t x) (fun x => xS J tJ x), boxMean_wsum]
  have hInd' : ∀ S ∈ w.supp, Ind S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)
        - boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J| ≤ (A * (pS S * (1 + S.card)) + 3 * e₀) / NJ J :=
    fun S hS hI => le_trans (hInd S hS hI) (div_le_div_of_nonneg_right (by linarith) hN.le)
  have hNon' : ∀ S ∈ w.supp, ¬ Ind S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)
        - boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J| ≤ (2 * Cc * pS S + 3 * e₀) / NJ J := by
    intro S hS hI
    have h0 : 0 ≤ boxMean K H (fun x => avoidI P₀ t x * xS S t x) :=
      boxMean_nonneg K H _ (fun x => mul_nonneg (avoidI_mem K P₀ t x).1 (xS_mem K S t x).1)
    have h1 : boxMean K H (fun x => avoidI P₀ t x * xS S t x) ≤ boxMean K H (xS S t) :=
      boxMean_mono K H _ _ (fun x => by
        have := avoidI_mem K P₀ t x; have := xS_mem K S t x; nlinarith)
    have h2 : 0 ≤ boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x) :=
      boxMean_nonneg K H _ (fun x => mul_nonneg (mul_nonneg (avoidI_mem K P₀ t x).1 (xS_mem K S t x).1)
        (xS_mem K J tJ x).1)
    have h3 : boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x) ≤ boxMean K H (fun x => xS S t x * xS J tJ x) :=
      boxMean_mono K H _ _ (fun x => by
        have := avoidI_mem K P₀ t x; have := xS_mem K S t x; have := xS_mem K J tJ x
        have h4 : avoidI P₀ t x * xS S t x ≤ xS S t x := by nlinarith
        exact mul_le_mul_of_nonneg_right h4 (xS_mem K J tJ x).1)
    have h5 := hNon S hS hI
    have h6 := hNonJ S hS hI
    have h7 : boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J ≤ (Cc * pS S + e₀) / NJ J :=
      div_le_div_of_nonneg_right (by linarith) hN.le
    have h8 : 0 ≤ boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J := div_nonneg h0 hN.le
    rw [abs_le]
    have e1 : (Cc * pS S + 2 * e₀) / NJ J + (Cc * pS S + e₀) / NJ J = (2 * Cc * pS S + 3 * e₀) / NJ J := by ring
    constructor <;> nlinarith
  have h := weighted_est_mixed w.supp w.coef (fun S => boxMean K H (fun x => avoidI P₀ t x * xS S t x))
    (fun S => boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)) Ind (NJ J) A (2 * Cc) (3 * e₀)
    hN hA (by positivity) (by positivity) (fun S hS => (hsupp S hS).2.2.1) hInd' hNon'
  have hs1 : ∑ S ∈ w.supp, pS S * (1 + S.card) ≤ Mass := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.2 (hsupp S hS).1)
      (fun S _ _ => mul_nonneg (hp0 S) (by positivity))) hMass
  have hs2 : ∑ S ∈ w.supp.filter (fun S => ¬ Ind S), pS S ≤ NonMass := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => hp0 S)) hNonMass
    rw [mem_filter] at hS ⊢
    refine ⟨Finset.mem_powerset.2 (hsupp S hS.1).1, ?_⟩
    rcases (hsupp S hS.1).2.2.2 with h | h
    · exact absurd h hS.2
    · exact h
  have hs3 : (w.supp.card : ℝ) ≤ X :=
    card_supp_le w.supp X hX (fun S hS => ⟨fun q hq => hQ q ((hsupp S hS).1 hq), (hsupp S hS).2.1⟩)
  refine le_trans h (div_le_div_of_nonneg_right ?_ hN.le)
  have := mul_le_mul_of_nonneg_left hs1 hA
  have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 2 * Cc by positivity)
  have := mul_le_mul_of_nonneg_right hs3 (show 0 ≤ 3 * e₀ by positivity)
  linarith

end MS

end E3
