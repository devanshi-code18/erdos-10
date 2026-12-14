import Mathlib

/-!
# E7 / Proposition `prop:barriers-aperture`: the combinatorial core

Abstract model: hit sets `X ⊆ Q` with probabilities `μ(X)`; sieve weights `w^± (X) = Σ_{S ⊆ X, |S| ≤ m} λ^±_S`
(degree `≤ m` in the indicators) with `w^- ≤ 1_{X = ∅} ≤ w^+`.
* `alt_sum_eq`: for `|T| = m+1`, `Σ_{S⊆T} (−1)^{|T|−|S|} w(S) = 0` (degree `≤ m`) — the vanishing alternating sum;
* `sum_gap_ge_one`: hence `Σ_{S⊆T} (w^+ − w^-)(S) ≥ 1`;
* `aperture_core`: if every hit pattern `S` with `|S| ≤ m+1` has probability `≥ ½ Π_{q∈S} p_q Π_{q∉S}(1−p_q)`
  (the paper's consequence of Bourgain's bound), then
  `½ Π_Q (1 − p_q) · e_{m+1}(p) ≤ Π_Q (1 + p_q) · E(w^+ − w^-)`, `e_{m+1}(p) = Σ_{|T|=m+1} Π_T p_q`.
With `p_q ≈ 1/q` and `Σ_Q 1/q = λ₀ + o(1)`, `e_{m+1}(p) → λ₀^{m+1}/(m+1)!` and `Π(1±p) → 1`; this
asymptotic step and the pattern input are not formalized here.
-/

open Finset BigOperators

namespace E7.Aperture

variable {α : Type*} [DecidableEq α]

/-- a weight of degree `≤ m` -/
def wt (m : ℕ) (lam : Finset α → ℝ) (X : Finset α) : ℝ :=
  ∑ S ∈ X.powerset.filter (fun S => S.card ≤ m), lam S

lemma inner_alt (R T : Finset α) (hRT : R ⊆ T) :
    ∑ S ∈ T.powerset.filter (fun S => R ⊆ S), (-1 : ℝ) ^ (T.card - S.card) = if R = T then 1 else 0 := by
  have hbij : ∑ S ∈ T.powerset.filter (fun S => R ⊆ S), (-1 : ℝ) ^ (T.card - S.card) =
      ∑ U ∈ (T \ R).powerset, (-1 : ℝ) ^ ((T \ R).card - U.card) := by
    symm
    apply sum_nbij' (fun U => R ∪ U) (fun S => S \ R)
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU ⊢
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset hRT (hU.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint]
      exact disjoint_of_subset_left hU disjoint_sdiff_self_left
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU
      have hdisj : Disjoint R U := disjoint_of_subset_right hU disjoint_sdiff
      rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hRT]
      congr 1; have := card_le_card hRT; have := card_le_card (hU.trans sdiff_subset); omega
  rw [hbij]
  have : ∑ U ∈ (T \ R).powerset, (-1 : ℝ) ^ ((T \ R).card - U.card) =
      (-1) ^ (T \ R).card * ∑ U ∈ (T \ R).powerset, (-1 : ℝ) ^ U.card := by
    rw [mul_sum]; apply sum_congr rfl; intro U hU
    have hle := card_le_card (mem_powerset.mp hU)
    rw [← pow_add, show (T \ R).card + U.card = ((T \ R).card - U.card) + 2 * U.card by omega, pow_add, pow_mul]
    norm_num
  have hz : ∑ U ∈ (T \ R).powerset, (-1 : ℝ) ^ U.card = if T \ R = ∅ then 1 else 0 := by
    have := sum_powerset_neg_one_pow_card (x := T \ R); exact_mod_cast this
  rw [this, hz]
  by_cases h : R = T
  · subst h; simp
  · have hne : T \ R ≠ ∅ := by
      intro h0; apply h; exact le_antisymm hRT (sdiff_eq_empty_iff_subset.mp h0)
    simp [hne, h]

/-- the alternating sum of a degree-`≤ m` weight over an `(m+1)`-set vanishes -/
theorem alt_sum_eq (m : ℕ) (lam : Finset α → ℝ) (T : Finset α) (hT : T.card = m + 1) :
    ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * wt m lam S = 0 := by
  unfold wt
  simp_rw [mul_sum]
  rw [sum_comm' (t' := T.powerset.filter (fun R => R.card ≤ m)) (s' := fun R => T.powerset.filter (fun S => R ⊆ S))]
  · apply sum_eq_zero; intro R hR
    rw [mem_filter, mem_powerset] at hR
    rw [← sum_mul, inner_alt R T hR.1, if_neg (by rintro rfl; omega), zero_mul]
  · intro S R
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hST, hRS, hR⟩; exact ⟨⟨hST, hRS⟩, hRS.trans hST, hR⟩
    · rintro ⟨⟨hST, hRS⟩, _, hR⟩; exact ⟨hST, hRS, hR⟩

/-- the sandwich forces a unit gap on every `(m+1)`-set -/
theorem sum_gap_ge_one (m : ℕ) (lp lm : Finset α → ℝ) (Q : Finset α)
    (hsand : ∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X)
    (T : Finset α) (hTQ : T ⊆ Q) (hT : T.card = m + 1) :
    1 ≤ ∑ S ∈ T.powerset, (wt m lp S - wt m lm S) := by
  set ε : Finset α → ℝ := fun S => (-1 : ℝ) ^ (T.card - S.card)
  have hA := alt_sum_eq m lp T hT
  have hB := alt_sum_eq m lm T hT
  have hI : ∑ S ∈ T.powerset, ε S * (if S = ∅ then (1 : ℝ) else 0) = (-1) ^ T.card := by
    simp only [ε, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_powerset, empty_subset, if_true, card_empty,
      Nat.sub_zero]
  have hf : ∀ S ∈ T.powerset, 0 ≤ wt m lp S - (if S = ∅ then (1 : ℝ) else 0) :=
    fun S hS => sub_nonneg.mpr (hsand S ((mem_powerset.mp hS).trans hTQ)).2
  have hg : ∀ S ∈ T.powerset, 0 ≤ (if S = ∅ then (1 : ℝ) else 0) - wt m lm S :=
    fun S hS => sub_nonneg.mpr (hsand S ((mem_powerset.mp hS).trans hTQ)).1
  have hεabs : ∀ S, ε S ≤ 1 ∧ -1 ≤ ε S := by
    intro S; simp only [ε]
    rcases neg_one_pow_eq_or ℝ (T.card - S.card) with h | h <;> rw [h] <;> norm_num
  have hF : ∑ S ∈ T.powerset, ε S * (wt m lp S - (if S = ∅ then (1 : ℝ) else 0)) = -(-1) ^ T.card := by
    simp only [mul_sub, sum_sub_distrib]; rw [hI]; simp only [ε]; rw [hA]; ring
  have hG : ∑ S ∈ T.powerset, ε S * ((if S = ∅ then (1 : ℝ) else 0) - wt m lm S) = (-1) ^ T.card := by
    simp only [mul_sub, sum_sub_distrib]; rw [hI]; simp only [ε]; rw [hB]; ring
  have bound : ∀ h : Finset α → ℝ, (∀ S ∈ T.powerset, 0 ≤ h S) →
      ∑ S ∈ T.powerset, ε S * h S ≤ ∑ S ∈ T.powerset, h S := by
    intro h hh; apply sum_le_sum; intro S hS
    have := hεabs S; have := hh S hS; nlinarith
  have e1 := bound _ hf
  have e2 := bound _ hg
  have hsum : ∑ S ∈ T.powerset, (wt m lp S - wt m lm S) =
      ∑ S ∈ T.powerset, (wt m lp S - (if S = ∅ then (1 : ℝ) else 0)) +
        ∑ S ∈ T.powerset, ((if S = ∅ then (1 : ℝ) else 0) - wt m lm S) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro S _; ring
  have hnn1 := sum_nonneg hf
  have hnn2 := sum_nonneg hg
  rcases neg_one_pow_eq_or ℝ T.card with h | h
  · rw [h] at hG; linarith
  · rw [h] at hF; linarith

/-- **the aperture bound** (abstract form): with the pattern-probability input,
`½ Π_Q(1−p) · e_{m+1}(p) ≤ Π_Q(1+p) · E(w^+ − w^-)` -/
theorem aperture_core (m : ℕ) (lp lm : Finset α → ℝ) (Q : Finset α) (p : α → ℝ)
    (hp0 : ∀ q ∈ Q, 0 ≤ p q) (hp1 : ∀ q ∈ Q, p q ≤ 1)
    (μ : Finset α → ℝ) (hμ0 : ∀ X ⊆ Q, 0 ≤ μ X)
    (hpat : ∀ S ⊆ Q, S.card ≤ m + 1 → (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) ≤ μ S)
    (hsand : ∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X) :
    (1 / 2) * (∏ q ∈ Q, (1 - p q)) * ∑ T ∈ Q.powersetCard (m + 1), ∏ q ∈ T, p q ≤
      (∏ q ∈ Q, (1 + p q)) * ∑ X ∈ Q.powerset, μ X * (wt m lp X - wt m lm X) := by
  set d : Finset α → ℝ := fun X => wt m lp X - wt m lm X
  have hd0 : ∀ X ⊆ Q, 0 ≤ d X := by
    intro X hX; have := hsand X hX; simp only [d]; linarith [this.1, this.2]
  set P := ∏ q ∈ Q, (1 - p q)
  have hP0 : 0 ≤ P := prod_nonneg (fun q hq => by linarith [hp1 q hq])
  have hprodS : ∀ S ⊆ Q, 0 ≤ ∏ q ∈ S, p q := fun S hS => prod_nonneg (fun q hq => hp0 q (hS hq))
  have hPS : ∀ S ⊆ Q, P ≤ ∏ q ∈ Q \ S, (1 - p q) := by
    intro S hS
    show ∏ q ∈ Q, (1 - p q) ≤ _
    rw [← prod_sdiff hS]
    have h1 : ∏ q ∈ S, (1 - p q) ≤ 1 := by
      calc ∏ q ∈ S, (1 - p q) ≤ ∏ _q ∈ S, (1 : ℝ) :=
            prod_le_prod₀ (fun q hq => by linarith [hp1 q (hS hq)]) (fun q hq => by linarith [hp0 q (hS hq)])
        _ = 1 := by simp
    have h0 : 0 ≤ ∏ q ∈ Q \ S, (1 - p q) := prod_nonneg (fun q hq => by linarith [hp1 q (mem_sdiff.mp hq).1])
    nlinarith [prod_nonneg (fun q (hq : q ∈ S) => show (0:ℝ) ≤ 1 - p q by linarith [hp1 q (hS hq)])]
  have h1 : ∑ T ∈ Q.powersetCard (m + 1), ∏ q ∈ T, p q ≤
      ∑ T ∈ Q.powersetCard (m + 1), (∏ q ∈ T, p q) * ∑ S ∈ T.powerset, d S := by
    apply sum_le_sum; intro T hT
    rw [mem_powersetCard] at hT
    exact le_mul_of_one_le_right (hprodS T hT.1) (sum_gap_ge_one m lp lm Q hsand T hT.1 hT.2)
  have h2 : ∑ T ∈ Q.powersetCard (m + 1), (∏ q ∈ T, p q) * ∑ S ∈ T.powerset, d S =
      ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
        d S * ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := Q.powerset.filter (fun S => S.card ≤ m + 1))
      (s' := fun S => (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T))]
    · apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _; ring
    · intro T S
      simp only [mem_powersetCard, mem_powerset, mem_filter]
      constructor
      · rintro ⟨⟨hTQ, hTc⟩, hST⟩
        exact ⟨⟨⟨hTQ, hTc⟩, hST⟩, hST.trans hTQ, hTc ▸ card_le_card hST⟩
      · rintro ⟨⟨⟨hTQ, hTc⟩, hST⟩, _, _⟩; exact ⟨⟨hTQ, hTc⟩, hST⟩
  have h3 : ∀ S ⊆ Q, ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q ≤
      (∏ q ∈ S, p q) * ∏ q ∈ Q, (1 + p q) := by
    intro S hS
    rw [prod_one_add, mul_sum]
    calc ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q
        = ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), (∏ q ∈ S, p q) * ∏ q ∈ T \ S, p q := by
          apply sum_congr rfl; intro T hT
          rw [mem_filter] at hT
          rw [mul_comm, prod_sdiff hT.2]
      _ = ∑ U ∈ ((Q.powersetCard (m + 1)).filter (fun T => S ⊆ T)).image (fun T => T \ S),
            (∏ q ∈ S, p q) * ∏ q ∈ U, p q := by
          rw [sum_image]
          intro T hT T' hT' h
          simp only [mem_coe, mem_filter] at hT hT'
          simp only at h
          rw [← union_sdiff_of_subset hT.2, ← union_sdiff_of_subset hT'.2, h]
      _ ≤ ∑ U ∈ Q.powerset, (∏ q ∈ S, p q) * ∏ q ∈ U, p q := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro U hU
            rw [mem_image] at hU
            obtain ⟨T, hT, rfl⟩ := hU
            rw [mem_filter, mem_powersetCard] at hT
            exact mem_powerset.mpr (sdiff_subset.trans hT.1.1)
          · intro U hU _
            exact mul_nonneg (hprodS S hS) (hprodS U (mem_powerset.mp hU))
  have hE : ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S ≤
      ∑ X ∈ Q.powerset, μ X * d X := by
    calc ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S
        ≤ ∑ S ∈ Q.powerset, d S * μ S :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun X hX _ => mul_nonneg (hd0 X (mem_powerset.mp hX)) (hμ0 X (mem_powerset.mp hX)))
      _ = _ := by apply sum_congr rfl; intro X _; ring
  have h4 : ∀ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
      (1 / 2) * P * (d S * ((∏ q ∈ S, p q) * ∏ q ∈ Q, (1 + p q))) ≤
        (∏ q ∈ Q, (1 + p q)) * (d S * μ S) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    have hpat' := hpat S hS.1 hS.2
    have hP' := hPS S hS.1
    have hdS := hd0 S hS.1
    have hpS := hprodS S hS.1
    have h1p : 0 ≤ ∏ q ∈ Q, (1 + p q) := prod_nonneg (fun q hq => by linarith [hp0 q hq])
    have : (1 / 2) * P * (∏ q ∈ S, p q) ≤ μ S := by
      calc (1 / 2) * P * (∏ q ∈ S, p q) ≤ (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) := by
            nlinarith
        _ ≤ μ S := hpat'
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hdS h1p)
    nlinarith
  calc (1 / 2) * P * ∑ T ∈ Q.powersetCard (m + 1), ∏ q ∈ T, p q
      ≤ (1 / 2) * P * ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
          d S * ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 / 2) * P * ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
          d S * ((∏ q ∈ S, p q) * ∏ q ∈ Q, (1 + p q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro S hS
        rw [mem_filter, mem_powerset] at hS
        exact mul_le_mul_of_nonneg_left (h3 S hS.1) (hd0 S hS.1)
    _ = ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
          (1 / 2) * P * (d S * ((∏ q ∈ S, p q) * ∏ q ∈ Q, (1 + p q))) := by rw [mul_sum]
    _ ≤ ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), (∏ q ∈ Q, (1 + p q)) * (d S * μ S) :=
        sum_le_sum h4
    _ = (∏ q ∈ Q, (1 + p q)) * ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (prod_nonneg (fun q hq => by linarith [hp0 q hq]))

end E7.Aperture
