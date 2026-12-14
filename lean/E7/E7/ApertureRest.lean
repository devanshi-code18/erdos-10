import E7.ApertureCore

/-!
# E7 / Proposition `prop:barriers-aperture`: the remaining combinatorics (corrected constant)

* `esym_le_pow`: `e_n(p) ≤ (Σp)^n`; `esym_lower`: `n!·e_n(p) ≥ λ^n − C(n,2)·(Σp²)·λ^{n−2}`;
* `prod_one_sub_ge`: `Π(1−p) ≥ 1 − Σp`;
* `aperture_core2` (`Σp ≤ 1`): `½ Π_Q(1−p)·e_{m+1}(p) ≤ E(w^+ − w^-)` (the paper's weighting argument);
* `aperture_bound`: with `p_q ≤ δ`, `λ = Σ_Q p ≤ 1`:
  `E(w^+ − w^-) ≥ ½ (1 − λ) (λ^{m+1} − C(m+1,2) δ λ^m)/(m+1)!`.
As `H → ∞` (`δ = max 1/q → 0`, `λ → λ₀ = log(17/16)`) this is `(1 − λ₀) λ₀^{m+1}/(2(m+1)!) + o(1)`; the
paper's constant `λ₀^{m+1}/(2(m+1)!)` misses the factor `1 − λ₀` (or `e^{−λ₀}`) from the primes of `Q` outside
`T` (reported to the coordinator). The pattern input (from Bourgain's bound) stays a hypothesis.
-/

open Finset BigOperators

namespace E7.Aperture

variable {α : Type*} [DecidableEq α]

/-- the elementary symmetric sum `e_n(p)` over `Q` -/
def esym (n : ℕ) (Q : Finset α) (p : α → ℝ) : ℝ := ∑ T ∈ Q.powersetCard n, ∏ q ∈ T, p q

lemma esym_zero (Q : Finset α) (p : α → ℝ) : esym 0 Q p = 1 := by simp [esym]

lemma esym_one (Q : Finset α) (p : α → ℝ) : esym 1 Q p = ∑ q ∈ Q, p q := by
  unfold esym; rw [powersetCard_one, sum_map]; simp

lemma esym_empty (n : ℕ) (p : α → ℝ) : esym (n + 1) ∅ p = 0 := by
  unfold esym; rw [powersetCard_eq_empty.mpr (by simp)]; simp

lemma esym_insert (n : ℕ) (a : α) (s : Finset α) (ha : a ∉ s) (p : α → ℝ) :
    esym (n + 1) (insert a s) p = esym (n + 1) s p + p a * esym n s p := by
  unfold esym
  rw [powersetCard_succ_insert ha, sum_union, sum_image]
  · congr 1; rw [mul_sum]; apply sum_congr rfl; intro T hT
    rw [prod_insert (fun h => ha ((mem_powersetCard.mp hT).1 h))]
  · intro T hT T' hT' h
    simp only [mem_coe, mem_powersetCard] at hT hT'
    have h1 : a ∉ T := fun h => ha (hT.1 h)
    have h2 : a ∉ T' := fun h => ha (hT'.1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro T hT hT'
    rw [mem_image] at hT'
    obtain ⟨U, _, rfl⟩ := hT'
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self a U))

/-- `e_n(p) ≤ (Σp)^n` -/
theorem esym_le_pow (p : α → ℝ) (s : Finset α) (hp : ∀ q ∈ s, 0 ≤ p q) :
    ∀ n, esym n s p ≤ (∑ q ∈ s, p q) ^ n := by
  induction s using Finset.induction_on with
  | empty => intro n; cases n with
    | zero => simp [esym_zero]
    | succ n => rw [esym_empty]; simp
  | insert a s ha ih =>
    have hp' : ∀ q ∈ s, 0 ≤ p q := fun q hq => hp q (mem_insert_of_mem hq)
    have hpa : 0 ≤ p a := hp a (mem_insert_self a s)
    have ih' := ih hp'
    have hl : 0 ≤ ∑ q ∈ s, p q := sum_nonneg hp'
    intro n; cases n with
    | zero => simp [esym_zero]
    | succ n =>
      rw [esym_insert n a s ha, sum_insert ha]
      have e0 : 0 ≤ esym n s p := by
        unfold esym; exact sum_nonneg (fun T hT => prod_nonneg (fun q hq => hp' q ((mem_powersetCard.mp hT).1 hq)))
      have h1 := ih' (n + 1)
      have h2 := ih' n
      have h3 : (∑ q ∈ s, p q) ^ n ≤ (p a + ∑ q ∈ s, p q) ^ n := pow_le_pow_left₀ hl (by linarith) n
      calc esym (n + 1) s p + p a * esym n s p ≤ (∑ q ∈ s, p q) ^ (n + 1) + p a * (∑ q ∈ s, p q) ^ n := by
            nlinarith
        _ ≤ (p a + ∑ q ∈ s, p q) * (p a + ∑ q ∈ s, p q) ^ n := by
            rw [pow_succ]; nlinarith [pow_nonneg hl n]
        _ = (p a + ∑ q ∈ s, p q) ^ (n + 1) := by rw [pow_succ]; ring

lemma bern_pow (l x : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) : ∀ n : ℕ, l ^ (n + 1) + (n + 1) * x * l ^ n ≤ (l + x) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := bern_pow l x hl hx n
    have h0 : 0 ≤ l ^ n := pow_nonneg hl n
    calc l ^ (n + 2) + ((n + 1 : ℕ) + 1 : ℝ) * x * l ^ (n + 1)
        ≤ (l + x) * (l ^ (n + 1) + (n + 1) * x * l ^ n) := by
          push_cast; rw [pow_succ, pow_succ l n]; nlinarith [mul_nonneg (mul_nonneg hx hx) h0]
      _ ≤ (l + x) * (l + x) ^ (n + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (l + x) ^ (n + 1 + 1) := by rw [pow_succ]; ring

lemma taylor_pow (l x : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) :
    ∀ n : ℕ, (l + x) ^ (n + 2) ≤ l ^ (n + 2) + (n + 2) * x * l ^ (n + 1) + ((n + 2).choose 2 : ℝ) * x ^ 2 * (l + x) ^ n
  | 0 => by simp; ring_nf; rfl
  | n + 1 => by
    have ih := taylor_pow l x hl hx n
    have hc : ((n + 1 + 2).choose 2 : ℝ) = ((n + 2).choose 2 : ℝ) + (n + 2) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring
    have h1 : l ^ (n + 1) ≤ (l + x) ^ (n + 1) := pow_le_pow_left₀ hl (by linarith) _
    have h0 : 0 ≤ (l + x) ^ n := pow_nonneg (by linarith) n
    have hcn : (0 : ℝ) ≤ ((n + 2).choose 2 : ℝ) := Nat.cast_nonneg _
    calc (l + x) ^ (n + 1 + 2) = (l + x) * (l + x) ^ (n + 2) := by rw [show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ]; ring
      _ ≤ (l + x) * (l ^ (n + 2) + (n + 2) * x * l ^ (n + 1) + ((n + 2).choose 2 : ℝ) * x ^ 2 * (l + x) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = l ^ (n + 3) + (n + 3) * x * l ^ (n + 2) + (n + 2) * x ^ 2 * l ^ (n + 1) +
            ((n + 2).choose 2 : ℝ) * x ^ 2 * (l + x) ^ (n + 1) := by ring
      _ ≤ l ^ (n + 1 + 2) + ((n + 1 : ℕ) + 2) * x * l ^ (n + 1 + 1) + ((n + 1 + 2).choose 2 : ℝ) * x ^ 2 * (l + x) ^ (n + 1) := by
          rw [hc]; push_cast
          have : (n + 2 : ℝ) * x ^ 2 * l ^ (n + 1) ≤ (n + 2 : ℝ) * x ^ 2 * (l + x) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          nlinarith

/-- `n!·e_n(p) ≥ λ^n − C(n,2)(Σp²)λ^{n−2}` -/
theorem esym_lower (p : α → ℝ) (s : Finset α) (hp : ∀ q ∈ s, 0 ≤ p q) :
    ∀ n, (∑ q ∈ s, p q) ^ n - (n.choose 2 : ℝ) * (∑ q ∈ s, p q ^ 2) * (∑ q ∈ s, p q) ^ (n - 2) ≤
      n.factorial * esym n s p := by
  induction s using Finset.induction_on with
  | empty => intro n; cases n with
    | zero => simp [esym_zero]
    | succ n => rw [esym_empty]; simp
  | insert a s ha ih =>
    have hp' : ∀ q ∈ s, 0 ≤ p q := fun q hq => hp q (mem_insert_of_mem hq)
    have x0 : 0 ≤ p a := hp a (mem_insert_self a s)
    have ih' := ih hp'
    set l := ∑ q ∈ s, p q
    set S2 := ∑ q ∈ s, p q ^ 2
    have hl : 0 ≤ l := sum_nonneg hp'
    have hS2 : 0 ≤ S2 := sum_nonneg (fun q _ => sq_nonneg _)
    intro n
    rcases n with _ | _ | n
    · simp [esym_zero]
    · rw [esym_one]; simp
    · rw [esym_insert (n + 1) a s ha, sum_insert ha, sum_insert ha]
      have i2 := ih' (n + 2)
      have i1 := ih' (n + 1)
      simp only [show n + 2 - 2 = n by omega] at i2 ⊢
      have hT := taylor_pow l (p a) hl x0 n
      -- `C(n+2,2) λ^n + (n+2) C(n+1,2) x λ^{n−1} ≤ C(n+2,2) (λ+x)^n`
      have hB : ((n + 2).choose 2 : ℝ) * l ^ n + (n + 2) * ((n + 1).choose 2 : ℝ) * p a * l ^ (n + 1 - 2) ≤
          ((n + 2).choose 2 : ℝ) * (l + p a) ^ n := by
        rcases n with _ | n
        · simp
        · have hb := bern_pow l (p a) hl x0 n
          have hc : ((n + 1 + 2).choose 2 : ℝ) * (n + 1) = (n + 1 + 2) * ((n + 1 + 1).choose 2 : ℝ) := by
            rw [Nat.cast_choose_two, Nat.cast_choose_two]; push_cast; ring
          simp only [show n + 1 + 1 - 2 = n by omega]
          have hcn : (0 : ℝ) ≤ ((n + 1 + 2).choose 2 : ℝ) := Nat.cast_nonneg _
          calc ((n + 1 + 2).choose 2 : ℝ) * l ^ (n + 1) + (↑(n + 1) + 2) * ((n + 1 + 1).choose 2 : ℝ) * p a * l ^ n
              = ((n + 1 + 2).choose 2 : ℝ) * (l ^ (n + 1) + (n + 1) * p a * l ^ n) := by
                push_cast; rw [mul_add]; congr 1; linear_combination (p a * l ^ n) * hc.symm
            _ ≤ ((n + 1 + 2).choose 2 : ℝ) * (l + p a) ^ (n + 1) := mul_le_mul_of_nonneg_left hb hcn
      have hfac : ((n + 2).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have e1 : 0 ≤ (n + 2 : ℝ) * p a := by positivity
      have i1' := mul_le_mul_of_nonneg_left i1 e1
      have hBS := mul_le_mul_of_nonneg_left hB hS2
      rw [hfac] at i2
      rw [hfac, add_comm (p a) l]
      push_cast at i1' i2 hT hBS ⊢
      nlinarith

/-- `Π(1 − p) ≥ 1 − Σp` -/
theorem prod_one_sub_ge (p : α → ℝ) (s : Finset α) (hp0 : ∀ q ∈ s, 0 ≤ p q) (hp1 : ∀ q ∈ s, p q ≤ 1) :
    1 - ∑ q ∈ s, p q ≤ ∏ q ∈ s, (1 - p q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun q hq => hp0 q (mem_insert_of_mem hq)) (fun q hq => hp1 q (mem_insert_of_mem hq))
    have h0 := hp0 a (mem_insert_self a s)
    have h1 := hp1 a (mem_insert_self a s)
    have hs : 0 ≤ ∑ q ∈ s, p q := sum_nonneg (fun q hq => hp0 q (mem_insert_of_mem hq))
    have hP : 0 ≤ ∏ q ∈ s, (1 - p q) := prod_nonneg (fun q hq => by linarith [hp1 q (mem_insert_of_mem hq)])
    nlinarith

/-- **the weighting argument** with `Σp ≤ 1`: `½ Π_Q(1−p) · e_{m+1}(p) ≤ E(w^+ − w^-)` -/
theorem aperture_core2 (m : ℕ) (lp lm : Finset α → ℝ) (Q : Finset α) (p : α → ℝ)
    (hp0 : ∀ q ∈ Q, 0 ≤ p q) (hp1 : ∀ q ∈ Q, p q ≤ 1) (hlam : ∑ q ∈ Q, p q ≤ 1)
    (μ : Finset α → ℝ) (hμ0 : ∀ X ⊆ Q, 0 ≤ μ X)
    (hpat : ∀ S ⊆ Q, S.card ≤ m + 1 → (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) ≤ μ S)
    (hsand : ∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X) :
    (1 / 2) * (∏ q ∈ Q, (1 - p q)) * esym (m + 1) Q p ≤
      ∑ X ∈ Q.powerset, μ X * (wt m lp X - wt m lm X) := by
  unfold esym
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
  -- the improved inner bound: `Σ_{T ⊇ S} Π_T p ≤ Π_S p · e_{m+1−|S|}(p) ≤ Π_S p`
  have h3 : ∀ S ⊆ Q, S.card ≤ m + 1 → ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q ≤
      ∏ q ∈ S, p q := by
    intro S hS hSc
    have hl0 : 0 ≤ ∑ q ∈ Q, p q := sum_nonneg hp0
    have he : esym (m + 1 - S.card) Q p ≤ 1 :=
      (esym_le_pow p Q hp0 _).trans (pow_le_one₀ hl0 hlam)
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
      _ ≤ ∑ U ∈ Q.powersetCard (m + 1 - S.card), (∏ q ∈ S, p q) * ∏ q ∈ U, p q := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro U hU
            rw [mem_image] at hU
            obtain ⟨T, hT, rfl⟩ := hU
            rw [mem_filter, mem_powersetCard] at hT
            rw [mem_powersetCard]
            exact ⟨sdiff_subset.trans hT.1.1, by rw [card_sdiff_of_subset hT.2, hT.1.2]⟩
          · intro U hU _
            exact mul_nonneg (hprodS S hS) (hprodS U (mem_powersetCard.mp hU).1)
      _ = (∏ q ∈ S, p q) * esym (m + 1 - S.card) Q p := by rw [esym, mul_sum]
      _ ≤ ∏ q ∈ S, p q := mul_le_of_le_one_right (hprodS S hS) he
  have hE : ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S ≤
      ∑ X ∈ Q.powerset, μ X * d X := by
    calc ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S
        ≤ ∑ S ∈ Q.powerset, d S * μ S :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun X hX _ => mul_nonneg (hd0 X (mem_powerset.mp hX)) (hμ0 X (mem_powerset.mp hX)))
      _ = _ := by apply sum_congr rfl; intro X _; ring
  have h4 : ∀ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
      (1 / 2) * P * (d S * ∏ q ∈ S, p q) ≤ d S * μ S := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    have hpat' := hpat S hS.1 hS.2
    have hP' := hPS S hS.1
    have hdS := hd0 S hS.1
    have hpS := hprodS S hS.1
    have : (1 / 2) * P * (∏ q ∈ S, p q) ≤ μ S := by
      calc (1 / 2) * P * (∏ q ∈ S, p q) ≤ (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) := by
            nlinarith
        _ ≤ μ S := hpat'
    nlinarith [mul_le_mul_of_nonneg_left this hdS]
  calc (1 / 2) * P * ∑ T ∈ Q.powersetCard (m + 1), ∏ q ∈ T, p q
      ≤ (1 / 2) * P * ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1),
          d S * ∑ T ∈ (Q.powersetCard (m + 1)).filter (fun T => S ⊆ T), ∏ q ∈ T, p q := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 / 2) * P * ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * ∏ q ∈ S, p q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro S hS
        rw [mem_filter, mem_powerset] at hS
        exact mul_le_mul_of_nonneg_left (h3 S hS.1 hS.2) (hd0 S hS.1)
    _ = ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), (1 / 2) * P * (d S * ∏ q ∈ S, p q) := by
        rw [mul_sum]
    _ ≤ ∑ S ∈ Q.powerset.filter (fun S => S.card ≤ m + 1), d S * μ S := sum_le_sum h4
    _ ≤ _ := hE

/-- **Proposition `prop:barriers-aperture`**, corrected constant, modulo the pattern input: with `p_q ≤ δ`
and `λ = Σ_Q p ≤ 1`, `E(w^+ − w^-) ≥ ½(1 − λ)(λ^{m+1} − C(m+1,2) δ λ^m)/(m+1)!` -/
theorem aperture_bound (m : ℕ) (lp lm : Finset α → ℝ) (Q : Finset α) (p : α → ℝ) (δ : ℝ)
    (hp0 : ∀ q ∈ Q, 0 ≤ p q) (hpδ : ∀ q ∈ Q, p q ≤ δ) (hδ1 : δ ≤ 1) (hlam : ∑ q ∈ Q, p q ≤ 1)
    (μ : Finset α → ℝ) (hμ0 : ∀ X ⊆ Q, 0 ≤ μ X)
    (hpat : ∀ S ⊆ Q, S.card ≤ m + 1 → (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) ≤ μ S)
    (hsand : ∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X) :
    (1 / 2) * (1 - ∑ q ∈ Q, p q) *
        (((∑ q ∈ Q, p q) ^ (m + 1) - ((m + 1).choose 2 : ℝ) * δ * (∑ q ∈ Q, p q) ^ m) / (m + 1).factorial) ≤
      ∑ X ∈ Q.powerset, μ X * (wt m lp X - wt m lm X) := by
  have hp1 : ∀ q ∈ Q, p q ≤ 1 := fun q hq => (hpδ q hq).trans hδ1
  have hcore := aperture_core2 m lp lm Q p hp0 hp1 hlam μ hμ0 hpat hsand
  set l := ∑ q ∈ Q, p q
  have hl0 : 0 ≤ l := sum_nonneg hp0
  have hS2 : ∑ q ∈ Q, p q ^ 2 ≤ δ * l := by
    rw [mul_sum]; apply sum_le_sum; intro q hq
    rw [sq]; exact mul_le_mul_of_nonneg_right (hpδ q hq) (hp0 q hq)
  have hlow := esym_lower p Q hp0 (m + 1)
  simp only [show m + 1 - 2 = m - 1 by omega] at hlow
  have hfac : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  -- `C(m+1,2) Σp² λ^{m−1} ≤ C(m+1,2) δ λ^m`
  have hlow' : l ^ (m + 1) - ((m + 1).choose 2 : ℝ) * δ * l ^ m ≤ (m + 1).factorial * esym (m + 1) Q p := by
    refine le_trans ?_ hlow
    rcases m with _ | m
    · simp [l]
    · simp only [show m + 1 - 1 = m by omega]
      have hc : (0 : ℝ) ≤ ((m + 1 + 1).choose 2 : ℝ) := Nat.cast_nonneg _
      have : ((m + 1 + 1).choose 2 : ℝ) * (∑ q ∈ Q, p q ^ 2) * l ^ m ≤ ((m + 1 + 1).choose 2 : ℝ) * δ * l ^ (m + 1) := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS2 (pow_nonneg hl0 m)) hc
        nlinarith
      linarith
  have hesym : (l ^ (m + 1) - ((m + 1).choose 2 : ℝ) * δ * l ^ m) / (m + 1).factorial ≤ esym (m + 1) Q p := by
    rw [div_le_iff₀ hfac]; linarith
  have hprod := prod_one_sub_ge p Q hp0 hp1
  have he0 : 0 ≤ esym (m + 1) Q p := by
    unfold esym; exact sum_nonneg (fun T hT => prod_nonneg (fun q hq => hp0 q ((mem_powersetCard.mp hT).1 hq)))
  have h1l : 0 ≤ 1 - l := by linarith
  calc (1 / 2) * (1 - l) * ((l ^ (m + 1) - ((m + 1).choose 2 : ℝ) * δ * l ^ m) / (m + 1).factorial)
      ≤ (1 / 2) * (1 - l) * esym (m + 1) Q p := mul_le_mul_of_nonneg_left hesym (by positivity)
    _ ≤ (1 / 2) * (∏ q ∈ Q, (1 - p q)) * esym (m + 1) Q p := by
        apply mul_le_mul_of_nonneg_right _ he0; linarith
    _ ≤ _ := hcore

/-- the probability that all primes of `S` are hit -/
def hitP (μ : Finset α → ℝ) (Q S : Finset α) : ℝ := ∑ X ∈ Q.powerset.filter (fun X => S ⊆ X), μ X

/-- **pattern input from equidistribution** (Bonferroni): if the hit probabilities of all sets of at most `m+2`
primes are within a factor `1 ± ε` of the product values, then "exactly `S` hit" (`|S| ≤ m+1`) has probability
`≥ Π_S p · ((1−ε) − (1+ε) Σ_{Q∖S} p)` -/
theorem exact_ge (m : ℕ) (Q : Finset α) (p : α → ℝ) (μ : Finset α → ℝ) (ε : ℝ)
    (hμ0 : ∀ X ⊆ Q, 0 ≤ μ X) (hp0 : ∀ q ∈ Q, 0 ≤ p q)
    (heq : ∀ S ⊆ Q, S.card ≤ m + 2 → (1 - ε) * ∏ q ∈ S, p q ≤ hitP μ Q S ∧ hitP μ Q S ≤ (1 + ε) * ∏ q ∈ S, p q)
    (S : Finset α) (hS : S ⊆ Q) (hSc : S.card ≤ m + 1) :
    (∏ q ∈ S, p q) * ((1 - ε) - (1 + ε) * ∑ q ∈ Q \ S, p q) ≤ μ S := by
  classical
  set A := (Q.powerset.filter (fun X => S ⊆ X)).erase S
  have hSmem : S ∈ Q.powerset.filter (fun X => S ⊆ X) := by rw [mem_filter, mem_powerset]; exact ⟨hS, le_rfl⟩
  have hsplit : hitP μ Q S = μ S + ∑ X ∈ A, μ X := by
    unfold hitP; rw [← add_sum_erase _ _ hSmem]
  -- union bound
  have hunion : ∑ X ∈ A, μ X ≤ ∑ q ∈ Q \ S, hitP μ Q (insert q S) := by
    have hR : ∑ q ∈ Q \ S, hitP μ Q (insert q S) =
        ∑ X ∈ Q.powerset, ∑ q ∈ Q \ S, (if insert q S ⊆ X then μ X else 0) := by
      unfold hitP; simp_rw [sum_filter]; rw [sum_comm]
    have hL : ∑ X ∈ A, μ X = ∑ X ∈ Q.powerset, (if X ∈ A then μ X else 0) := by
      rw [← sum_filter]; congr 1; ext X
      simp only [mem_filter, mem_powerset, A, mem_erase]; tauto
    rw [hR, hL]
    apply sum_le_sum; intro X hX
    rw [mem_powerset] at hX
    split_ifs with hXA
    · simp only [A, mem_erase, mem_filter, mem_powerset] at hXA
      obtain ⟨hne, _, hSX⟩ := hXA
      have hss : S ⊂ X := ssubset_of_subset_of_ne hSX (Ne.symm hne)
      obtain ⟨q, hqX, hqS⟩ := exists_of_ssubset hss
      have hq : q ∈ Q \ S := mem_sdiff.mpr ⟨hX hqX, hqS⟩
      have : (if insert q S ⊆ X then μ X else 0) = μ X := if_pos (insert_subset hqX hSX)
      calc μ X = (if insert q S ⊆ X then μ X else 0) := this.symm
        _ ≤ ∑ q ∈ Q \ S, (if insert q S ⊆ X then μ X else 0) :=
          single_le_sum (f := fun q => if insert q S ⊆ X then μ X else 0)
            (fun q _ => by split_ifs; exacts [hμ0 X hX, le_rfl]) hq
    · exact sum_nonneg (fun q _ => by split_ifs; exacts [hμ0 X hX, le_rfl])
  -- upper bounds for the larger sets
  have hup : ∀ q ∈ Q \ S, hitP μ Q (insert q S) ≤ (1 + ε) * ((∏ q ∈ S, p q) * p q) := by
    intro q hq
    rw [mem_sdiff] at hq
    have h := (heq (insert q S) (insert_subset hq.1 hS) (by rw [card_insert_of_notMem hq.2]; omega)).2
    rw [prod_insert hq.2] at h; linarith
  have hlow := (heq S hS (by omega)).1
  have hsum : ∑ q ∈ Q \ S, hitP μ Q (insert q S) ≤ (1 + ε) * ((∏ q ∈ S, p q) * ∑ q ∈ Q \ S, p q) := by
    calc ∑ q ∈ Q \ S, hitP μ Q (insert q S) ≤ ∑ q ∈ Q \ S, (1 + ε) * ((∏ q ∈ S, p q) * p q) := sum_le_sum hup
      _ = _ := by rw [← mul_sum, ← mul_sum]
  nlinarith

/-- **Proposition `prop:barriers-aperture`**, corrected constant, from the equidistribution input: if hit
probabilities of sets of `≤ m+2` primes of `Q` are within `1 ± ε` of the product values (`ε ≤ 1/8`; Bourgain's
bound for arbitrary moduli), `p_q ≤ δ ≤ 1` and `λ = Σ_Q p ≤ 1/4`, then
`E(w^+ − w^-) ≥ ½(1 − λ)(λ^{m+1} − C(m+1,2) δ λ^m)/(m+1)!` -/
theorem aperture_equidist (m : ℕ) (lp lm : Finset α → ℝ) (Q : Finset α) (p : α → ℝ) (δ ε : ℝ)
    (hp0 : ∀ q ∈ Q, 0 ≤ p q) (hpδ : ∀ q ∈ Q, p q ≤ δ) (hδ1 : δ ≤ 1) (hlam : ∑ q ∈ Q, p q ≤ 1 / 4)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8)
    (μ : Finset α → ℝ) (hμ0 : ∀ X ⊆ Q, 0 ≤ μ X)
    (heq : ∀ S ⊆ Q, S.card ≤ m + 2 → (1 - ε) * ∏ q ∈ S, p q ≤ hitP μ Q S ∧ hitP μ Q S ≤ (1 + ε) * ∏ q ∈ S, p q)
    (hsand : ∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X) :
    (1 / 2) * (1 - ∑ q ∈ Q, p q) *
        (((∑ q ∈ Q, p q) ^ (m + 1) - ((m + 1).choose 2 : ℝ) * δ * (∑ q ∈ Q, p q) ^ m) / (m + 1).factorial) ≤
      ∑ X ∈ Q.powerset, μ X * (wt m lp X - wt m lm X) := by
  have hp1 : ∀ q ∈ Q, p q ≤ 1 := fun q hq => (hpδ q hq).trans hδ1
  apply aperture_bound m lp lm Q p δ hp0 hpδ hδ1 (by linarith) μ hμ0 _ hsand
  intro S hS hSc
  have h := exact_ge m Q p μ ε hμ0 hp0 heq S hS hSc
  have hsub : ∑ q ∈ Q \ S, p q ≤ 1 / 4 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q hq _ => hp0 q hq)).trans hlam
  have hsub0 : 0 ≤ ∑ q ∈ Q \ S, p q := sum_nonneg (fun q hq => hp0 q (mem_sdiff.mp hq).1)
  have hPS : ∏ q ∈ Q \ S, (1 - p q) ≤ 1 := by
    calc ∏ q ∈ Q \ S, (1 - p q) ≤ ∏ _q ∈ Q \ S, (1 : ℝ) :=
          prod_le_prod₀ (fun q hq => by linarith [hp1 q (mem_sdiff.mp hq).1])
            (fun q hq => by linarith [hp0 q (mem_sdiff.mp hq).1])
      _ = 1 := by simp
  have hpS : 0 ≤ ∏ q ∈ S, p q := prod_nonneg (fun q hq => hp0 q (hS hq))
  have hfac : 1 / 2 ≤ (1 - ε) - (1 + ε) * ∑ q ∈ Q \ S, p q := by nlinarith
  calc (1 / 2) * (∏ q ∈ S, p q) * (∏ q ∈ Q \ S, (1 - p q)) ≤ (1 / 2) * (∏ q ∈ S, p q) * 1 :=
        mul_le_mul_of_nonneg_left hPS (by positivity)
    _ ≤ (∏ q ∈ S, p q) * ((1 - ε) - (1 + ε) * ∑ q ∈ Q \ S, p q) := by nlinarith
    _ ≤ μ S := h

end E7.Aperture
