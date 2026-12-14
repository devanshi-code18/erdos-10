import E3.HUStep

/-!
# Theorem 10.20 (3b), upper half: the touching weight and the iteration

* `touch_sum_le`: `∑_{p ∈ D} 1/p ≤ |I(q)| C (1 + log log X)/(Y - 1)` for tests `p ≤ X` touching
  `I(q)` (from `TouchWeight`).
* `card_bigPrimes_le`: `|I(q)| ≤ log(ord_q 2)/log 2`.
* `iterate_upper`: iterating `x_{T ∪ {q}} ≤ (1 - α_q) x_T + e_q` over a finite set.
-/

namespace E3

namespace HU

open Finset

lemma ord2_dvd_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ord2 p ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold ord2
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
  exact hp2 this

lemma mod_eq_one_of_dvd_ord {p ℓ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : 2 ≤ ℓ) (h : ℓ ∣ ord2 p) :
    p % ℓ = 1 := by
  obtain ⟨c, hc⟩ := h.trans (ord2_dvd_sub_one hp hp2)
  have h2 : p = ℓ * c + 1 := by have := hp.one_le; omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **Touching weight.** -/
lemma touch_sum_le (hTW : TouchWeight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y X : ℝ) (q : ℕ) (D : Finset ℕ), 1 < Y → 3 ≤ X →
      (∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ X ∧ touches Y q p) →
      ∑ p ∈ D, (1 : ℝ) / p ≤ (bigPrimes Y q).card * (C * (1 + Real.log (Real.log X)) / (Y - 1)) := by
  obtain ⟨C, hC⟩ := hTW
  refine ⟨max C 0, le_max_right _ _, fun Y X q D hY hX hD => ?_⟩
  have hlog : 0 < 1 + Real.log (Real.log X) := by
    have h1 : 1 < Real.log X := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have := Real.log_pos h1
    linarith
  -- each p is counted under some ℓ
  have h1 : ∑ p ∈ D, (1 : ℝ) / p ≤ ∑ p ∈ D, ∑ ℓ ∈ bigPrimes Y q, if ℓ ∣ ord2 p then (1 : ℝ) / p else 0 := by
    apply sum_le_sum
    intro p hp
    obtain ⟨ℓ, hℓ, hdvd⟩ := (hD p hp).2.2.2
    calc (1 : ℝ) / p = if ℓ ∣ ord2 p then (1 : ℝ) / p else 0 := by rw [if_pos hdvd]
      _ ≤ ∑ ℓ ∈ bigPrimes Y q, if ℓ ∣ ord2 p then (1 : ℝ) / p else 0 :=
          single_le_sum (f := fun ℓ => if ℓ ∣ ord2 p then (1 : ℝ) / p else 0)
            (fun _ _ => by split_ifs <;> positivity) hℓ
  rw [sum_comm] at h1
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro ℓ hℓ
  simp only [bigPrimes, mem_filter, Nat.mem_primeFactors] at hℓ
  have hℓp := hℓ.1.1
  have hYℓ : Y - 1 ≤ (ℓ : ℝ) - 1 := by linarith [hℓ.2]
  have hsub : ∑ p ∈ D, (if ℓ ∣ ord2 p then (1 : ℝ) / p else 0)
      ≤ ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpp, hp2, hpX, _⟩ := hD p hp.1
      simp only [mem_filter, mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hpX), hpp, mod_eq_one_of_dvd_ord hpp hp2 hℓp.two_le hp.2⟩
    · intro _ _ _; positivity
  refine hsub.trans ((hC ℓ X hℓp hX).trans ?_)
  have hY1 : 0 < Y - 1 := by linarith
  calc C * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1)
      ≤ max C 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog.le
    _ ≤ max C 0 * (1 + Real.log (Real.log X)) / (Y - 1) :=
        div_le_div_of_nonneg_left (by positivity) hY1 hYℓ

/-- `|I(q)| ≤ log(ord_q 2)/log 2`. -/
lemma card_bigPrimes_le (Y : ℝ) (q : ℕ) (hd : ord2 q ≠ 0) :
    ((bigPrimes Y q).card : ℝ) ≤ Real.log (ord2 q) / Real.log 2 := by
  have h1 : 2 ^ (bigPrimes Y q).card ≤ ord2 q := by
    calc 2 ^ (bigPrimes Y q).card = ∏ _ℓ ∈ bigPrimes Y q, 2 := by rw [prod_const]
      _ ≤ ∏ ℓ ∈ bigPrimes Y q, ℓ := by
          apply prod_le_prod' ; intro ℓ hℓ
          simp only [bigPrimes, mem_filter, Nat.mem_primeFactors] at hℓ
          exact hℓ.1.1.two_le
      _ ≤ ord2 q := by
          apply Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
          calc ∏ ℓ ∈ bigPrimes Y q, ℓ ∣ ∏ ℓ ∈ (ord2 q).primeFactors, ℓ :=
                prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
            _ ∣ ord2 q := Nat.prod_primeFactors_dvd _
  have h2 : (2 : ℝ) ^ (bigPrimes Y q).card ≤ ord2 q := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact h3

/-- **Iteration.** If for every `T ⊆ G` and `q ∈ G ∖ T`, `x (insert q T) ≤ (1 - α q) x T + e q`
with `0 ≤ 1 - α q ≤ 1`, `e q ≥ 0`, then `x G ≤ ∏_{q∈G} (1 - α q) · x ∅ + ∑_{q∈G} e q`. -/
lemma iterate_upper (G : Finset ℕ) (x : Finset ℕ → ℝ) (α e : ℕ → ℝ)
    (hα0 : ∀ q ∈ G, 0 ≤ 1 - α q) (hα1 : ∀ q ∈ G, 1 - α q ≤ 1) (he : ∀ q ∈ G, 0 ≤ e q)
    (hstep : ∀ T ⊆ G, ∀ q ∈ G, q ∉ T → x (insert q T) ≤ (1 - α q) * x T + e q) :
    x G ≤ (∏ q ∈ G, (1 - α q)) * x ∅ + ∑ q ∈ G, e q := by
  have key : ∀ T ⊆ G, x T ≤ (∏ q ∈ T, (1 - α q)) * x ∅ + ∑ q ∈ T, e q := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have haG : a ∈ G := hT (mem_insert_self a T)
      have hTG : T ⊆ G := (subset_insert a T).trans hT
      have h1 := hstep T hTG a haG ha
      have h2 := ih hTG
      rw [prod_insert ha, sum_insert ha]
      have h3 : (1 - α a) * x T ≤ (1 - α a) * ((∏ q ∈ T, (1 - α q)) * x ∅ + ∑ q ∈ T, e q) :=
        mul_le_mul_of_nonneg_left h2 (hα0 a haG)
      have h4 : (1 - α a) * ∑ q ∈ T, e q ≤ ∑ q ∈ T, e q := by
        have : 0 ≤ ∑ q ∈ T, e q := sum_nonneg (fun q hq => he q (hTG hq))
        nlinarith [hα1 a haG]
      nlinarith
  exact key G (subset_refl _)

end HU

end E3
