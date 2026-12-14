import Mathlib

/-!
# Binary weight (number of ones in the binary expansion)

`wt n` is the number of ones of `n` in base 2 (`wt_eq_digits_sum`: it equals the digit sum
`(Nat.digits 2 n).sum`).
-/

namespace E4

/-- number of ones in the binary expansion of `n` -/
def wt : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + wt ((n + 1) / 2)
decreasing_by omega

lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_def (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases n with _ | n
  · simp [wt]
  · rw [wt]

lemma wt_two_mul_add (s b : ℕ) (hb : b < 2) : wt (2 * s + b) = b + wt s := by
  rw [wt_def]
  have h1 : (2 * s + b) % 2 = b := by omega
  have h2 : (2 * s + b) / 2 = s := by omega
  rw [h1, h2]

/-- the binary digits of `2^l s + r` (`r < 2^l`) are those of `r` followed by those of `s` -/
lemma wt_two_pow_mul_add (l : ℕ) : ∀ s r : ℕ, r < 2 ^ l → wt (2 ^ l * s + r) = wt s + wt r := by
  induction l with
  | zero => intro s r hr; simp at hr; subst hr; simp [wt_zero]
  | succ l ih =>
    intro s r hr
    have e : 2 ^ (l + 1) * s + r = 2 * (2 ^ l * s + r / 2) + r % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod r 2; nlinarith
    rw [e, wt_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)), ih s (r / 2) (by
      rw [pow_succ] at hr; omega)]
    conv_rhs => rw [wt_def r]
    ring

lemma wt_eq_digits_sum (n : ℕ) : wt n = (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wt_zero]
    · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, ← ih (n / 2) (by omega), wt_def]

/-- complement: for `p < 2^L`, `wt (2^L - 1 - p) + wt p = L` -/
lemma wt_compl (L : ℕ) : ∀ p : ℕ, p < 2 ^ L → wt (2 ^ L - 1 - p) + wt p = L := by
  induction L with
  | zero => intro p hp; simp at hp; subst hp; simp [wt_zero]
  | succ L ih =>
    intro p hp
    have hp' : p / 2 < 2 ^ L := by rw [pow_succ] at hp; omega
    have e : 2 ^ (L + 1) - 1 - p = 2 * (2 ^ L - 1 - p / 2) + (1 - p % 2) := by
      rw [pow_succ]; have := Nat.div_add_mod p 2; have := Nat.mod_lt p (show 2 > 0 by norm_num)
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
    rw [e, wt_two_mul_add _ _ (by omega), wt_def p]
    have := ih (p / 2) hp'
    have := Nat.mod_lt p (show 2 > 0 by norm_num)
    omega

lemma wt_le (L p : ℕ) (hp : p < 2 ^ L) : wt p ≤ L := by
  have := wt_compl L p hp; omega

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ s ∈ Finset.range (2 * N), f s = ∑ t ∈ Finset.range N, (f (2 * t) + f (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

/-- `#{s < 2^L : wt s = k} = C(L, k)` -/
theorem card_wt_eq (L : ℕ) : ∀ k : ℕ,
    ((Finset.range (2 ^ L)).filter (fun s => wt s = k)).card = L.choose k := by
  induction L with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [Finset.filter_singleton, wt_zero]
    · simp [Finset.filter_singleton, wt_zero]
  | succ L ih =>
    intro k
    rw [Finset.card_filter, pow_succ, mul_comm, sum_range_two_mul]
    have h0 : ∀ t, wt (2 * t) = wt t := fun t => by simpa using wt_two_mul_add t 0 (by norm_num)
    have h1 : ∀ t, wt (2 * t + 1) = 1 + wt t := fun t => wt_two_mul_add t 1 (by norm_num)
    simp only [h0, h1]
    rw [Finset.sum_add_distrib]
    rcases k with _ | k
    · have : ∀ t, (if 1 + wt t = 0 then 1 else 0) = 0 := fun t => by simp
      simp only [this, Finset.sum_const_zero, add_zero]
      rw [← Finset.card_filter, ih 0]; simp
    · have : ∀ t, (if 1 + wt t = k + 1 then 1 else 0) = (if wt t = k then 1 else 0) := by
        intro t; congr 1; apply propext; omega
      simp only [this]
      rw [← Finset.card_filter, ← Finset.card_filter, ih, ih, Nat.choose_succ_succ', add_comm]

/-- `#{r < 2^l : wt r > T} = Σ_{T < j ≤ l} C(l, j)` -/
theorem card_wt_gt (l T : ℕ) :
    ((Finset.range (2 ^ l)).filter (fun r => T < wt r)).card =
      ∑ j ∈ (Finset.range (l + 1)).filter (fun j => T < j), l.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := wt) (t := (Finset.range (l + 1)).filter (fun j => T < j))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [← card_wt_eq l j, Finset.filter_filter]
    congr 1; apply Finset.filter_congr; intro r _; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr ⊢
    exact ⟨by have := wt_le l r hr.1; omega, hr.2⟩

end E4
