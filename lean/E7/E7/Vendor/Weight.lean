import Mathlib

/-!
# Binary weight, Lemma 1.1 `lem:weight` and Lemma 5.1 `lem:comp-reduction`

`wt n` is the number of ones in the binary expansion of `n` (`(Nat.digits 2 n).sum`).
* `lem_weight` (Lemma 1.1): `m` is a sum of at most `k` powers of two (repetitions allowed) iff
  `wt m ≤ k`.
* Lemma 5.1 (`odd_reduction`, `even_reduction`, `four_powers_iff`, `five_powers_needs`): the
  reduction used by the programs, with `R k n` = "`n` is represented at budget `k`"
  (`n = p + t`, `p ≤ n` prime, `wt t ≤ k`) and `Bo k n` = "`b°(n) ≤ k`" (the same with `p` odd).
All kernel proofs.
-/
namespace Erdos10.E2.Weight

/-- Binary weight. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

@[simp] theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_eq (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · unfold wt
    rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

theorem wt_double (m : ℕ) : wt (2 * m) = wt m := by
  rw [wt_eq]; simp [Nat.mul_mod_right]

theorem wt_double_add_one (m : ℕ) : wt (2 * m + 1) = wt m + 1 := by
  rw [wt_eq]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]; ring

theorem wt_two_pow (a : ℕ) : wt (2 ^ a) = 1 := by
  induction a with
  | zero => simp [wt]
  | succ a ih => rw [pow_succ, mul_comm, wt_double, ih]

theorem wt_odd (x : ℕ) (hx : x % 2 = 1) : wt x = wt (x - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
  rw [wt_double_add_one, show 2 * m + 1 - 1 = 2 * m by omega, wt_double]

/-- Subadditivity of the binary weight. -/
theorem wt_add_le (a b : ℕ) : wt (a + b) ≤ wt a + wt b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst h
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
    · rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring, wt_double, wt_double, wt_double]
      rcases Nat.eq_zero_or_pos (a' + b') with h0 | hpos
      · have ha : a' = 0 := by omega
        have hb : b' = 0 := by omega
        subst ha hb; simp
      · exact ih (a' + b') (by omega) a' b' rfl
    · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring, wt_double_add_one, wt_double,
        wt_double_add_one]
      have := ih (a' + b') (by omega) a' b' rfl
      omega
    · rw [show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by ring, wt_double_add_one, wt_double,
        wt_double_add_one]
      have := ih (a' + b') (by omega) a' b' rfl
      omega
    · rw [show 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + b' + 1) by ring, wt_double,
        wt_double_add_one, wt_double_add_one]
      have h1 := ih (a' + b' + 1) (by omega) (a' + b') 1 rfl
      have h2 := ih (a' + b') (by omega) a' b' rfl
      have : wt 1 = 1 := by simp [wt]
      omega

/-- Sum of the powers of two indexed by a list (the paper's Lean `shift`). -/
def shift (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum

theorem wt_shift_le (l : List ℕ) : wt (shift l) ≤ l.length := by
  induction l with
  | nil => simp [shift]
  | cons a l ih =>
    simp only [shift, List.map_cons, List.sum_cons, List.length_cons] at *
    have := wt_add_le (2 ^ a) (l.map (2 ^ ·)).sum
    rw [wt_two_pow] at this
    omega

/-- Every `m` is the sum of exactly `wt m` powers of two. -/
theorem exists_shift (m : ℕ) : ∃ l : List ℕ, l.length = wt m ∧ shift l = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[], by simp, by simp [shift]⟩
    · obtain ⟨l, hl, hs⟩ := ih (m / 2) (by omega)
      have hshift : shift (l.map (· + 1)) = 2 * shift l := by
        simp only [shift, List.map_map]
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro x _
        simp [pow_succ, mul_comm]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · refine ⟨l.map (· + 1), ?_, ?_⟩
        · rw [List.length_map, hl, wt_eq m, h0, zero_add]
        · rw [hshift, hs]; omega
      · refine ⟨0 :: l.map (· + 1), ?_, ?_⟩
        · rw [List.length_cons, List.length_map, hl, wt_eq m, h1]; ring
        · simp only [shift, List.map_cons, List.sum_cons, pow_zero] at hshift hs ⊢
          rw [hshift]; omega

/-- **Lemma 1.1 (budget equals binary weight).** A nonnegative integer `m` is a sum of at most
`k` powers of two (repetitions allowed) iff `wt m ≤ k`. -/
theorem lem_weight (m k : ℕ) : (∃ l : List ℕ, l.length ≤ k ∧ shift l = m) ↔ wt m ≤ k := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact (wt_shift_le l).trans hl
  · intro h
    obtain ⟨l, hl, hs⟩ := exists_shift m
    exact ⟨l, hl ▸ h, hs⟩

/-! ## Lemma 5.1 -/

/-- `n` is represented at budget `k`: `n = p + t`, `p ≤ n` prime, `wt t ≤ k` (i.e. `f(n) ≤ k`). -/
def R (k n : ℕ) : Prop := ∃ p, p ≤ n ∧ p.Prime ∧ wt (n - p) ≤ k

/-- `b°(n) ≤ k`: the same with an odd prime. `E_j° = {n odd : ¬ Bo j n}`. -/
def Bo (k n : ℕ) : Prop := ∃ p, p ≤ n ∧ p.Prime ∧ p ≠ 2 ∧ wt (n - p) ≤ k

theorem R_iff (k n : ℕ) (hn : 2 ≤ n) : R k n ↔ Bo k n ∨ wt (n - 2) ≤ k := by
  constructor
  · rintro ⟨p, hp, hpr, hw⟩
    by_cases h2 : p = 2
    · subst h2; exact Or.inr hw
    · exact Or.inl ⟨p, hp, hpr, h2, hw⟩
  · rintro (⟨p, hp, hpr, _, hw⟩ | hw)
    · exact ⟨p, hp, hpr, hw⟩
    · exact ⟨2, hn, Nat.prime_two, hw⟩

/-- **Lemma 5.1, odd `n`:** `f(n) = min{b°(n), wt(n − 2)}`. -/
theorem odd_reduction (k n : ℕ) (hn : 2 ≤ n) : R k n ↔ Bo k n ∨ wt (n - 2) ≤ k := R_iff k n hn

/-- For even `n` and an odd prime `p ≤ n`: `p ≤ n − 1` and `wt(n − p) = 1 + wt((n−1) − p)`. -/
theorem even_shift (n p : ℕ) (hn : n % 2 = 0) (hp : p ≤ n) (hpodd : p % 2 = 1) :
    p ≤ n - 1 ∧ wt (n - p) = wt (n - 1 - p) + 1 := by
  have hpn : p ≠ n := by omega
  refine ⟨by omega, ?_⟩
  rw [wt_odd (n - p) (by omega)]
  congr 2
  omega

/-- **Lemma 5.1, even `n ≥ 4`:** `f(n) = min{1 + b°(n − 1), wt(n − 2)}`. -/
theorem even_reduction (k n : ℕ) (hn : 4 ≤ n) (heven : n % 2 = 0) :
    R k n ↔ (1 ≤ k ∧ Bo (k - 1) (n - 1)) ∨ wt (n - 2) ≤ k := by
  rw [R_iff k n (by omega)]
  constructor
  · rintro (⟨p, hp, hpr, h2, hw⟩ | hw)
    · have hpodd : p % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun _ =>
        Nat.odd_iff.mp (hpr.odd_of_ne_two h2))
      obtain ⟨hp', hwt⟩ := even_shift n p heven hp hpodd
      left
      refine ⟨by omega, p, hp', hpr, h2, by omega⟩
    · exact Or.inr hw
  · rintro (⟨hk, p, hp, hpr, h2, hw⟩ | hw)
    · left
      have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two h2)
      have hp' : p ≤ n := by omega
      obtain ⟨_, hwt⟩ := even_shift n p heven hp' hpodd
      exact ⟨p, hp', hpr, h2, by omega⟩
    · exact Or.inr hw

/-- **Lemma 5.1, consequence.** The integers `N ≥ 2` with `f(N) ≥ 4` are exactly the even
`N = n + 1` with `n ∈ E_2°` and `wt(n − 1) ≥ 4`, together with the odd `N ∈ E_3°` with
`wt(N − 2) ≥ 4`. -/
theorem four_powers_iff (N : ℕ) (hN : 2 ≤ N) :
    ¬ R 3 N ↔
      (N % 2 = 0 ∧ ¬ Bo 2 (N - 1) ∧ 4 ≤ wt (N - 1 - 1)) ∨
      (N % 2 = 1 ∧ ¬ Bo 3 N ∧ 4 ≤ wt (N - 2)) := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · by_cases h4 : 4 ≤ N
    · rw [even_reduction 3 N h4 he]
      have : N - 1 - 1 = N - 2 := by omega
      rw [this]
      constructor
      · intro h; left; push Not at h; exact ⟨he, fun hb => h.1 (by norm_num) hb, by omega⟩
      · rintro (⟨_, hb, hw⟩ | ⟨ho', _⟩)
        · push Not; exact ⟨fun _ => hb, by omega⟩
        · omega
    · have hN2 : N = 2 := by omega
      subst hN2
      constructor
      · intro h; exact absurd ⟨2, le_refl 2, Nat.prime_two, by simp⟩ h
      · rintro (⟨_, _, hw⟩ | ⟨h, _⟩)
        · simp at hw
        · omega
  · rw [odd_reduction 3 N hN]
    constructor
    · intro h; right; push Not at h; exact ⟨ho, h.1, by omega⟩
    · rintro (⟨h, _⟩ | ⟨_, hb, hw⟩)
      · omega
      · push Not; exact ⟨hb, by omega⟩

/-- **Lemma 5.1, last clause.** `f(N) ≥ 5` requires `E_3° ≠ ∅` near `N`: `N` (if odd) or `N − 1`
(if `N` is even) lies in `E_3°`. -/
theorem five_powers_needs (N : ℕ) (hN : 2 ≤ N) (h : ¬ R 4 N) :
    (N % 2 = 1 ∧ ¬ Bo 3 N) ∨ (N % 2 = 0 ∧ (N - 1) % 2 = 1 ∧ ¬ Bo 3 (N - 1)) := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · right
    by_cases h4 : 4 ≤ N
    · rw [even_reduction 4 N h4 he] at h
      push Not at h
      exact ⟨he, by omega, h.1 (by norm_num)⟩
    · have : N = 2 := by omega
      subst this
      exact absurd ⟨2, le_refl 2, Nat.prime_two, by simp⟩ h
  · left
    rw [odd_reduction 4 N hN] at h
    push Not at h
    refine ⟨ho, fun ⟨p, hp, hpr, h2, hw⟩ => h.1 ⟨p, hp, hpr, h2, by omega⟩⟩

end Erdos10.E2.Weight
