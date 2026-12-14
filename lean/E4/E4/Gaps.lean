import E4.Main

/-!
# Theorem 6.8 (`thm:growing-gaps`): fixed budgets from prime gaps, modulo Selberg's gap bound

* `budget n = min_{p ≤ n prime} wt (n - p)` (the paper's `f(n)`), `Ek k X = #{2 ≤ n ≤ X : f(n) > k}`.
* Named input `SelbergGapSquares`: `Σ_{p ≤ X} (p⁺ - p)² ≤ C X (log X)³` (`p⁺` the next prime),
  Selberg 1943 under RH.
* `growing_gaps`: `E_k(X) ≤ C X (log X)³ 2^{-k}` for all `k` and all large `X`.
-/

namespace E4

open Real Finset

/-- the least budget `f(n) = min_{p ≤ n prime} wt (n - p)` (`0` for `n < 2`) -/
noncomputable def budget (n : ℕ) : ℕ := sInf ((fun p => wt (n - p)) '' {p | p.Prime ∧ p ≤ n})

/-- `E_k(X) = #{2 ≤ n ≤ X : f(n) > k}` -/
noncomputable def Ek (k : ℕ) (X : ℝ) : ℕ := ((Icc 2 ⌊X⌋₊).filter (fun n => k < budget n)).card

lemma budget_le_of (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) : budget n ≤ wt (n - p) :=
  Nat.sInf_le ⟨p, ⟨hp, hpn⟩, rfl⟩

lemma exists_of_budget (n : ℕ) (hn : 2 ≤ n) : ∃ p, p.Prime ∧ p ≤ n ∧ budget n = wt (n - p) := by
  have hne : ((fun p => wt (n - p)) '' {p | p.Prime ∧ p ≤ n}).Nonempty :=
    ⟨_, ⟨2, ⟨Nat.prime_two, hn⟩, rfl⟩⟩
  obtain ⟨p, ⟨hp, hpn⟩, h⟩ := Nat.sInf_mem hne
  exact ⟨p, hp, hpn, h.symm⟩

/-- `f(n) ≤ k` iff `n` is a prime plus a number of binary weight `≤ k` -/
lemma budget_le_iff (n k : ℕ) (hn : 2 ≤ n) :
    budget n ≤ k ↔ ∃ p, p.Prime ∧ p ≤ n ∧ wt (n - p) ≤ k := by
  constructor
  · intro h; obtain ⟨p, hp, hpn, he⟩ := exists_of_budget n hn; exact ⟨p, hp, hpn, he ▸ h⟩
  · rintro ⟨p, hp, hpn, h⟩; exact (budget_le_of n p hp hpn).trans h

/-- Theorem 6.6 in terms of the budget `f(n)` -/
theorem budget_le_rh (hS : SelbergMeanValue) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (budget n : ℝ) ≤ (cRH + ε) * logb 2 n := by
  obtain ⟨n₀, h⟩ := growing_rh hS ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨p, hp, -, hpn, hw⟩ := h n hn
  exact le_trans (by exact_mod_cast budget_le_of n p hp hpn) hw

/-- the next prime after `p` -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

lemma nextPrime_spec (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

lemma not_prime_of_lt_nextPrime (p m : ℕ) (h1 : p < m) (h2 : m < nextPrime p) : ¬ m.Prime :=
  fun hm => Nat.find_min (Nat.exists_infinite_primes (p + 1)) h2 ⟨h1, hm⟩

/-- **Selberg's bound for the squares of prime gaps** (A. Selberg, Arch. Math. Naturvid. 47 (1943),
87–105, under RH): `Σ_{p ≤ X} (p⁺ - p)² ≤ C X (log X)³` for `X ≥ X₀`, `p⁺` the next prime. -/
def SelbergGapSquares : Prop :=
  ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime, ((nextPrime p - p : ℕ) : ℝ) ^ 2 ≤ C * X * log X ^ 3

/-- the counting step: `E_k(X) ≤ 2^{-k} Σ_{p ≤ X} (p⁺ - p)²` -/
theorem Ek_le_gap_sum (k : ℕ) (X : ℝ) :
    (Ek k X : ℝ) * 2 ^ k ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime, ((nextPrime p - p : ℕ) : ℝ) ^ 2 := by
  set P := (Icc 2 ⌊X⌋₊).filter Nat.Prime
  -- the largest prime `≤ n`
  let q : ℕ → ℕ := fun n => Nat.findGreatest Nat.Prime n
  have hq : ∀ n, 2 ≤ n → (q n).Prime ∧ q n ≤ n ∧ n < nextPrime (q n) := by
    intro n hn
    have hP : (q n).Prime := Nat.findGreatest_spec hn Nat.prime_two
    refine ⟨hP, Nat.findGreatest_le n, ?_⟩
    by_contra hc; push_neg at hc
    have hnp := nextPrime_spec (q n)
    have h1 := Nat.le_findGreatest hc hnp.2
    have e : Nat.findGreatest Nat.Prime n = q n := rfl
    omega
  -- every exceptional `n` lies in `[q + 2^k, q⁺)`
  have hsub : (Icc 2 ⌊X⌋₊).filter (fun n => k < budget n) ⊆
      P.biUnion (fun p => Ico (p + 2 ^ k) (nextPrime p)) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn2, hnX⟩, hk⟩ := hn
    obtain ⟨hqp, hqn, hqnext⟩ := hq n hn2
    simp only [mem_biUnion, mem_Ico, P, mem_filter, mem_Icc]
    refine ⟨q n, ⟨⟨hqp.two_le, hqn.trans hnX⟩, hqp⟩, ?_, hqnext⟩
    by_contra hc; push_neg at hc
    -- then `n - q n < 2^k`, so `wt (n - q n) ≤ k`
    have hlt : n - q n < 2 ^ k := by omega
    have := wt_le k (n - q n) hlt
    have := budget_le_of n (q n) hqp hqn
    omega
  have hcard := card_le_card hsub
  have hcard2 := hcard.trans card_biUnion_le
  have hEk : (Ek k X : ℝ) ≤ ∑ p ∈ P, ((Ico (p + 2 ^ k) (nextPrime p)).card : ℝ) := by
    unfold Ek; exact_mod_cast hcard2
  have hpt : ∀ p ∈ P, ((Ico (p + 2 ^ k) (nextPrime p)).card : ℝ) * 2 ^ k ≤
      ((nextPrime p - p : ℕ) : ℝ) ^ 2 := by
    intro p _
    rw [Nat.card_Ico]
    set g := nextPrime p - p
    have hnx := (nextPrime_spec p).1
    have hg : nextPrime p - (p + 2 ^ k) = g - 2 ^ k := by omega
    rw [hg]
    rcases le_or_gt g (2 ^ k) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.cast_sub h.le]; push_cast
      have h' : (2 : ℝ) ^ k < g := by exact_mod_cast h
      nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
  calc (Ek k X : ℝ) * 2 ^ k ≤ (∑ p ∈ P, ((Ico (p + 2 ^ k) (nextPrime p)).card : ℝ)) * 2 ^ k :=
        mul_le_mul_of_nonneg_right hEk (by positivity)
    _ = ∑ p ∈ P, ((Ico (p + 2 ^ k) (nextPrime p)).card : ℝ) * 2 ^ k := by rw [sum_mul]
    _ ≤ _ := sum_le_sum hpt

/-- **Theorem 6.8 (`thm:growing-gaps`), modulo Selberg's gap bound.** There are `C`, `X₀` with
`E_k(X) ≤ C X (log X)³ 2^{-k}` for every `k` and every `X ≥ X₀`. -/
theorem growing_gaps (hG : SelbergGapSquares) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (Ek k X : ℝ) ≤ C * X * log X ^ 3 / 2 ^ k := by
  obtain ⟨C, X₀, h⟩ := hG
  refine ⟨C, X₀, fun X hX k => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (Ek_le_gap_sum k X).trans (h X hX)

end E4
