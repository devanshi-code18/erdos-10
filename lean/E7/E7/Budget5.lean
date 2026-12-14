import E7.TailD
import E7.Vendor.Weight

/-!
# E7 / Corollary 10.7, the clause "hence no budget-five construction" (generic part)

A **budget-five construction** for `N` (`BudgetFiveConstruction head C θ N`): an odd squarefree
modulus `W` with `log₂ W ≤ C log₂ N`, whose primes are head primes or have order
`≥ (log₂ N)^θ`, and residues `r_q` with `N ≡ r_q (mod q)` such that every candidate `N − s`,
`wt s ≤ 4`, `s ≤ N − 2`, has `s ≡ r_q (mod q)` for some `q ∣ W` (so `q ∣ N − s`). With the
dividing prime below `N − s` (`BudgetFiveCertificate`) this certifies `f(N) ≥ 5`
(`certificate_not_R4`, and then `five_powers_needs`); only divisibility is needed below, so
the negative result covers both.

* `construction_cover3`: Lemma 5.1 at the level of constructions: for `m = N` (`N` odd) or
  `m = N − 1` (`N` even), every candidate `m − s` with `s` even, `wt s ≤ 3`, `s ≤ m − 3`, is
  divisible by a prime of `W` (for even `N`: `s ↦ s + 1`).
* `construction_cover`: hence the triple sums cover `[0,H)³`, `H = ⌊log₂ m⌋ − 2`, with residues
  `r'_q = m (q+1)/2` (`2 Σ 2^{t_i} ≡ m ⟺ Σ 2^{t_i} ≡ m/2 (mod q)`).
* `no_construction`: from the tail statement of `heads_tail'` (any `C`), no budget-five
  construction exists for large `N`.
-/

open Finset Filter Erdos10.E2.Weight

namespace E7.Budget

/-- A budget-five construction for `N` with the given head primes, size constant `C` and tail
exponent `θ`. -/
structure BudgetFiveConstruction (head : Finset ℕ) (C θ : ℝ) (N : ℕ) where
  /-- the modulus -/
  W : ℕ
  odd : Odd W
  sqfree : Squarefree W
  size : Real.logb 2 W ≤ C * Real.logb 2 N
  primes : ∀ q ∈ W.primeFactors, q ∈ head ∨ Real.logb 2 N ^ θ ≤ E7.Korobov.ordT q
  /-- the residues -/
  r : ℕ → ℕ
  target : ∀ q ∈ W.primeFactors, N % q = r q % q
  covers : ∀ s, wt s ≤ 4 → s + 2 ≤ N → ∃ q ∈ W.primeFactors, s % q = r q % q

/-- A construction whose covering prime is always a proper divisor of the candidate. -/
structure BudgetFiveCertificate (head : Finset ℕ) (C θ : ℝ) (N : ℕ) extends
    BudgetFiveConstruction head C θ N where
  proper : ∀ s, wt s ≤ 4 → s + 2 ≤ N → ∃ q ∈ W.primeFactors, q ∣ N - s ∧ q < N - s

variable {head : Finset ℕ} {C θ : ℝ} {N : ℕ}

lemma BudgetFiveConstruction.dvd (c : BudgetFiveConstruction head C θ N) (s : ℕ) (hs : wt s ≤ 4)
    (hsN : s + 2 ≤ N) : ∃ q ∈ c.W.primeFactors, q ∣ N - s := by
  obtain ⟨q, hq, hsq⟩ := c.covers s hs hsN
  refine ⟨q, hq, Nat.dvd_of_mod_eq_zero ?_⟩
  exact Nat.sub_mod_eq_zero_of_mod_eq ((c.target q hq).trans hsq.symm)

/-- A certificate shows that `N` is not a prime plus at most four powers of two. -/
theorem certificate_not_R4 (c : BudgetFiveCertificate head C θ N) : ¬ R 4 N := by
  rintro ⟨p, hpN, hp, hw⟩
  have h2 := hp.two_le
  obtain ⟨q, hq, hqd, hqlt⟩ := c.proper (N - p) hw (by omega)
  have hqp : q ∣ p := by rwa [show N - (N - p) = p by omega] at hqd
  have hq1 : q ≠ 1 := (Nat.prime_of_mem_primeFactors hq).one_lt.ne'
  rcases hp.eq_one_or_self_of_dvd q hqp with h | h
  · exact hq1 h
  · omega

/-- With Lemma 5.1 (`five_powers_needs`): a certificate forces `b°(m) ≥ 4` at `m = N` or `N − 1`. -/
theorem certificate_five_needs (c : BudgetFiveCertificate head C θ N) (hN : 2 ≤ N) :
    (N % 2 = 1 ∧ ¬ Bo 3 N) ∨ (N % 2 = 0 ∧ (N - 1) % 2 = 1 ∧ ¬ Bo 3 (N - 1)) :=
  five_powers_needs N hN (certificate_not_R4 c)

/-- The odd budget-three target `m` of `N`. -/
def oddTarget (N : ℕ) : ℕ := if N % 2 = 1 then N else N - 1

lemma oddTarget_odd (hN : 1 ≤ N) : oddTarget N % 2 = 1 := by
  unfold oddTarget; split_ifs with h <;> omega

lemma oddTarget_le : oddTarget N ≤ N := by unfold oddTarget; split_ifs <;> omega

lemma oddTarget_ge : N ≤ oddTarget N + 1 := by unfold oddTarget; split_ifs <;> omega

/-- **Lemma 5.1 for constructions**: every odd budget-three candidate of `m = oddTarget N` is
divisible by a prime of `W`. -/
theorem construction_cover3 (c : BudgetFiveConstruction head C θ N) :
    ∀ s, s % 2 = 0 → wt s ≤ 3 → s + 3 ≤ oddTarget N →
      ∃ q ∈ c.W.primeFactors, q ∣ oddTarget N - s := by
  intro s hs hw hsm
  unfold oddTarget at hsm ⊢
  split_ifs at hsm ⊢ with hN
  · exact c.dvd s (by omega) (by omega)
  · have hw1 : wt (s + 1) = wt s + 1 := by
      have := wt_odd (s + 1) (by omega)
      rwa [show s + 1 - 1 = s by omega] at this
    obtain ⟨q, hq, hd⟩ := c.dvd (s + 1) (by omega) (by omega)
    exact ⟨q, hq, by rwa [show N - (s + 1) = N - 1 - s by omega] at hd⟩

/-- Residues for the cube: `r'_q = m (q + 1)/2`, so that `q ∣ m − 2x ⟺ q ∣ x − r'_q` (`q` odd). -/
def cubeRes (m : ℕ) (q : ℕ) : ℤ := (m : ℤ) * (((q + 1) / 2 : ℕ) : ℤ)

lemma dvd_cube_of_dvd {q m x : ℕ} (hq : q % 2 = 1) (h : (q : ℤ) ∣ (m : ℤ) - 2 * x) :
    (q : ℤ) ∣ (x : ℤ) - cubeRes m q := by
  unfold cubeRes
  set k := (q + 1) / 2 with hk
  have h2k : (2 : ℤ) * k = q + 1 := by
    have : 2 * k = q + 1 := by omega
    exact_mod_cast this
  have hcop : IsCoprime (q : ℤ) 2 := by
    refine ⟨1, -(((q / 2 : ℕ)) : ℤ), ?_⟩
    have : q = 2 * (q / 2) + 1 := by omega
    have : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast this
    linarith
  apply hcop.dvd_of_dvd_mul_right
  have e : ((x : ℤ) - (m : ℤ) * k) * 2 = -((m : ℤ) - 2 * x) - (q : ℤ) * m := by
    linear_combination (-(m : ℤ)) * h2k
  rw [e]
  exact dvd_sub (dvd_neg.2 h) (dvd_mul_right _ _)

/-- **The cover of `[0,H)³`**: a construction for `N ≥ 16` makes the triple sums `Σ 2^{t_i}`,
`t ∈ [0,H)³`, `H = ⌊log₂ m⌋ − 2`, `m = oddTarget N`, hit a residue `r'_q` at some `q ∣ W`. -/
theorem construction_cover (c : BudgetFiveConstruction head C θ N) (hN : 16 ≤ N) (H : ℕ)
    (hH : H + 2 = Nat.log 2 (oddTarget N)) (t : Fin 3 → Fin H) : ∃ q ∈ c.W.primeFactors,
      (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - cubeRes (oddTarget N) q := by
  set m := oddTarget N with hm
  have hm15 : 15 ≤ m := by have := (oddTarget_ge (N := N)); omega
  have hlog : 3 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ (H + 2) ≤ m := by
    rw [hH]; exact Nat.pow_log_le_self 2 (by omega)
  set x : ℕ := 2 ^ (t 0 : ℕ) + 2 ^ (t 1 : ℕ) + 2 ^ (t 2 : ℕ) with hx
  have hxw : wt x ≤ 3 := by
    have := wt_shift_le [(t 0 : ℕ), (t 1 : ℕ), (t 2 : ℕ)]
    simp only [shift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at this
    rw [hx]; convert this using 2; ring
  have hti : ∀ i, 2 * 2 ^ (t i : ℕ) ≤ 2 ^ H := by
    intro i
    have := (t i).isLt
    calc 2 * 2 ^ (t i : ℕ) = 2 ^ ((t i : ℕ) + 1) := by ring
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : 2 * x + 3 ≤ m := by
    have h0 := hti 0; have h1 := hti 1; have h2 := hti 2
    have h4 : 2 ^ (H + 2) = 4 * 2 ^ H := by ring
    omega
  have hwt2 : wt (2 * x) ≤ 3 := by rw [wt_double]; exact hxw
  obtain ⟨q, hq, hd⟩ := construction_cover3 c (2 * x) (by omega) hwt2 hs
  refine ⟨q, hq, ?_⟩
  have hqodd : q % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat c.odd (Nat.dvd_of_mem_primeFactors hq))
  have hd' : (q : ℤ) ∣ (m : ℤ) - 2 * (x : ℤ) := by
    have := Int.natCast_dvd_natCast.2 hd
    rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at this
  have := dvd_cube_of_dvd hqodd hd'
  have hsum : (∑ i, (2 : ℤ) ^ (t i : ℕ)) = (x : ℤ) := by
    rw [Fin.sum_univ_three, hx]; push_cast; ring
  rw [hsum]; exact this

/-- **No budget-five construction** for large `N`, from the tail statement of `heads_tail'`. -/
theorem no_construction
    (hT : ∀ C' : ℝ, 0 < C' → ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W →
      Real.logb 2 W ≤ C' * H → (∀ q ∈ W.primeFactors, q ∈ head ∨ (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors,
        ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)
    (hC : 0 < C) (hθ : 0 ≤ θ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → BudgetFiveConstruction head C θ N → False := by
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (hT (2 * C) (by positivity))
  set K := max H₀ 4 with hK
  refine ⟨2 ^ (K + 3), fun N hN c => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = oddTarget N := ⟨_, rfl⟩
  have hN16 : 16 ≤ N := by
    have : 2 ^ 4 ≤ 2 ^ (K + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmN : m ≤ N := hm ▸ oddTarget_le
  have hNm : N ≤ m + 1 := hm ▸ oddTarget_ge
  have hmK : 2 ^ (K + 2) ≤ m := by
    have : 2 ^ (K + 3) = 2 * 2 ^ (K + 2) := by ring
    have : 4 ≤ 2 ^ (K + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  have hlogm : K + 2 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hmK
  obtain ⟨H, hH⟩ : ∃ H, H = Nat.log 2 m - 2 := ⟨_, rfl⟩
  have hHK : K ≤ H := by omega
  have hH4 : 4 ≤ H := le_trans (le_max_right _ _) hHK
  have hHH₀ : H₀ ≤ H := le_trans (le_max_left _ _) hHK
  -- `H ≤ log₂ N < H + 4 ≤ 2H`
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hHle : (H : ℝ) ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN0, Real.rpow_natCast]
    have : 2 ^ H ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (le_trans (Nat.pow_log_le_self 2 (by omega)) hmN)
    exact_mod_cast this
  have hlt : Real.logb 2 N < (H : ℝ) + 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hN0]
    have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2 : N < 2 ^ (H + 4) := by
      have : 2 ^ (H + 4) = 2 * 2 ^ (Nat.log 2 m + 1) := by
        rw [show H + 4 = (Nat.log 2 m + 1) + 1 by omega]; ring
      omega
    have : (N : ℝ) < ((2 ^ (H + 4) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [show ((H : ℝ) + 4) = ((H + 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast this
  have hsize : Real.logb 2 c.W ≤ 2 * C * H := by
    have h1 := c.size
    have h2 : (H : ℝ) + 4 ≤ 2 * H := by
      have : (4 : ℝ) ≤ H := by exact_mod_cast hH4
      linarith
    calc Real.logb 2 c.W ≤ C * Real.logb 2 N := h1
      _ ≤ C * (2 * H) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = 2 * C * H := by ring
  have hprimes : ∀ q ∈ c.W.primeFactors, q ∈ head ∨ (H : ℝ) ^ θ ≤ E7.Korobov.ordT q := by
    intro q hq
    rcases c.primes q hq with h | h
    · exact Or.inl h
    · right
      exact le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hHle hθ) h
  obtain ⟨t, ht⟩ := hH₀ H hHH₀ c.W c.odd c.sqfree hsize hprimes (cubeRes m)
  obtain ⟨q, hq, hd⟩ := construction_cover c hN16 H (by rw [← hm]; omega) t
  rw [← hm] at hd
  exact ht q hq hd

end E7.Budget
