import E2.PPowerOddBase

/-!
# Theorem 9.7, base `2` (three draws)

* `N3_eq_sum`, `N3_le_sq`, `three_draw_bound`: `N₃(c) = Σ_k N₂(c − 2^k)`, `N₃ ≤ t²`, and under
  `TwoDraw` `N₃(c)/t³ ≤ 1/p + 4t^{2/3}/t² + 1/t²`;
* `small_primes`: the primes of order `2^a`, `a ≤ 6`, are the Fermat factors
  `3, 5, 17, 257, 65537, 641, 6700417` (they divide `2^64 − 1`);
* `max3_*`: exact maxima `3, 13, 33, 57, 105, 597` of `N₃` for the first six (histograms of the
  `t³` sums, `native_decide`);
* `two_t_dvd`: for `t = 2^a ≥ 8`, `p ≡ 1 (mod 2t)` and `p ∣ 2^{t/2} + 1` (`2` is a square mod `p`);
* `base_two_sum`: the union bound is `< 0.678 + 0.298 < 1`.
-/

open Finset Real

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

/-! ## Three draws from two -/

theorem N3_eq_sum (p : ℕ) (c : ZMod p) :
    N3 p c = ∑ k : Fin (tt p), N2 p (c - 2 ^ (k : ℕ)) := by
  unfold N3 N2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin (tt p) × Fin (tt p) × Fin (tt p) => k.2.2)
    (t := univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro k₃ _
  apply Finset.card_bij (fun k _ => (k.1, k.2.1))
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rw [← hk.2]; linear_combination hk.1
  · intro k hk k' hk' h
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    simp only [Prod.mk.injEq] at h
    ext <;> simp_all
  · intro k hk
    refine ⟨(k.1, k.2, k₃), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨by linear_combination hk, trivial⟩

theorem N3_le_sq (p : ℕ) (c : ZMod p) : N3 p c ≤ tt p ^ 2 := by
  rw [N3_eq_sum]
  calc ∑ k : Fin (tt p), N2 p (c - 2 ^ (k : ℕ)) ≤ ∑ _k : Fin (tt p), tt p :=
        Finset.sum_le_sum (fun k _ => N2_le_tt p _)
    _ = tt p ^ 2 := by simp [sq]

theorem three_draw_bound (htd : TwoDraw) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c : ZMod p) :
    (N3 p c : ℝ) / (tt p : ℝ) ^ 3 ≤
      1 / (p : ℝ) + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) / (tt p : ℝ) ^ 2 + 1 / (tt p : ℝ) ^ 2 := by
  have ht : (0 : ℝ) < tt p := by exact_mod_cast tt_pos p hp hp2
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set B : ℝ := (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3)
  have hterm : ∀ k : Fin (tt p), (N2 p (c - 2 ^ (k : ℕ)) : ℝ) ≤
      B + (if c = 2 ^ (k : ℕ) then (tt p : ℝ) else 0) := by
    intro k
    by_cases hk : c = 2 ^ (k : ℕ)
    · rw [if_pos hk]
      have := N2_le_tt p (c - 2 ^ (k : ℕ))
      have h1 : (N2 p (c - 2 ^ (k : ℕ)) : ℝ) ≤ tt p := by exact_mod_cast this
      have hB : 0 ≤ B := by positivity
      linarith
    · rw [if_neg hk, add_zero]
      exact htd p hp hp2 _ (sub_ne_zero.mpr hk)
  have hone : ∑ k : Fin (tt p), (if c = 2 ^ (k : ℕ) then (tt p : ℝ) else 0) ≤ tt p := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (univ.filter fun k : Fin (tt p) => c = 2 ^ (k : ℕ)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact pow_inj_tt p a b (ha.symm.trans hb)
    have h' : ((univ.filter fun k : Fin (tt p) => c = 2 ^ (k : ℕ)).card : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith
  have hsum : (N3 p c : ℝ) ≤ tt p * B + tt p := by
    rw [N3_eq_sum]; push_cast
    calc ∑ k : Fin (tt p), (N2 p (c - 2 ^ (k : ℕ)) : ℝ)
        ≤ ∑ k : Fin (tt p), (B + (if c = 2 ^ (k : ℕ) then (tt p : ℝ) else 0)) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = tt p * B + ∑ k : Fin (tt p), (if c = 2 ^ (k : ℕ) then (tt p : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ tt p * B + tt p := by linarith
  rw [div_le_iff₀ (by positivity)]
  calc (N3 p c : ℝ) ≤ tt p * B + tt p := hsum
    _ = (1 / (p : ℝ) + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) / (tt p : ℝ) ^ 2 + 1 / (tt p : ℝ) ^ 2) *
          (tt p : ℝ) ^ 3 := by
      simp only [B]; field_simp

/-! ## Small orders: the Fermat factors -/

/-- Histogram of a list of values below `n`. -/
def histL (n : ℕ) (l : List ℕ) : Array ℕ := l.foldl (fun a x => a.modify x (· + 1)) (Array.replicate n 0)

theorem histL_aux (n x : ℕ) (hx : x < n) : ∀ (l : List ℕ) (a : Array ℕ), a.size = n →
    (l.foldl (fun a y => a.modify y (· + 1)) a)[x]! = a[x]! + l.count x
  | [], a, _ => by simp
  | y :: l, a, ha => by
    rw [List.foldl_cons, histL_aux n x hx l _ (by simp [ha])]
    rw [getElem!_pos (a.modify y (· + 1)) x (by simp [ha]; omega), getElem!_pos a x (by omega),
      Array.getElem_modify, List.count_cons]
    by_cases hy : y = x
    · subst hy; simp <;> omega
    · simp [hy]

theorem histL_spec (n : ℕ) (l : List ℕ) (x : ℕ) (hx : x < n) : (histL n l)[x]! = l.count x := by
  unfold histL
  rw [histL_aux n x hx l _ (by simp)]
  simp [getElem!_pos (Array.replicate n 0) x (by simp; omega)]

theorem countP_eq_sum_ite {α : Type*} (P : α → Bool) (l : List α) :
    l.countP P = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    cases P a <;> simp [Nat.add_comm]

/-- The `t³` sums `(2^i + 2^j + 2^k) mod p`. -/
def sums3 (p t : ℕ) : List ℕ :=
  (List.finRange t).flatMap fun (i : Fin t) => (List.finRange t).flatMap fun (j : Fin t) =>
    (List.finRange t).map fun (k : Fin t) => (2 ^ i.val + 2 ^ j.val + 2 ^ k.val) % p

/-- All histogram entries `≤ M`. -/
def checkMaxH (H : Array ℕ) (p M : ℕ) : Bool := (List.range p).all fun w => decide (H[w]! ≤ M)

theorem N3_eq_count (p t : ℕ) (hp : 0 < p) (htt : tt p = t) (c : ZMod p) :
    N3 p c = (sums3 p t).count c.val := by
  have : NeZero p := ⟨hp.ne'⟩
  subst htt
  unfold N3 sums3
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_def, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_def, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [Fin.sum_univ_def, List.count, List.countP_map, countP_eq_sum_ite]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, beq_iff_eq]
  congr 1
  apply propext
  have key : (2 : ZMod p) ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ) =
      ((2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ) : ℕ) : ZMod p) := by push_cast; rfl
  rw [key]
  constructor
  · intro h; rw [← h, ZMod.val_natCast]
  · intro h
    rw [← ZMod.natCast_zmod_val c, ← h, ZMod.natCast_mod]

theorem N3_le_of_check (p t M : ℕ) (hp : 0 < p) (htt : tt p = t)
    (hcheck : checkMaxH (histL p (sums3 p t)) p M = true) (c : ZMod p) : N3 p c ≤ M := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [N3_eq_count p t hp htt, ← histL_spec p _ _ (ZMod.val_lt c)]
  unfold checkMaxH at hcheck
  rw [List.all_eq_true] at hcheck
  have := hcheck c.val (List.mem_range.mpr (ZMod.val_lt c))
  simpa using this

theorem tt_eq (p a : ℕ) [Fact p.Prime] (h1 : ¬ (2 : ZMod p) ^ (2 ^ a) = 1)
    (h2 : (2 : ZMod p) ^ (2 ^ (a + 1)) = 1) : tt p = 2 ^ (a + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow h1 h2

theorem tt3_a : ¬ (2 : ZMod 3) ^ (2 ^ 0) = 1 := by decide
theorem tt3_b : (2 : ZMod 3) ^ (2 ^ (0 + 1)) = 1 := by decide
theorem tt3 : tt 3 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact tt_eq 3 0 tt3_a tt3_b
theorem tt5_a : ¬ (2 : ZMod 5) ^ (2 ^ 1) = 1 := by decide
theorem tt5_b : (2 : ZMod 5) ^ (2 ^ (1 + 1)) = 1 := by decide
theorem tt5 : tt 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact tt_eq 5 1 tt5_a tt5_b
theorem tt17_a : ¬ (2 : ZMod 17) ^ (2 ^ 2) = 1 := by decide
theorem tt17_b : (2 : ZMod 17) ^ (2 ^ (2 + 1)) = 1 := by decide
theorem tt17 : tt 17 = 8 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact tt_eq 17 2 tt17_a tt17_b
theorem tt257_a : ¬ (2 : ZMod 257) ^ (2 ^ 3) = 1 := by decide
theorem tt257_b : (2 : ZMod 257) ^ (2 ^ (3 + 1)) = 1 := by decide
theorem tt257 : tt 257 = 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  exact tt_eq 257 3 tt257_a tt257_b
theorem tt65537_a : ¬ (2 : ZMod 65537) ^ (2 ^ 4) = 1 := by decide
theorem tt65537_b : (2 : ZMod 65537) ^ (2 ^ (4 + 1)) = 1 := by decide
theorem tt65537 : tt 65537 = 32 := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  exact tt_eq 65537 4 tt65537_a tt65537_b
theorem tt641_a : ¬ (2 : ZMod 641) ^ (2 ^ 5) = 1 := by decide
theorem tt641_b : (2 : ZMod 641) ^ (2 ^ (5 + 1)) = 1 := by decide
theorem tt641 : tt 641 = 64 := by
  have : Fact (Nat.Prime 641) := ⟨by norm_num⟩
  exact tt_eq 641 5 tt641_a tt641_b
theorem tt6700417_a : ¬ (2 : ZMod 6700417) ^ (2 ^ 5) = 1 := by decide
theorem tt6700417_b : (2 : ZMod 6700417) ^ (2 ^ (5 + 1)) = 1 := by decide
theorem tt6700417 : tt 6700417 = 64 := by
  have : Fact (Nat.Prime 6700417) := ⟨by norm_num⟩
  exact tt_eq 6700417 5 tt6700417_a tt6700417_b

theorem max3_3 : checkMaxH (histL 3 (sums3 3 2)) 3 3 = true := by native_decide
theorem max3_5 : checkMaxH (histL 5 (sums3 5 4)) 5 13 = true := by native_decide
theorem max3_17 : checkMaxH (histL 17 (sums3 17 8)) 17 33 = true := by native_decide
theorem max3_257 : checkMaxH (histL 257 (sums3 257 16)) 257 57 = true := by native_decide
theorem max3_65537 : checkMaxH (histL 65537 (sums3 65537 32)) 65537 105 = true := by native_decide
theorem max3_641 : checkMaxH (histL 641 (sums3 641 64)) 641 597 = true := by native_decide

/-- The primes of order `2^a`, `1 ≤ a ≤ 6`, are the prime factors of `2^64 − 1`. -/
theorem small_primes (p a : ℕ) (hp : p.Prime) (ha : a ≤ 6) (ht : tt p = 2 ^ a) :
    p ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ) := by
  have h64 : (2 : ZMod p) ^ 64 = 1 := by
    have : 64 = 2 ^ a * 2 ^ (6 - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]; norm_num
    rw [this, pow_mul, ← ht, two_pow_tt, one_pow]
  have hd := dvd_two_pow_sub_one p 64 h64
  rw [show 2 ^ 64 - 1 = 3 * 5 * 17 * 257 * 65537 * 641 * 6700417 by norm_num] at hd
  have pr : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq h => (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · left; exact pr 3 (by norm_num) h
            · right; left; exact pr 5 (by norm_num) h
          · right; right; left; exact pr 17 (by norm_num) h
        · right; right; right; left; exact pr 257 (by norm_num) h
      · right; right; right; right; left; exact pr 65537 (by norm_num) h
    · right; right; right; right; right; left; exact pr 641 (by norm_num) h
  · right; right; right; right; right; right; exact pr 6700417 (by norm_num) h

/-- For `t = 2^(a+1) ≥ 8`: `2t ∣ p − 1` and `p ∣ 2^{t/2} + 1`. -/
theorem two_t_dvd (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a) (ht : tt p = 2 ^ (a + 1)) :
    2 ^ (a + 2) ∣ p - 1 ∧ p ∣ 2 ^ (2 ^ a) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd p hp2
  have hdvd := tt_dvd_sub_one p hp hp2
  rw [ht] at hdvd
  have h8 : 8 ∣ p - 1 := (pow_dvd_pow 2 (by omega : 3 ≤ a + 1)).trans hdvd
  have hp8 : p % 8 = 1 := by have := hp.one_lt; omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  -- `2^{2^a} = −1`
  have hm : (2 : ZMod p) ^ (2 ^ a) = -1 := by
    have h1 : ((2 : ZMod p) ^ (2 ^ a)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← ht, two_pow_tt]
    have h3 : (2 : ZMod p) ^ (2 ^ a) ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      change tt p ∣ 2 ^ a at this
      rw [ht] at this
      have := Nat.le_of_dvd (by positivity) this
      have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have : ((2 : ZMod p) ^ (2 ^ a) - 1) * ((2 : ZMod p) ^ (2 ^ a) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linear_combination h) h3
    · linear_combination h
  refine ⟨?_, ?_⟩
  · have hs0 : s ≠ 0 := by rintro rfl; apply h2; rw [hs]; ring
    have hso : orderOf s = 2 ^ (a + 2) := by
      apply orderOf_eq_prime_pow
      · intro h
        have : s ^ (2 ^ (a + 1)) = (2 : ZMod p) ^ (2 ^ a) := by
          rw [hs, pow_succ, pow_mul, sq, mul_pow]
        rw [this, hm] at h
        have : (2 : ZMod p) = 0 := by linear_combination -h
        exact h2 this
      · have : s ^ (2 ^ (a + 2)) = (2 : ZMod p) ^ (2 ^ (a + 1)) := by
          rw [hs, pow_succ 2 (a + 1), pow_mul, sq, mul_pow]
        rw [this, ← ht, two_pow_tt]
    rw [← hso]
    exact ZMod.orderOf_dvd_card_sub_one hs0
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hm]; ring

/-! ## Large orders `2^a`, `a ≥ 7` -/

theorem harm_part (t n : ℕ) (ht : 1 ≤ t) (hnt : n ≤ t) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ) ≤ (1 + log t) / (2 * t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  calc ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ)
      ≤ ∑ i ∈ range n, (1 / (2 * (t : ℝ))) * (1 / ((i : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; nlinarith
    _ = (1 / (2 * (t : ℝ))) * (harmonic n : ℝ) := by
        rw [← Finset.mul_sum]; congr 1; simp [harmonic]
    _ ≤ (1 / (2 * (t : ℝ))) * (1 + log n) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)
    _ ≤ (1 / (2 * (t : ℝ))) * (1 + log t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast ht)]
        · have : log (n : ℝ) ≤ log t := log_le_log (by exact_mod_cast h0) (by exact_mod_cast hnt)
          linarith
    _ = (1 + log t) / (2 * t) := by field_simp

/-- `W(x) = (1 + log x)/(2x) + 0.51 (4 log 2/(x^{1/3} log(2x+1)) + log 2/(x log(2x+1)))`. -/
noncomputable def Wf (x : ℝ) : ℝ :=
  (1 + log x) / (2 * x) +
    0.51 * (4 * log 2 * (1 / (x ^ ((1 : ℝ) / 3) * log (2 * x + 1))) + log 2 / (x * log (2 * x + 1)))

theorem W_real (t n : ℕ) (ht : 128 ≤ t) (hn : (2 * t + 1) ^ n ≤ 2 ^ (t / 2) + 1) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ) +
      n * (4 * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2) ≤ Wf t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hn' : (2 * t + 1) ^ n ≤ 2 ^ t := by
    have : 2 ^ (t / 2) + 1 ≤ 2 ^ t := by
      have h1 : 2 ^ (t / 2) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    omega
  have hnt := n_le_t t n (by omega) hn'
  have p1 := harm_part t n (by omega) hnt
  unfold Wf
  have hL : 0 < log (2 * (t : ℝ) + 1) := log_pos (by linarith)
  have hnl : (n : ℝ) * log (2 * t + 1) ≤ 0.51 * t * log 2 := by
    have h1 : ((2 * t + 1 : ℕ) : ℝ) ^ n ≤ ((2 : ℕ) : ℝ) ^ (t / 2 + 1) := by
      have : 2 ^ (t / 2) + 1 ≤ 2 ^ (t / 2 + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := t / 2); omega
      exact_mod_cast hn.trans this
    have := log_le_log (by positivity) h1
    rw [log_pow, log_pow] at this
    push_cast at this
    have h2 : ((t / 2 : ℕ) : ℝ) + 1 ≤ 0.51 * t := by
      have : ((t / 2 : ℕ) : ℝ) ≤ t / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self t 2
      have : (128 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    nlinarith
  have hc := rpow_pos_of_pos ht' ((1 : ℝ) / 3)
  have hsplit : (t : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 3) = t := by
    rw [← rpow_add ht']; norm_num
  have e : 4 * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2 =
      4 / ((t : ℝ) ^ ((1 : ℝ) / 3) * t) + 1 / (t : ℝ) ^ 2 := by
    rw [show (t : ℝ) ^ 2 = (t : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 3) * t by rw [hsplit]; ring]
    field_simp
  rw [e]
  have h4 : (n : ℝ) ≤ 0.51 * t * log 2 / log (2 * t + 1) := by rw [le_div_iff₀ hL]; linarith
  have hpos : 0 ≤ 4 / ((t : ℝ) ^ ((1 : ℝ) / 3) * t) + 1 / (t : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right h4 hpos
  have e2 : 0.51 * t * log 2 / log (2 * t + 1) * (4 / ((t : ℝ) ^ ((1 : ℝ) / 3) * t) + 1 / (t : ℝ) ^ 2) =
      0.51 * (4 * log 2 * (1 / ((t : ℝ) ^ ((1 : ℝ) / 3) * log (2 * t + 1))) +
        log 2 / (t * log (2 * t + 1))) := by
    field_simp
  linarith

theorem fsum3_bound (htd : TwoDraw) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = 2 ^ a) (c : ℕ → ℕ) (a : ℕ) (ha : 7 ≤ a) :
    ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 ≤ Wf ((2 : ℝ) ^ a) := by
  have hf := fib_tt 2 Nat.prime_two S hS a
  set T := fib 2 S a
  set t := 2 ^ a with htdef
  have ht128 : 128 ≤ t := by
    rw [htdef]; calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hdv : ∀ p ∈ T, 2 * t ∣ p - 1 ∧ 1 < p ∧ p ∣ 2 ^ (t / 2) + 1 := by
    intro p hp
    obtain ⟨hpr, hp2, htt⟩ := hf p hp
    obtain ⟨h1, h2⟩ := two_t_dvd p a' hpr hp2 (by omega) htt
    refine ⟨by rw [htdef, ← pow_succ']; exact h1, hpr.one_lt, ?_⟩
    rw [htdef, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; exact h2
  have hcount : ∏ i ∈ range T.card, (2 * t * (i + 1) + 1) ≤ 2 ^ (t / 2) + 1 := by
    have h1 := prod_ge (2 * t) (by omega) T (fun p hp => ⟨(hdv p hp).1, (hdv p hp).2.1⟩)
    have h2 : ∏ p ∈ T, p ∣ 2 ^ (t / 2) + 1 :=
      Finset.prod_primes_dvd _ (fun p hp => (hf p hp).1.prime) (fun p hp => (hdv p hp).2.2)
    exact h1.trans (Nat.le_of_dvd (by positivity) h2)
  have hpow : (2 * t + 1) ^ T.card ≤ 2 ^ (t / 2) + 1 := by
    have : (2 * t + 1) ^ (range T.card).card ≤ ∏ i ∈ range T.card, (2 * t * (i + 1) + 1) :=
      Finset.pow_card_le_prod _ _ _ (fun i _ => by nlinarith)
    rw [Finset.card_range] at this
    omega
  have hW := W_real t T.card ht128 hpow
  have hsum : ∑ p ∈ T, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 ≤
      ∑ p ∈ T, (1 / (p : ℝ) + 4 * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 + 1 / (t : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpr, hp2, htt⟩ := hf p hp
    have := three_draw_bound htd p hpr hp2 (c p)
    rw [htt] at this ⊢
    exact this
  have hinv := sum_inv_le (2 * t) (by omega) T (fun p hp => ⟨(hdv p hp).1, (hdv p hp).2.1⟩)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have : ((t : ℕ) : ℝ) = (2 : ℝ) ^ (a' + 1) := by rw [htdef]; push_cast; rfl
  rw [← this]
  nlinarith

theorem tail2 (B : ℕ) : ∑ a ∈ Ico 7 B, Wf ((2 : ℝ) ^ a) ≤ 0.2978 := by
  set y : ℝ := 1 / (2 : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hc : (1.2598 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := cbrt_ge 2 1.2598 (by norm_num) (by norm_num)
  have hy1 : y ≤ 0.7938 := by rw [hy, div_le_iff₀ (by linarith)]; nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hl2 := log_two_lt
  have hl2' := log_two_gt
  have hl257 : 8 * log 2 ≤ log 257 := by
    have := log_ge_of_pow 257 (by norm_num) 8 1 (by norm_num) (by norm_num)
    simpa using this
  have hterm : ∀ a ∈ Ico 7 B, Wf ((2 : ℝ) ^ a) ≤
      (1 / 2) * (1 / 2 : ℝ) ^ a + (log 2 / 2) * ((a : ℝ) * (1 / 2 : ℝ) ^ a) +
        0.255 * y ^ a + 0.06375 * (1 / 2 : ℝ) ^ a := by
    intro a ha
    have ha7 := (Finset.mem_Ico.mp ha).1
    unfold Wf
    have h2a : (0 : ℝ) < 2 ^ a := by positivity
    have hL : log 257 ≤ log (2 * (2 : ℝ) ^ a + 1) := by
      apply log_le_log (by norm_num)
      have : (2 : ℝ) ^ 7 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha7
      linarith
    have hLp : 0 < log (2 * (2 : ℝ) ^ a + 1) := by have := log_pos (show (1:ℝ) < 257 by norm_num); linarith
    have e1 : (1 + log ((2 : ℝ) ^ a)) / (2 * 2 ^ a) =
        (1 / 2) * (1 / 2 : ℝ) ^ a + (log 2 / 2) * ((a : ℝ) * (1 / 2 : ℝ) ^ a) := by
      rw [log_pow, one_div_pow]; field_simp
    have e3 : y ^ a = 1 / ((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3) := by rw [pow_cbrt 2 (by norm_num) a, hy, one_div_pow]
    have hp3 : 0 < ((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos h2a _
    have b1 : 4 * log 2 * (1 / (((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3) * log (2 * 2 ^ a + 1))) ≤ (1 / 2) * y ^ a := by
      rw [e3]
      have e4 : 4 * log 2 * (1 / (((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3) * log (2 * 2 ^ a + 1))) =
          (4 * log 2 / log (2 * 2 ^ a + 1)) * (1 / ((2 : ℝ) ^ a) ^ ((1 : ℝ) / 3)) := by
        field_simp
      rw [e4]
      have h8 : 4 * log 2 / log (2 * (2 : ℝ) ^ a + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ hLp]; linarith
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have b2 : log 2 / ((2 : ℝ) ^ a * log (2 * 2 ^ a + 1)) ≤ (1 / 8) * (1 / 2 : ℝ) ^ a := by
      have e5 : log 2 / ((2 : ℝ) ^ a * log (2 * 2 ^ a + 1)) =
          (log 2 / log (2 * 2 ^ a + 1)) * (1 / 2 : ℝ) ^ a := by
        rw [one_div_pow]; field_simp
      rw [e5]
      have h8 : log 2 / log (2 * (2 : ℝ) ^ a + 1) ≤ 1 / 8 := by
        rw [div_le_iff₀ hLp]; linarith
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    rw [e1]
    nlinarith
  have hx0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hx1 : (1 / 2 : ℝ) < 1 := by norm_num
  have g1 := geom_tail (1 / 2) hx0 hx1 7 B
  have g2 := arith_geom_tail (1 / 2) hx0 hx1 7 B
  have g3 := geom_tail y hy0.le (by linarith) 7 B
  calc ∑ a ∈ Ico 7 B, Wf ((2 : ℝ) ^ a)
      ≤ ∑ a ∈ Ico 7 B, ((1 / 2) * (1 / 2 : ℝ) ^ a + (log 2 / 2) * ((a : ℝ) * (1 / 2 : ℝ) ^ a) +
          0.255 * y ^ a + 0.06375 * (1 / 2 : ℝ) ^ a) := Finset.sum_le_sum hterm
    _ = (1 / 2) * ∑ a ∈ Ico 7 B, (1 / 2 : ℝ) ^ a +
          (log 2 / 2) * ∑ a ∈ Ico 7 B, (a : ℝ) * (1 / 2 : ℝ) ^ a + 0.255 * ∑ a ∈ Ico 7 B, y ^ a +
          0.06375 * ∑ a ∈ Ico 7 B, (1 / 2 : ℝ) ^ a := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 0.2978 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g2
        norm_num at g1 g2 g3
        have hy7 : y ^ 7 ≤ 0.7938 ^ 7 := pow_le_pow_left₀ hy0.le hy1 7
        have hfrac : y ^ 7 / (1 - y) ≤ 0.7938 ^ 7 / (1 - 0.7938) :=
          div_le_div₀ (by norm_num) hy7 (by norm_num) (by linarith)
        have hl2p : 0 ≤ log 2 / 2 := by positivity
        nlinarith

/-- Bound for the seven Fermat factors. -/
noncomputable def gval (p : ℕ) : ℝ :=
  if p = 3 then 3 / 8 else if p = 5 then 13 / 64 else if p = 17 then 33 / 512 else
  if p = 257 then 57 / 4096 else if p = 65537 then 105 / 32768 else if p = 641 then 597 / 262144 else
  1 / 64

theorem f_le_g (p : ℕ) (hp : p ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ)) (c : ZMod p) :
    (N3 p c : ℝ) / (tt p : ℝ) ^ 3 ≤ gval p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := N3_le_of_check 3 2 3 (by norm_num) tt3 max3_3 c
    rw [tt3]; simp only [gval, if_true]
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_of_check 5 4 13 (by norm_num) tt5 max3_5 c
    rw [tt5]; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_of_check 17 8 33 (by norm_num) tt17 max3_17 c
    rw [tt17]; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_of_check 257 16 57 (by norm_num) tt257 max3_257 c
    rw [tt257]; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_of_check 65537 32 105 (by norm_num) tt65537 max3_65537 c
    rw [tt65537]; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_of_check 641 64 597 (by norm_num) tt641 max3_641 c
    rw [tt641]; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this
  · have := N3_le_sq 6700417 c
    rw [tt6700417] at this ⊢; simp only [gval]; norm_num
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast this

/-- **The union bound for base `2` is `< 1`.** -/
theorem base_two_sum (htd : TwoDraw) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = 2 ^ a) (c : ℕ → ℕ) :
    ∑ p ∈ S, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 < 1 := by
  set B := S.sup (fun p => Nat.log 2 (tt p)) + 8 with hBdef
  have hB : ∀ p ∈ S, Nat.log 2 (tt p) < B := fun p hp => by
    have := Finset.le_sup (f := fun p => Nat.log 2 (tt p)) hp; omega
  have hfib : ∑ p ∈ S, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 =
      ∑ a ∈ range B, ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 := by
    unfold fib
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_range.mpr (hB p hp))]
  rw [hfib, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 7) (by omega : 7 ≤ B)]
  have hsmall : ∑ a ∈ Ico 0 7, ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 ≤ 0.6777 := by
    have e : ∑ a ∈ Ico 0 7, ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 =
        ∑ p ∈ S.filter (fun p => Nat.log 2 (tt p) < 7), (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 := by
      rw [← Finset.range_eq_Ico]
      unfold fib
      rw [← Finset.sum_fiberwise_of_maps_to (s := S.filter (fun p => Nat.log 2 (tt p) < 7))
        (t := range 7) (g := fun p => Nat.log 2 (tt p))
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact Finset.mem_range.mp ha⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [e]
    have hsub : S.filter (fun p => Nat.log 2 (tt p) < 7) ⊆
        ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, _, a, _, hta⟩ := hS p hp1
      rw [hta, Nat.log_pow (by norm_num)] at hp2
      exact small_primes p a hpr (by omega) hta
    calc ∑ p ∈ S.filter (fun p => Nat.log 2 (tt p) < 7), (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3
        ≤ ∑ p ∈ S.filter (fun p => Nat.log 2 (tt p) < 7), gval p :=
          Finset.sum_le_sum (fun p hp => f_le_g p (hsub hp) _)
      _ ≤ ∑ p ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ), gval p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _
          unfold gval; split_ifs <;> norm_num
      _ ≤ 0.6777 := by
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            gval]
          norm_num
  have hbig : ∑ a ∈ Ico 7 B, ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 ≤ 0.2978 := by
    calc ∑ a ∈ Ico 7 B, ∑ p ∈ fib 2 S a, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3
        ≤ ∑ a ∈ Ico 7 B, Wf ((2 : ℝ) ^ a) := by
          apply Finset.sum_le_sum
          intro a ha
          exact fsum3_bound htd S hS c a (Finset.mem_Ico.mp ha).1
      _ ≤ 0.2978 := tail2 B
  linarith

end Erdos10.E2.PPower
