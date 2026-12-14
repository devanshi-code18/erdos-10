import E3.RU1Euler
import E3.RU1Apply
import E3.Discharged

/-!
# Theorem R, U1: the sums over `p` for fixed `(ℓ*, g, T)`

`p` runs over `(g⁴, g⁴Y⁴]`, cut into `J = 4(⌊log₂ Y⌋ + 1)` dyadic blocks `[g⁴2^j, g⁴2^{j+1})`.
* `S_small`: the dimension-2 sieve (`sieve_N`, with `w = √g`) in each block.
* `S_large`: the trivial count `#{p ∈ [N,2N) : q ∣ p − 1} ≤ N/q + 1` in each block.
-/

namespace E3.R.U1

open Finset Real

/-! ### Dyadic blocks -/

theorem sum_blocks (A Y : ℕ) (hA : 1 ≤ A) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ (Finset.Ioc A (A * Y ^ 4)).filter P, f p ≤
      ∑ j ∈ Finset.range (4 * (Nat.log 2 Y + 1)),
        ∑ p ∈ (Finset.Ico (A * 2 ^ j) (A * 2 ^ j + A * 2 ^ j)).filter P, f p := by
  set J := 4 * (Nat.log 2 Y + 1)
  have hmaps : ∀ p ∈ (Finset.Ioc A (A * Y ^ 4)).filter P, Nat.log 2 (p / A) ∈ Finset.range J := by
    intro p hp
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpA, hpY⟩ := Finset.mem_Ioc.1 h1
    have hd0 : p / A ≠ 0 := (Nat.div_pos hpA.le (by omega)).ne'
    have hdY : p / A ≤ Y ^ 4 := Nat.div_le_of_le_mul hpY
    have hY : Y ^ 4 < 2 ^ J := by
      have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) Y
      calc Y ^ 4 < (2 ^ (Nat.log 2 Y + 1)) ^ 4 := Nat.pow_lt_pow_left h (by norm_num)
        _ = 2 ^ J := by rw [← pow_mul, mul_comm]
    exact Finset.mem_range.2 (Nat.log_lt_of_lt_pow hd0 (lt_of_le_of_lt hdY hY))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hf p
  intro p hp
  obtain ⟨hp1, hpj⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, hP⟩ := Finset.mem_filter.1 hp1
  obtain ⟨hpA, -⟩ := Finset.mem_Ioc.1 h1
  have hd0 : p / A ≠ 0 := (Nat.div_pos hpA.le (by omega)).ne'
  have hlo : 2 ^ j ≤ p / A := hpj ▸ Nat.pow_log_le_self 2 hd0
  have hhi : p / A < 2 ^ (j + 1) := hpj ▸ Nat.lt_pow_succ_log_self (by norm_num) _
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, hP⟩
  · calc A * 2 ^ j ≤ A * (p / A) := Nat.mul_le_mul_left _ hlo
      _ ≤ p := Nat.mul_div_le p A
  · have := (Nat.div_lt_iff_lt_mul (by omega)).1 hhi
    rw [pow_succ] at this; linarith

theorem J_le (Y : ℕ) (hY : 2 ≤ Y) : ((4 * (Nat.log 2 Y + 1) : ℕ) : ℝ) ≤ 12 * Real.log Y := by
  have hl2 := Real.log_two_gt_d9
  have hY' : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY'
  have hn : (Nat.log 2 Y : ℝ) * Real.log 2 ≤ Real.log Y := by
    have h := Nat.pow_log_le_self 2 (show Y ≠ 0 by omega)
    have h' : ((2 ^ Nat.log 2 Y : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  push_cast
  nlinarith

/-! ### The trivial count in one block -/

theorem block_trivial (N q : ℕ) (hq : 0 < q) (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ (Finset.Ico N (N + N)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ P p), (1 : ℝ) / p ≤ 2 / q := by
  set A := (Finset.Ico N (N + N)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ P p)
  have hcnt := count_ap q N N hq (fun _ => {0}) ∅ (by simp)
  simp only [Finset.prod_empty, mul_one, Finset.filter_true_of_mem, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true] at hcnt
  have hsub : A ⊆ (Finset.Ico N (N + N)).filter (fun n => n % q = 1 % q) := by
    intro p hp
    obtain ⟨h1, hpp, hdv, -⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    have h2 := hpp.two_le
    obtain ⟨m, hm⟩ := hdv
    have : p = q * m + 1 := by omega
    rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  have hA : (A.card : ℝ) ≤ N / q + 1 := by
    have h1 : (A.card : ℝ) ≤ ((Finset.Ico N (N + N)).filter (fun n => n % q = 1 % q)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := (abs_le.1 hcnt).2
    linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ p ∈ A, (1 : ℝ) / p ≤ 1 / N ∧ (1 : ℝ) / p ≤ 1 / q := by
    intro p hp
    obtain ⟨h1, hpp, hdv, -⟩ := Finset.mem_filter.1 hp
    have hpN := (Finset.mem_Ico.1 h1).1
    have hpq : q < p := by
      have := Nat.le_of_dvd (by have := hpp.two_le; omega) hdv; omega
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    exact ⟨one_div_le_one_div_of_le hN' (by exact_mod_cast hpN),
      one_div_le_one_div_of_le hq' (by exact_mod_cast hpq.le)⟩
  rcases le_or_gt q N with hqN | hqN
  · calc ∑ p ∈ A, (1 : ℝ) / p ≤ ∑ p ∈ A, (1 : ℝ) / N := Finset.sum_le_sum fun p hp => (hterm p hp).1
      _ = A.card / N := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (N / q + 1) / N := div_le_div_of_nonneg_right hA hN'.le
      _ = 1 / q + 1 / N := by field_simp
      _ ≤ 2 / q := by
          have : (1 : ℝ) / N ≤ 1 / q := one_div_le_one_div_of_le hq' (by exact_mod_cast hqN)
          have e2 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
          linarith
  · have hA1 : A.card ≤ 1 := by
      have : (N : ℝ) / q < 1 := by rw [div_lt_one hq']; exact_mod_cast hqN
      have : (A.card : ℝ) < 2 := by linarith
      have h : A.card < 2 := by exact_mod_cast this
      omega
    calc ∑ p ∈ A, (1 : ℝ) / p ≤ ∑ p ∈ A, (1 : ℝ) / q := Finset.sum_le_sum fun p hp => (hterm p hp).2
      _ = A.card / q := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 / q := div_le_div_of_nonneg_right (by exact_mod_cast hA1) hq'.le
      _ ≤ 2 / q := div_le_div_of_nonneg_right (by norm_num) hq'.le

/-! ### The modulus `q = g ℓ* ∏T` -/

theorem PR_mem {Y l ℓ : ℕ} : ℓ ∈ PR Y l ↔ ℓ.Prime ∧ l < ℓ ∧ ℓ ≤ Y := by
  unfold PR; rw [Finset.mem_filter, Finset.mem_range]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩

theorem totient_prod_primes (T : Finset ℕ) (hT : ∀ t ∈ T, t.Prime) :
    ((∏ t ∈ T, t).totient : ℝ) = ∏ t ∈ T, ((t : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hap := hT a (Finset.mem_insert_self _ _)
    have hT' : ∀ t ∈ T, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime a (∏ t ∈ T, t) := by
      apply Nat.Coprime.prod_right
      intro t ht
      rw [Nat.coprime_primes hap (hT' t ht)]
      exact fun h => ha (h ▸ ht)
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.cast_mul, Nat.totient_prime hap, ih hT',
      Finset.prod_insert ha, Nat.cast_sub hap.one_le, Nat.cast_one]

theorem totient_q {Y l g : ℕ} {T : Finset ℕ} (hl : l.Prime) (hg0 : g ≠ 0) (hg : ∀ ℓ ∈ g.primeFactors, ℓ < l)
    (hT : T ⊆ PR Y l) :
    ((g * l * ∏ t ∈ T, t).totient : ℝ) = g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1) := by
  have hTp : ∀ t ∈ T, t.Prime := fun t ht => (PR_mem.1 (hT ht)).1
  have hgl : Nat.Coprime g l := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
    intro h
    have := hg l (Nat.mem_primeFactors.2 ⟨hl, h, hg0⟩); omega
  have hglT : Nat.Coprime (g * l) (∏ t ∈ T, t) := by
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨htp, hlt, -⟩ := PR_mem.1 (hT ht)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd htp]
    intro h
    rcases (Nat.Prime.dvd_mul htp).1 h with h1 | h1
    · have := hg t (Nat.mem_primeFactors.2 ⟨htp, h1, hg0⟩); omega
    · have := (Nat.prime_dvd_prime_iff_eq htp hl).1 h1; omega
  rw [Nat.totient_mul hglT, Nat.totient_mul hgl, Nat.cast_mul, Nat.cast_mul, Nat.totient_prime hl,
    totient_prod_primes T hTp, Nat.cast_sub hl.one_le, Nat.cast_one]

/-! ### `S_large` -/

theorem S_large (Y g q : ℕ) (hY : 2 ≤ Y) (hg : 1 ≤ g) (hq : 0 < q) (P : ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ P p), (1 : ℝ) / p
      ≤ 24 * Real.log Y / q := by
  have hA : 1 ≤ g ^ 4 := Nat.one_le_pow _ _ hg
  refine (sum_blocks (g ^ 4) Y hA _ _ (fun p => by positivity)).trans ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc ∑ j ∈ Finset.range (4 * (Nat.log 2 Y + 1)), ∑ p ∈ (Finset.Ico (g ^ 4 * 2 ^ j) (g ^ 4 * 2 ^ j + g ^ 4 * 2 ^ j)).filter
        (fun p => p.Prime ∧ q ∣ p - 1 ∧ P p), (1 : ℝ) / p
      ≤ ∑ j ∈ Finset.range (4 * (Nat.log 2 Y + 1)), (2 : ℝ) / q :=
        Finset.sum_le_sum fun j _ => block_trivial _ q hq (Nat.mul_pos (by omega) (by positivity)) P
    _ = ((4 * (Nat.log 2 Y + 1) : ℕ) : ℝ) * (2 / q) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 12 * Real.log Y * (2 / q) := mul_le_mul_of_nonneg_right (J_le Y hY) (by positivity)
    _ = 24 * Real.log Y / q := by ring

end E3.R.U1
