import Mathlib

/-!
# Mertens' second theorem (bounded-error form), proved from Mathlib

Standalone (imports only Mathlib) so that every cluster can use it. The statement is exactly E1's
`Erdos10.E1.MertensReciprocal`:
`∃ C ≥ 0, ∀ x ≥ 2, |∑_{p ≤ x} 1/p − log log x| ≤ C`.

Route: Legendre's formula and Chebyshev's `θ(x) ≤ x log 4` (Mathlib) give Mertens' first theorem
`|∑_{p ≤ n} log p / p − log n| ≤ 9`; discrete summation by parts with weights `1/log n` gives the
second.
-/

namespace Erdos10.MertensProof

open Finset Real

/-- `S n = ∑_{p ≤ n} log p / p`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / p

/-- `T n = ∑_{p ≤ n} 1/p`. -/
noncomputable def T (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p

theorem sum_primesLE_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p = ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert (Nat.notMem_primesLE n), add_comm]
  · simp

/-- `log n! = ∑_{p ≤ n} v_p(n!) log p`. -/
theorem log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  have hsupp : n.factorial.factorization.support ⊆ Nat.primesLE n := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.2 ⟨(hpp.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp), hpp⟩
  have hprod : n.factorial = ∏ p ∈ Nat.primesLE n, p ^ n.factorial.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun p _ => pow_zero p)] at h
    exact h.symm
  have hcast : (n.factorial : ℝ) = ∏ p ∈ Nat.primesLE n, (p : ℝ) ^ n.factorial.factorization p := by
    conv_lhs => rw [hprod]
    push_cast; rfl
  rw [hcast, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast Nat.factorial_le_pow n

theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h1
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp, Real.log_pow] at h2
  linarith

theorem theta_le (n : ℕ) : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

/-- Mertens' first theorem, upper half. -/
theorem S_le (n : ℕ) (hn : 1 ≤ n) : S n ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : ∀ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤
      ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlogp
    have h1 : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p n))]
      have hlog : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpn)
      have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
      calc n / p = n / p ^ 1 := by rw [pow_one]
        _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
          Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have h2 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have := Nat.lt_div_mul_add (a := n) hpp.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp0]
      exact_mod_cast (by nlinarith [this] : n ≤ (n / p + 1) * p)
    exact h2.trans (by exact_mod_cast h1)
  have h1 := Finset.sum_le_sum hv
  rw [← log_factorial_eq] at h1
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p =
      n * S n - ∑ p ∈ Nat.primesLE n, Real.log p := by
    unfold S
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    field_simp
  rw [h2] at h1
  have h3 := log_factorial_le n
  have h4 := theta_le n
  have : n * S n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn0

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
  linarith

theorem telescope (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ioc 1 n, (f (m - 1) - f m) = f 1 - f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [Finset.sum_Ioc_succ_top (by omega), ih h]
      simp

/-- `∑_{2 ≤ m ≤ n} m^{-3/2} ≤ 2`. -/
theorem sum_inv_sqrt_cube_le (n : ℕ) :
    ∑ m ∈ Finset.Ioc 1 n, 1 / (Real.sqrt m) ^ 3 ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hterm : ∀ m ∈ Finset.Ioc 1 n, 1 / (Real.sqrt m) ^ 3 ≤
      2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ)) - 2 * (1 / Real.sqrt m) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Ioc.1 hm).1
    set a := Real.sqrt ((m - 1 : ℕ) : ℝ)
    set b := Real.sqrt m
    have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m - 1 by omega))
    have hb : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
    have ha2 : a ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = m := Real.sq_sqrt (by positivity)
    have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hab : a ≤ b := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff : (b - a) * (b + a) = 1 := by nlinarith
    rw [show 2 * (1 / a) - 2 * (1 / b) = 2 * (b - a) / (a * b) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- 1 * (a b) ≤ 2 (b − a) b³
    have h1 : b - a = 1 / (b + a) := by field_simp; linarith
    rw [h1]
    rw [show 2 * (1 / (b + a)) * b ^ 3 = 2 * b ^ 3 / (b + a) by ring, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos ha hb]
  refine (Finset.sum_le_sum hterm).trans ?_
  have ht := telescope (fun m => 2 * (1 / Real.sqrt (m : ℝ))) n h
  rw [ht]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one]
  have : 0 ≤ 2 * (1 / Real.sqrt n) := by positivity
  linarith

theorem sum_log_div_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1)) ≤ 8 := by
  have hsub : Nat.primesLE n ⊆ Finset.Ioc 1 n := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
    exact Finset.mem_Ioc.2 ⟨hpp.one_lt, hpn⟩
  calc ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1))
      ≤ ∑ p ∈ Nat.primesLE n, 4 * (1 / (Real.sqrt p) ^ 3) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hp0 : (0 : ℝ) < p := by linarith
        have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
        have hs2 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0.le
        have hl := log_le_two_sqrt hp0
        rw [div_le_iff₀ (by nlinarith)]
        have hs3 : Real.sqrt p ^ 3 = p * Real.sqrt p := by
          rw [show Real.sqrt p ^ 3 = Real.sqrt p ^ 2 * Real.sqrt p by ring, hs2]
        rw [hs3, show 4 * (1 / (p * Real.sqrt p)) * (p * (p - 1)) = 4 * (p - 1) / Real.sqrt p by
          field_simp, le_div_iff₀ hs]
        nlinarith
    _ = 4 * ∑ p ∈ Nat.primesLE n, 1 / (Real.sqrt p) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ 4 * ∑ m ∈ Finset.Ioc 1 n, 1 / (Real.sqrt m) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_cube_le n) (by norm_num)
    _ = 8 := by norm_num

/-- Mertens' first theorem, lower half. -/
theorem S_ge (n : ℕ) (hn : 1 ≤ n) : Real.log n - 9 ≤ S n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : ∀ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p ≤
      n * (Real.log p / p + Real.log p / (p * (p - 1))) := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have h1 := Nat.factorization_factorial_le_div_pred hpp n
    have h2 : (((n / (p - 1) : ℕ)) : ℝ) ≤ n / (p - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)
      rwa [Nat.cast_sub hpp.one_lt.le, Nat.cast_one] at this
    have h1' : ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((n.factorial.factorization p : ℕ) : ℝ) ≤ n / (p - 1) := h1'.trans h2
    have e : n * (Real.log p / p + Real.log p / (p * (p - 1))) = n / (p - 1) * Real.log p := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 hlogp
  have h1 := Finset.sum_le_sum hv
  rw [← log_factorial_eq, ← Finset.mul_sum, Finset.sum_add_distrib] at h1
  have h2 := log_factorial_ge n
  have h3 := sum_log_div_le n
  unfold S
  have : n * (Real.log n - 9) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / p := by nlinarith
  exact le_of_mul_le_mul_left this hn0

theorem abs_S_sub_log (n : ℕ) (hn : 1 ≤ n) : |S n - Real.log n| ≤ 9 := by
  have h1 := S_le n hn
  have h2 := S_ge n hn
  have h4 : Real.log 4 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]; constructor <;> linarith

/-- Summation by parts. -/
theorem T_eq (N : ℕ) (hN : 2 ≤ N) :
    T N = S N / Real.log N + ∑ n ∈ Finset.Ico 2 N, S n * (1 / Real.log n - 1 / Real.log (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hP : Nat.primesLE 2 = {2} := by
      ext p; simp only [Nat.mem_primesLE, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; have := h2.two_le; omega
      · rintro rfl; exact ⟨le_rfl, Nat.prime_two⟩
    simp only [T, S, hP, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    field_simp
  | succ N hN ih =>
    have hl : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    rw [Finset.sum_Ico_succ_top hN, ← add_assoc]
    have hT : T (N + 1) = T N + if (N + 1).Prime then 1 / ((N : ℝ) + 1) else 0 := by
      unfold T; rw [sum_primesLE_succ]; push_cast; rfl
    have hS : S (N + 1) = S N + if (N + 1).Prime then Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) else 0 := by
      unfold S; rw [sum_primesLE_succ]; push_cast; rfl
    rw [hT, hS, ih]
    push_cast
    split_ifs
    · field_simp; ring
    · field_simp; ring

theorem loglog_diff (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
        (1 - Real.log n / Real.log ((n : ℝ) + 1)) ∧
    (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
        (1 - Real.log n / Real.log ((n : ℝ) + 1)) ≤ 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set u := Real.log n
  set v := Real.log ((n : ℝ) + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : Real.log 2 ≤ u := Real.log_le_log (by norm_num) hn2
  have hu : 0 < u := by linarith
  have huv : u ≤ v := Real.log_le_log hn0 (by linarith)
  have hv : 0 < v := by linarith
  have hvu : v - u ≤ 1 / n := by
    have : v - u = Real.log (((n : ℝ) + 1) / n) := by
      rw [Real.log_div (by positivity) hn0.ne']
    rw [this]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hvu0 : 0 ≤ v - u := by linarith
  have hlog : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv.ne' hu.ne').symm
  have hlow : 1 - u / v ≤ Real.log (v / u) := by
    have := Real.log_le_sub_one_of_pos (show 0 < u / v by positivity)
    rw [Real.log_div hu.ne' hv.ne'] at this
    rw [Real.log_div hv.ne' hu.ne']
    linarith
  have hup : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  constructor
  · rw [hlog]; linarith
  · rw [hlog]
    have e : v / u - 1 - (1 - u / v) = (v - u) ^ 2 / (u * v) := by field_simp
    have h1 : (v - u) ^ 2 / (u * v) ≤ (1 / n) ^ 2 / (Real.log 2 * Real.log 2) := by
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hvu0 hvu 2) (by positivity)
      exact mul_le_mul hu2 (hu2.trans huv) hl2.le hu.le
    have e2 : (1 / (n : ℝ)) ^ 2 / (Real.log 2 * Real.log 2) = 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
      ring
    linarith

theorem sum_inv_sq_le (N : ℕ) : ∑ n ∈ Finset.Ico 2 N, 1 / (n : ℝ) ^ 2 ≤ 1 := by
  have hterm : ∀ n ∈ Finset.Ico 2 N, 1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.1 hn).1
    have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rcases Nat.lt_or_ge N 2 with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp
  · have hIco : Finset.Ico 2 N = Finset.Ioc 1 (N - 1) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hIco, telescope (fun m => 1 / (m : ℝ)) (N - 1) (by omega)]
    simp only [Nat.cast_one, div_one]
    have : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
    linarith

/-- **Mertens' second theorem** at integers. -/
theorem abs_T_sub (N : ℕ) (hN : 2 ≤ N) :
    |T N - Real.log (Real.log N)| ≤
      1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2 + 18 / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  set R : ℕ → ℝ := fun n => S n - Real.log n
  have hR : ∀ n, 1 ≤ n → |R n| ≤ 9 := fun n hn => abs_S_sub_log n hn
  set w : ℕ → ℝ := fun n => 1 / Real.log n - 1 / Real.log (n + 1)
  have hw0 : ∀ n ∈ Finset.Ico 2 N, 0 ≤ w n := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
    have h1 : 0 < Real.log n := Real.log_pos (by linarith)
    have h2 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    simp only [w]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 h2
  have hwsum : ∑ n ∈ Finset.Ico 2 N, w n = 1 / Real.log 2 - 1 / Real.log N := by
    have hIco : Finset.Ico 2 N = Finset.Ioc 1 (N - 1) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    have := telescope (fun m => 1 / Real.log ((m : ℝ) + 1)) (N - 1) (by omega)
    rw [hIco]
    have e : ∀ m ∈ Finset.Ioc 1 (N - 1), w m = 1 / Real.log (((m - 1 : ℕ) : ℝ) + 1) - 1 / Real.log ((m : ℝ) + 1) := by
      intro m hm
      have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by have := (Finset.mem_Ioc.1 hm).1; omega)]; simp
      simp only [w, this]
    rw [Finset.sum_congr rfl e, this]
    have h1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; simp
    rw [h1]; norm_num
  rw [T_eq N hN]
  -- split S = log + R
  have hsplit : S N / Real.log N + ∑ n ∈ Finset.Ico 2 N, S n * w n =
      (1 + ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1))) +
        (R N / Real.log N + ∑ n ∈ Finset.Ico 2 N, R n * w n) := by
    have e1 : S N / Real.log N = 1 + R N / Real.log N := by
      have : Real.log (N : ℝ) ≠ 0 := (hl2.trans_le hlN).ne'
      simp only [R]; field_simp; ring
    have e2 : ∀ n ∈ Finset.Ico 2 N, S n * w n = (1 - Real.log n / Real.log ((n : ℝ) + 1)) + R n * w n := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      have h1 : 0 < Real.log n := Real.log_pos (by linarith)
      have h2 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      simp only [R, w]; field_simp; ring
    rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib]; ring
  change |S N / Real.log N + ∑ n ∈ Finset.Ico 2 N, S n * w n - Real.log (Real.log N)| ≤ _
  rw [hsplit]
  -- error part
  have herr : |R N / Real.log N + ∑ n ∈ Finset.Ico 2 N, R n * w n| ≤ 18 / Real.log 2 := by
    have h1 : |R N / Real.log N| ≤ 9 / Real.log 2 := by
      rw [abs_div, abs_of_pos (hl2.trans_le hlN : 0 < Real.log N)]
      calc |R N| / Real.log N ≤ 9 / Real.log N := div_le_div_of_nonneg_right (hR N (by omega)) (by linarith)
        _ ≤ 9 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num) hl2 hlN
    have h2 : |∑ n ∈ Finset.Ico 2 N, R n * w n| ≤ 9 / Real.log 2 := by
      calc |∑ n ∈ Finset.Ico 2 N, R n * w n| ≤ ∑ n ∈ Finset.Ico 2 N, |R n * w n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico 2 N, 9 * w n := by
            apply Finset.sum_le_sum
            intro n hn
            rw [abs_mul, abs_of_nonneg (hw0 n hn)]
            exact mul_le_mul_of_nonneg_right (hR n (by have := (Finset.mem_Ico.1 hn).1; omega)) (hw0 n hn)
        _ = 9 * (1 / Real.log 2 - 1 / Real.log N) := by rw [← Finset.mul_sum, hwsum]
        _ ≤ 9 / Real.log 2 := by
            have : 0 ≤ 1 / Real.log N := by have := hl2.trans_le hlN; positivity
            linarith [show 9 * (1 / Real.log 2) = 9 / Real.log 2 by ring]
    calc |R N / Real.log N + ∑ n ∈ Finset.Ico 2 N, R n * w n| ≤
        |R N / Real.log N| + |∑ n ∈ Finset.Ico 2 N, R n * w n| := abs_add_le _ _
      _ ≤ 9 / Real.log 2 + 9 / Real.log 2 := add_le_add h1 h2
      _ = 18 / Real.log 2 := by ring
  -- main part
  have hmain : |1 + ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) - Real.log (Real.log N)| ≤
      1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2 := by
    have htel : ∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
        Real.log (Real.log N) - Real.log (Real.log 2) := by
      have hIco : Finset.Ico 2 N = Finset.Ioc 1 (N - 1) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      have := telescope (fun m => -Real.log (Real.log ((m : ℝ) + 1))) (N - 1) (by omega)
      rw [hIco]
      have e : ∀ m ∈ Finset.Ioc 1 (N - 1), Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m) =
          -Real.log (Real.log (((m - 1 : ℕ) : ℝ) + 1)) - -Real.log (Real.log ((m : ℝ) + 1)) := by
        intro m hm
        have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub (by have := (Finset.mem_Ioc.1 hm).1; omega)]; simp
        rw [this]; ring
      rw [Finset.sum_congr rfl e, this]
      have h1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; simp
      rw [h1]; norm_num; ring
    set D := ∑ n ∈ Finset.Ico 2 N, ((Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
        (1 - Real.log n / Real.log ((n : ℝ) + 1)))
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun n hn => (loglog_diff n (Finset.mem_Ico.1 hn).1).1
    have hD1 : D ≤ 1 / (Real.log 2) ^ 2 := by
      calc D ≤ ∑ n ∈ Finset.Ico 2 N, 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun n hn => (loglog_diff n (Finset.mem_Ico.1 hn).1).2
        _ = 1 / (Real.log 2) ^ 2 * ∑ n ∈ Finset.Ico 2 N, 1 / (n : ℝ) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 1 / (Real.log 2) ^ 2 * 1 := by gcongr; exact sum_inv_sq_le N
        _ = 1 / (Real.log 2) ^ 2 := mul_one _
    have hDeq : D = (Real.log (Real.log N) - Real.log (Real.log 2)) -
        ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) := by
      simp only [D]; rw [Finset.sum_sub_distrib, htel]
    have : 1 + ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) - Real.log (Real.log N) =
        1 - Real.log (Real.log 2) - D := by rw [hDeq]; ring
    rw [this, abs_le]
    have := neg_abs_le (Real.log (Real.log 2))
    have := le_abs_self (Real.log (Real.log 2))
    have : 0 ≤ 1 / (Real.log 2) ^ 2 := by positivity
    constructor <;> linarith
  calc |1 + ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) +
        (R N / Real.log N + ∑ n ∈ Finset.Ico 2 N, R n * w n) - Real.log (Real.log N)|
      = |(1 + ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) - Real.log (Real.log N)) +
          (R N / Real.log N + ∑ n ∈ Finset.Ico 2 N, R n * w n)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2) + 18 / Real.log 2 := add_le_add hmain herr

end Erdos10.MertensProof

namespace Erdos10

open Erdos10.MertensProof in
/-- **Mertens' second theorem** (bounded-error form), exactly E1's `MertensReciprocal`, proved from
Mathlib. -/
theorem mertensReciprocal_proof : ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 2≤x →
    |(∑ p∈Nat.primesLE ⌊x⌋₊, (1:ℝ)/p)-Real.log (Real.log x)| ≤ C := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2 + 18 / Real.log 2 + 1 / Real.log 2,
    by positivity, ?_⟩
  intro x hx
  set N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := abs_T_sub N hN
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlNpos : 0 < Real.log N := hl2.trans_le hlN
  have hlx : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hll : |Real.log (Real.log x) - Real.log (Real.log N)| ≤ 1 / Real.log 2 := by
    have h0 : 0 ≤ Real.log (Real.log x) - Real.log (Real.log N) :=
      sub_nonneg.2 (Real.log_le_log hlNpos hlx)
    rw [abs_of_nonneg h0, ← Real.log_div (by linarith) hlNpos.ne']
    have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.log x / Real.log N by
      exact div_pos (by linarith) hlNpos)
    have h3 : Real.log x - Real.log N ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show 0 < x / N by positivity)
      have : x / N - 1 ≤ 1 := by
        rw [div_sub_one (by linarith), div_le_one (by linarith)]; linarith
      linarith
    have h4 : Real.log x / Real.log N - 1 ≤ 1 / Real.log 2 := by
      rw [div_sub_one hlNpos.ne', div_le_div_iff₀ hlNpos hl2]
      nlinarith
    linarith
  have hT : (∑ p∈Nat.primesLE N, (1:ℝ)/p) = T N := rfl
  rw [hT]
  calc |T N - Real.log (Real.log x)| = |(T N - Real.log (Real.log N)) - (Real.log (Real.log x) - Real.log (Real.log N))| := by
        ring_nf
    _ ≤ |T N - Real.log (Real.log N)| + |Real.log (Real.log x) - Real.log (Real.log N)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 hll

end Erdos10
