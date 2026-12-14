import Mathlib

/-!
# Mertens' second theorem with the Meissel–Mertens constant, proved from Mathlib

Standalone (imports only Mathlib). Proves, verbatim, the statement

`∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x →
  |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - B|
    ≤ C / Real.log x`.

Route: Legendre's formula and Chebyshev's `θ(x) ≤ x log 4` (Mathlib) give Mertens' first theorem
`|∑_{p ≤ n} log p / p − log n| ≤ 9`. Discrete summation by parts with weights `1/log n` writes
`∑_{p ≤ N} 1/p = log log N + (1 − log log 2 − ∑_{n<N} d_n + ∑_{n<N} e_n) + R_N / log N`,
where `0 ≤ d_n ≪ 1/n²`, `|e_n| ≤ 9 (1/log n − 1/log(n+1))` and `|R_N| ≤ 9`. Both series converge
absolutely with tails `O(1/log N)`, which defines `B` and gives the error `O(1/log x)`.
-/

namespace Erdos10.Mertens2Proof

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

/-! ### The constant and the decaying error -/

/-- `w n = 1/log n − 1/log(n+1)` for `n ≥ 2`, else `0`. -/
noncomputable def w (n : ℕ) : ℝ :=
  if 2 ≤ n then 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) else 0

/-- `R n = S n − log n`. -/
noncomputable def R (n : ℕ) : ℝ := S n - Real.log n

/-- The defect `d n = (log log(n+1) − log log n) − (1 − log n / log(n+1))` for `n ≥ 2`. -/
noncomputable def d (n : ℕ) : ℝ :=
  if 2 ≤ n then (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
    (1 - Real.log n / Real.log ((n : ℝ) + 1)) else 0

/-- `e n = R n · w n`. -/
noncomputable def e (n : ℕ) : ℝ := R n * w n

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  split_ifs with h
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h1 : 0 < Real.log n := Real.log_pos (by linarith)
    have h2 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 h2
  · exact le_rfl

theorem w_partial (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    ∑ i ∈ Finset.range m, w (i + N) = 1 / Real.log N - 1 / Real.log ((N : ℝ) + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold w
    rw [if_pos (by omega)]
    push_cast
    ring_nf

theorem w_sum_range (m : ℕ) : ∑ n ∈ Finset.range m, w n ≤ 1 / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge m 2 with h | h
  · have : ∀ n ∈ Finset.range m, w n = 0 := by
      intro n hn
      have := Finset.mem_range.1 hn
      unfold w; rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]; positivity
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 + k := ⟨m - 2, by omega⟩
    rw [Finset.sum_range_add]
    have h0 : ∑ n ∈ Finset.range 2, w n = 0 := by
      simp [Finset.sum_range_succ, w]
    have h1 : ∑ i ∈ Finset.range k, w (2 + i) = 1 / Real.log 2 - 1 / Real.log (2 + (k : ℝ)) := by
      have := w_partial 2 le_rfl k
      push_cast at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [h0, h1, zero_add]
    have : 0 ≤ 1 / Real.log (2 + (k : ℝ)) := by
      apply div_nonneg zero_le_one
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    linarith

theorem summable_w : Summable w := summable_of_sum_range_le w_nonneg w_sum_range

/-- `c = 1/(log 2)²`. -/
noncomputable def c : ℝ := 1 / (Real.log 2) ^ 2

theorem c_nonneg : 0 ≤ c := by unfold c; positivity

theorem d_nonneg (n : ℕ) : 0 ≤ d n := by
  unfold d
  split_ifs with h
  · exact (loglog_diff n h).1
  · exact le_rfl

theorem d_le (n : ℕ) : d n ≤ c * (1 / (n : ℝ) ^ 2) := by
  unfold d c
  split_ifs with h
  · exact (loglog_diff n h).2
  · positivity

theorem summable_d : Summable d :=
  Summable.of_nonneg_of_le d_nonneg d_le
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left c)

theorem abs_e_le (n : ℕ) : |e n| ≤ 9 * w n := by
  unfold e
  rw [abs_mul, abs_of_nonneg (w_nonneg n)]
  by_cases h : 2 ≤ n
  · exact mul_le_mul_of_nonneg_right (abs_S_sub_log n (by omega)) (w_nonneg n)
  · have : w n = 0 := by unfold w; rw [if_neg h]
    rw [this]; simp

theorem summable_e : Summable e :=
  Summable.of_norm_bounded (summable_w.mul_left 9) (fun n => by
    rw [Real.norm_eq_abs]; exact abs_e_le n)

theorem inv_sq_partial (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / ((i + N : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) - 1 / ((N : ℝ) + m - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hstep : 1 / ((m + N : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) + m - 1) - 1 / ((N : ℝ) + (m + 1 : ℕ) - 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ N + m - 1 := by linarith
      rw [show (N : ℝ) + (m + 1) - 1 = N + m by ring]
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    linarith

theorem d_tail (N : ℕ) (hN : 2 ≤ N) : ∑' i, d (i + N) ≤ c * (2 / Real.log N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hbound : c * (1 / ((N : ℝ) - 1)) ≤ c * (2 / Real.log N) := by
    apply mul_le_mul_of_nonneg_left _ c_nonneg
    have hlog : Real.log N ≤ N - 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith); linarith
    rw [div_le_div_iff₀ (by linarith) hlN]
    linarith
  refine le_trans ?_ hbound
  apply Real.tsum_le_of_sum_range_le (fun i => d_nonneg _)
  intro m
  calc ∑ i ∈ Finset.range m, d (i + N) ≤ ∑ i ∈ Finset.range m, c * (1 / ((i + N : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => d_le _
    _ = c * ∑ i ∈ Finset.range m, 1 / ((i + N : ℕ) : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ c * (1 / ((N : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ c_nonneg
        refine (inv_sq_partial N hN m).trans ?_
        have : 0 ≤ 1 / ((N : ℝ) + m - 1) := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          apply div_nonneg zero_le_one; linarith
        linarith

theorem w_tail (N : ℕ) (hN : 2 ≤ N) : ∑' i, w (i + N) ≤ 1 / Real.log N := by
  apply Real.tsum_le_of_sum_range_le (fun i => w_nonneg _)
  intro m
  rw [w_partial N hN m]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 ≤ 1 / Real.log ((N : ℝ) + m) := by
    apply div_nonneg zero_le_one
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  linarith

theorem e_tail (N : ℕ) (hN : 2 ≤ N) : |∑' i, e (i + N)| ≤ 9 / Real.log N := by
  have hse : Summable (fun i => e (i + N)) := (summable_nat_add_iff N).2 summable_e
  have hsw : Summable (fun i => w (i + N)) := (summable_nat_add_iff N).2 summable_w
  have hsabs : Summable (fun i => |e (i + N)|) := hse.abs
  calc |∑' i, e (i + N)| ≤ ∑' i, |e (i + N)| := by
        have := norm_tsum_le_tsum_norm (f := fun i => e (i + N)) (by simpa [Real.norm_eq_abs] using hsabs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' i, 9 * w (i + N) := hsabs.tsum_le_tsum (fun i => abs_e_le _) (hsw.mul_left 9)
    _ = 9 * ∑' i, w (i + N) := tsum_mul_left
    _ ≤ 9 * (1 / Real.log N) := mul_le_mul_of_nonneg_left (w_tail N hN) (by norm_num)
    _ = 9 / Real.log N := by ring

/-- The Meissel–Mertens constant, in this normalisation. -/
noncomputable def B : ℝ := 1 - Real.log (Real.log 2) - ∑' n, d n + ∑' n, e n

theorem sum_range_if (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (if 2 ≤ n then f n else 0) = ∑ n ∈ Finset.Ico 2 N, f n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- Exact decomposition at integers. -/
theorem T_decomp (N : ℕ) (hN : 2 ≤ N) :
    T N = Real.log (Real.log N) + (1 - Real.log (Real.log 2) - ∑ n ∈ Finset.range N, d n +
      ∑ n ∈ Finset.range N, e n) + R N / Real.log N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  rw [T_eq N hN]
  have hd : ∑ n ∈ Finset.range N, d n = ∑ n ∈ Finset.Ico 2 N,
      ((Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
        (1 - Real.log n / Real.log ((n : ℝ) + 1))) := by
    unfold d; exact sum_range_if _ N
  have he : ∑ n ∈ Finset.range N, e n = ∑ n ∈ Finset.Ico 2 N,
      R n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    unfold e w
    rw [← sum_range_if]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have htel : ∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
      Real.log (Real.log N) - Real.log (Real.log 2) := by
    have hIco : Finset.Ico 2 N = Finset.Ioc 1 (N - 1) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    have := telescope (fun m => -Real.log (Real.log ((m : ℝ) + 1))) (N - 1) (by omega)
    rw [hIco]
    have e' : ∀ m ∈ Finset.Ioc 1 (N - 1), Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m) =
        -Real.log (Real.log (((m - 1 : ℕ) : ℝ) + 1)) - -Real.log (Real.log ((m : ℝ) + 1)) := by
      intro m hm
      have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by have := (Finset.mem_Ioc.1 hm).1; omega)]; simp
      rw [this]; ring
    rw [Finset.sum_congr rfl e', this]
    have h1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; simp
    rw [h1]; norm_num; ring
  have hmain : ∑ n ∈ Finset.Ico 2 N, S n * (1 / Real.log n - 1 / Real.log (n + 1)) =
      ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) +
        ∑ n ∈ Finset.Ico 2 N, R n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
    have h1 : 0 < Real.log n := Real.log_pos (by linarith)
    have h2 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    unfold R; push_cast; field_simp; ring
  have hfirst : S N / Real.log N = 1 + R N / Real.log N := by
    unfold R; field_simp; ring
  have hd' : ∑ n ∈ Finset.Ico 2 N, ((Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) -
        (1 - Real.log n / Real.log ((n : ℝ) + 1))) =
      (Real.log (Real.log N) - Real.log (Real.log 2)) -
        ∑ n ∈ Finset.Ico 2 N, (1 - Real.log n / Real.log ((n : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib, htel]
  rw [hmain, hfirst, he, hd, hd']
  ring

theorem T_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |T N - Real.log (Real.log N) - B| ≤ (18 + 2 * c) / Real.log N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hdsplit := summable_d.sum_add_tsum_nat_add N
  have hesplit := summable_e.sum_add_tsum_nat_add N
  have hkey : T N - Real.log (Real.log N) - B =
      ∑' i, d (i + N) - ∑' i, e (i + N) + R N / Real.log N := by
    rw [T_decomp N hN]; unfold B; rw [← hdsplit, ← hesplit]; ring
  rw [hkey]
  have h1 : |∑' i, d (i + N)| ≤ c * (2 / Real.log N) := by
    rw [abs_of_nonneg (tsum_nonneg fun i => d_nonneg _)]; exact d_tail N hN
  have h2 := e_tail N hN
  have h3 : |R N / Real.log N| ≤ 9 / Real.log N := by
    rw [abs_div, abs_of_pos hlN]
    exact div_le_div_of_nonneg_right (abs_S_sub_log N (by omega)) hlN.le
  calc |∑' i, d (i + N) - ∑' i, e (i + N) + R N / Real.log N|
      ≤ |∑' i, d (i + N)| + |∑' i, e (i + N)| + |R N / Real.log N| := by
        have := abs_sub (∑' i, d (i + N)) (∑' i, e (i + N))
        have := abs_add_le (∑' i, d (i + N) - ∑' i, e (i + N)) (R N / Real.log N)
        linarith
    _ ≤ c * (2 / Real.log N) + 9 / Real.log N + 9 / Real.log N := by linarith
    _ = (18 + 2 * c) / Real.log N := by ring

end Erdos10.Mertens2Proof

namespace Erdos10

open Erdos10.Mertens2Proof in
/-- **Mertens' second theorem with the Meissel–Mertens constant**:
`|∑_{p ≤ x} 1/p − log log x − B| ≤ C / log x` for all real `x ≥ 2`. -/
theorem mertens2_proof : ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - B|
      ≤ C / Real.log x := by
  refine ⟨Mertens2Proof.B, 2 * (19 + 2 * c), ?_⟩
  intro x hx
  set N := ⌊x⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlx : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hlxpos : 0 < Real.log x := hlN.trans_le hlx
  have hsum : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p) = T N := by
    unfold T
    congr 1
  rw [hsum]
  have h1 := T_sub_le N hN
  -- log log x − log log N ≤ 1/log N
  have hll : |Real.log (Real.log x) - Real.log (Real.log N)| ≤ 1 / Real.log N := by
    have h0 : 0 ≤ Real.log (Real.log x) - Real.log (Real.log N) :=
      sub_nonneg.2 (Real.log_le_log hlN hlx)
    rw [abs_of_nonneg h0, ← Real.log_div hlxpos.ne' hlN.ne']
    have h2 := Real.log_le_sub_one_of_pos (div_pos hlxpos hlN)
    have h3 : Real.log x - Real.log N ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show 0 < x / N by positivity)
      have : x / N - 1 ≤ 1 := by
        rw [div_sub_one (by linarith), div_le_one (by linarith)]; linarith
      linarith
    have h4 : Real.log x / Real.log N - 1 ≤ 1 / Real.log N := by
      rw [div_sub_one hlN.ne']
      exact div_le_div_of_nonneg_right h3 hlN.le
    linarith
  -- log x ≤ 2 log N
  have hx2 : Real.log x ≤ 2 * Real.log N := by
    have : x ≤ (N : ℝ) ^ 2 := by nlinarith
    calc Real.log x ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  have hc := c_nonneg
  have hfin : (19 + 2 * c) / Real.log N ≤ 2 * (19 + 2 * c) / Real.log x := by
    rw [div_le_div_iff₀ hlN hlxpos]
    nlinarith
  calc |T N - Real.log (Real.log x) - Mertens2Proof.B|
      = |(T N - Real.log (Real.log N) - Mertens2Proof.B) - (Real.log (Real.log x) - Real.log (Real.log N))| := by
        ring_nf
    _ ≤ |T N - Real.log (Real.log N) - Mertens2Proof.B| + |Real.log (Real.log x) - Real.log (Real.log N)| :=
        abs_sub _ _
    _ ≤ (18 + 2 * c) / Real.log N + 1 / Real.log N := add_le_add h1 hll
    _ = (19 + 2 * c) / Real.log N := by ring
    _ ≤ 2 * (19 + 2 * c) / Real.log x := hfin

end Erdos10
