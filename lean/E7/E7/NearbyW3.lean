import E7.NearbyW2

/-!
# E7 / Theorem 9.11: the `W`-average `Σ_{a ≤ L} W(|2^a + b|) ≪ L + log N` (modulo `MertensIII`)
-/

open Finset

namespace E7.Nearby

lemma prod_dvd_iff (y D : ℕ) (hD : D ≠ 0) (T : Finset ℕ) :
    T ⊆ (D.primeFactors.filter (· ≠ 2)).filter (fun ℓ => ℓ ≤ y) ↔ T ⊆ Py y ∧ (∏ ℓ ∈ T, ℓ) ∣ D := by
  constructor
  · intro h
    refine ⟨fun ℓ hℓ => ?_, ?_⟩
    · have := h hℓ
      simp only [mem_filter, Nat.mem_primeFactors] at this
      simp only [Py, mem_filter, Nat.mem_primesLE]
      exact ⟨⟨this.2, this.1.1.1⟩, this.1.2⟩
    · apply Finset.prod_primes_dvd D
      · intro ℓ hℓ
        have := h hℓ
        simp only [mem_filter, Nat.mem_primeFactors] at this
        exact this.1.1.1.prime
      · intro ℓ hℓ
        have := h hℓ
        simp only [mem_filter, Nat.mem_primeFactors] at this
        exact this.1.1.2.1
  · rintro ⟨h1, h2⟩ ℓ hℓ
    have hP := Py_three (h1 hℓ)
    have hℓy : ℓ ≤ y := by
      have := h1 hℓ; simp only [Py, mem_filter, Nat.mem_primesLE] at this; exact this.1.1
    simp only [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨⟨hP.2, (dvd_prod_of_mem _ hℓ).trans h2, hD⟩, by omega⟩, hℓy⟩

/-- `W(D) ≤ e · Σ_{T ⊆ P_y} w(T) [ΠT ∣ D]` for `1 ≤ D ≤ N`, `y = ⌊log₂ N⌋`, `N ≥ 256` -/
theorem W_le_small (N D : ℕ) (hN : 256 ≤ N) (hD : 1 ≤ D) (hDN : D ≤ N) :
    Wf D ≤ Real.exp 1 * ∑ T ∈ (Py (Nat.log 2 N)).powerset, wT T * (if (∏ ℓ ∈ T, ℓ) ∣ D then 1 else 0) := by
  classical
  set y := Nat.log 2 N
  have hy8 : 8 ≤ y := by
    have : 2 ^ 8 ≤ N := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  set F := D.primeFactors.filter (· ≠ 2)
  have hsplit : Wf D = (∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ y), (1 + 1 / ((ℓ : ℝ) - 2))) *
      ∏ ℓ ∈ F.filter (fun ℓ => ¬ ℓ ≤ y), (1 + 1 / ((ℓ : ℝ) - 2)) := by
    unfold Wf; rw [prod_filter_mul_prod_filter_not]
  have hfac : ∀ ℓ ∈ F, 1 ≤ 1 + 1 / ((ℓ : ℝ) - 2) := by
    intro ℓ hℓ
    simp only [F, mem_filter, Nat.mem_primeFactors] at hℓ
    exact one_le_factor ℓ hℓ.1.1 hℓ.2
  -- the large primes contribute at most `e`
  have hlarge := large_primes D N y hD hDN (by omega)
  have hyr : (8 : ℝ) ≤ y := by exact_mod_cast hy8
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log N ≤ ((y : ℝ) + 1) * Real.log 2 := by
    have h1 : (N : ℝ) < ((2 ^ (y + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 := Real.log_le_log (by positivity) h1.le
    rw [Nat.cast_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hlogy : 3 * Real.log 2 ≤ Real.log y := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_le_log (by positivity); norm_num; linarith
  have hexp : Real.log N / (((y : ℝ) - 2) * Real.log y) ≤ 1 := by
    have hpos : 0 < ((y : ℝ) - 2) * Real.log y := mul_pos (by linarith) (by linarith)
    rw [div_le_one hpos]
    have : ((y : ℝ) - 2) * (3 * Real.log 2) ≤ ((y : ℝ) - 2) * Real.log y :=
      mul_le_mul_of_nonneg_left hlogy (by linarith)
    nlinarith
  have hlarge' : ∏ ℓ ∈ F.filter (fun ℓ => ¬ ℓ ≤ y), (1 + 1 / ((ℓ : ℝ) - 2)) ≤ Real.exp 1 := by
    have e : F.filter (fun ℓ => ¬ ℓ ≤ y) = (D.primeFactors.filter (· ≠ 2)).filter (fun ℓ => y < ℓ) := by
      ext ℓ; simp only [F, mem_filter, not_le]
    rw [e]; exact hlarge.trans (Real.exp_le_exp.mpr hexp)
  -- the small primes: expand
  have hsmall : ∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ y), (1 + 1 / ((ℓ : ℝ) - 2)) =
      ∑ T ∈ (Py y).powerset, wT T * (if (∏ ℓ ∈ T, ℓ) ∣ D then 1 else 0) := by
    rw [prod_one_add]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    apply sum_congr _ (fun T _ => rfl)
    ext T
    rw [mem_powerset, mem_filter, mem_powerset]
    exact prod_dvd_iff y D (by omega) T
  have hp0 : 0 ≤ ∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ y), (1 + 1 / ((ℓ : ℝ) - 2)) :=
    prod_nonneg (fun ℓ hℓ => by linarith [hfac ℓ (mem_filter.mp hℓ).1])
  rw [hsplit, ← hsmall, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left hlarge' hp0

/-- **the `W`-average** (`MertensIII`) -/
theorem W_average (hM : E7.Scale.MertensIII) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 256 ≤ N → ∀ (L : ℕ) (b : ℤ), (∀ a ≤ L, |(2 : ℤ) ^ a + b| ≤ N) →
      ∑ a ∈ range (L + 1), (if (2 : ℤ) ^ a + b = 0 then 0 else Wf ((2 : ℤ) ^ a + b).natAbs) ≤
        C * (L + Real.log N) := by
  classical
  obtain ⟨C1, hC1, hC1b⟩ := sum_w_div_o hM
  obtain ⟨C2, hC2, hC2b⟩ := mertens_W hM
  refine ⟨Real.exp 1 * (C1 + C2), by positivity, fun N hN L b hb => ?_⟩
  set y := Nat.log 2 N
  have hy8 : 8 ≤ y := by
    have : 2 ^ 8 ≤ N := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hw0 : ∀ T ∈ (Py y).powerset, 0 ≤ wT T := fun T hT =>
    wT_nonneg T (fun ℓ hℓ => (Py_three (mem_powerset.mp hT hℓ)).1)
  -- step 1: pointwise
  have h1 : ∀ a ∈ range (L + 1), (if (2 : ℤ) ^ a + b = 0 then 0 else Wf ((2 : ℤ) ^ a + b).natAbs) ≤
      Real.exp 1 * ∑ T ∈ (Py y).powerset, wT T *
        (if (∏ ℓ ∈ T, (ℓ : ℤ)) ∣ (2 : ℤ) ^ a + b then 1 else 0) := by
    intro a ha
    split_ifs with h0
    · apply mul_nonneg (Real.exp_pos 1).le
      exact sum_nonneg (fun T hT => mul_nonneg (hw0 T hT) (by split_ifs <;> norm_num))
    · have hD : 1 ≤ ((2 : ℤ) ^ a + b).natAbs := Int.natAbs_pos.mpr h0
      have hDN : ((2 : ℤ) ^ a + b).natAbs ≤ N := by
        have := hb a (by rw [mem_range] at ha; omega)
        have : (((2 : ℤ) ^ a + b).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact this
        exact_mod_cast this
      refine (W_le_small N _ hN hD hDN).trans (le_of_eq ?_)
      congr 1; apply sum_congr rfl; intro T _
      congr 1
      have : ((∏ ℓ ∈ T, ℓ : ℕ) : ℤ) ∣ (2 : ℤ) ^ a + b ↔ (∏ ℓ ∈ T, ℓ) ∣ ((2 : ℤ) ^ a + b).natAbs :=
        Int.natCast_dvd
      push_cast at this
      simp only [this]
  -- step 2: swap and count
  have hcount : ∀ T ∈ (Py y).powerset,
      ∑ a ∈ range (L + 1), (if (∏ ℓ ∈ T, (ℓ : ℤ)) ∣ (2 : ℤ) ^ a + b then (1 : ℝ) else 0) ≤ L / oT T + 1 := by
    intro T hT
    have hTp : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2 := fun ℓ hℓ => by
      have := Py_three (mem_powerset.mp hT hℓ); exact ⟨this.2, by omega⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hc := count_sol (∏ ℓ ∈ T, ℓ) L (prod_odd T hTp) b
    push_cast at hc
    have hdiv : ((L / oT T : ℕ) : ℝ) ≤ (L : ℝ) / oT T := Nat.cast_div_le
    have : (((range (L + 1)).filter (fun a => (∏ ℓ ∈ T, (ℓ : ℤ)) ∣ (2 : ℤ) ^ a + b)).card : ℝ) ≤
        ((L / oT T : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    linarith
  calc ∑ a ∈ range (L + 1), (if (2 : ℤ) ^ a + b = 0 then 0 else Wf ((2 : ℤ) ^ a + b).natAbs)
      ≤ ∑ a ∈ range (L + 1), Real.exp 1 * ∑ T ∈ (Py y).powerset, wT T *
          (if (∏ ℓ ∈ T, (ℓ : ℤ)) ∣ (2 : ℤ) ^ a + b then 1 else 0) := sum_le_sum h1
    _ = Real.exp 1 * ∑ T ∈ (Py y).powerset, wT T *
          ∑ a ∈ range (L + 1), (if (∏ ℓ ∈ T, (ℓ : ℤ)) ∣ (2 : ℤ) ^ a + b then (1 : ℝ) else 0) := by
        rw [← mul_sum, sum_comm]; congr 1; apply sum_congr rfl; intro T _; rw [mul_sum]
    _ ≤ Real.exp 1 * ∑ T ∈ (Py y).powerset, wT T * ((L : ℝ) / oT T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        exact sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (hcount T hT) (hw0 T hT))
    _ = Real.exp 1 * (L * ∑ T ∈ (Py y).powerset, wT T / oT T + ∑ T ∈ (Py y).powerset, wT T) := by
        congr 1; rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro T _; ring
    _ ≤ Real.exp 1 * (L * C1 + C2 * Real.log y) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hC1b y) (Nat.cast_nonneg _)
        · have : ∑ T ∈ (Py y).powerset, wT T = ∏ ℓ ∈ Py y, (1 + 1 / ((ℓ : ℝ) - 2)) := by
            unfold wT; rw [prod_one_add]
          rw [this]; exact hC2b y (by omega)
    _ ≤ Real.exp 1 * (C1 + C2) * (L + Real.log N) := by
        have hy8r : (8 : ℝ) ≤ y := by exact_mod_cast hy8
        have hNr : (256 : ℝ) ≤ N := by exact_mod_cast hN
        have hyN : (y : ℝ) ≤ N := by exact_mod_cast Nat.log_le_self 2 N
        have hly : Real.log y ≤ Real.log N := Real.log_le_log (by linarith) hyN
        have hlN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
        have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have : (L : ℝ) * C1 + C2 * Real.log y ≤ (C1 + C2) * (L + Real.log N) := by nlinarith
        have he := Real.exp_pos 1
        calc Real.exp 1 * (L * C1 + C2 * Real.log y) ≤ Real.exp 1 * ((C1 + C2) * (L + Real.log N)) :=
              mul_le_mul_of_nonneg_left this he.le
          _ = Real.exp 1 * (C1 + C2) * (L + Real.log N) := by ring

end E7.Nearby
