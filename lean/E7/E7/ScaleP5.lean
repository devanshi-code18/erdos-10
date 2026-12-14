import E7.ScaleP3

/-!
# E7 / Theorem 8.6, piece P5: the floor estimates (`P5Floor`)

(i) `p5_floor_i`: `1.25X/φ(q₀) ≤ (1.25X/Q_c)(e^γ log log X + K)` for `Q_c < q₀ ≤ X`, from the named input
`MertensIII` (Mertens' third theorem with error term) via `q/φ(q) ≤ e^γ log log q + K` (`totient_ratio_le`:
primes `p ∣ q` below `y = ⌊log q⌋` contribute at most `∏_{p≤y} p/(p−1)`, the others at most
`(1 + 1/y)^r ≤ (1 − r/(y+1))⁻¹` with `(y+1)^r ≤ q`).
-/

open Finset Filter Real

namespace E7.Scale

/-- **named input**: Mertens' third theorem with error term (Mertens 1874):
`∏_{p ≤ n} (1 − 1/p) = (e^{−γ}/log n)(1 + O(1/log n))`. -/
def MertensIII : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |(∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) * Real.log n - Real.exp (-Real.eulerMascheroniConstant)| ≤
      C / Real.log n

lemma ratio_eq {p : ℝ} (hp : 2 ≤ p) : p / (p - 1) = (1 - 1 / p)⁻¹ := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  field_simp

lemma prod_ratio_eq (n : ℕ) :
    ∏ p ∈ Nat.primesLE n, ((p : ℝ) / (p - 1)) = (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)))⁻¹ := by
  rw [← prod_inv_distrib]
  refine prod_congr rfl (fun p hp => ratio_eq ?_)
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le

lemma ratio_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p / (p - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

lemma prod_ratio_mono {m n : ℕ} (h : m ≤ n) :
    ∏ p ∈ Nat.primesLE m, ((p : ℝ) / (p - 1)) ≤ ∏ p ∈ Nat.primesLE n, ((p : ℝ) / (p - 1)) := by
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans h, hp.2⟩
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact (zero_le_one.trans (ratio_ge_one this))
  · intro p hp _
    exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le)

lemma prod_one_sub_pos (n : ℕ) : 0 < ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) := by
  apply prod_pos; intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- `∏_{p ≤ n} p/(p−1) ≤ e^γ log n + K` -/
theorem euler_le (hM : MertensIII) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) / (p - 1)) ≤ Real.exp Real.eulerMascheroniConstant * Real.log n + K := by
  obtain ⟨C, hC⟩ := hM
  set a := Real.exp (-Real.eulerMascheroniConstant) with ha_def
  have ha : 0 < a := Real.exp_pos _
  have hea : Real.exp Real.eulerMascheroniConstant = 1 / a := by
    rw [ha_def, Real.exp_neg, one_div, inv_inv]
  set A := 2 * |C| / a + 1
  set n₀ : ℕ := ⌈Real.exp A⌉₊ + 2
  set K₂ := ∏ p ∈ Nat.primesLE n₀, ((p : ℝ) / (p - 1))
  have hK₂ : 0 ≤ K₂ := prod_nonneg (fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact (zero_le_one.trans (ratio_ge_one this)))
  set K₁ := 2 * |C| / a ^ 2
  refine ⟨max K₁ K₂, le_max_of_le_right hK₂, fun n hn => ?_⟩
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have he0 : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log n := mul_nonneg (Real.exp_pos _).le hlog0
  by_cases hn₀ : n ≤ n₀
  · calc ∏ p ∈ Nat.primesLE n, ((p : ℝ) / (p - 1)) ≤ K₂ := prod_ratio_mono hn₀
      _ ≤ max K₁ K₂ := le_max_right _ _
      _ ≤ _ := by linarith
  · push_neg at hn₀
    have hnA : Real.exp A ≤ n := by
      have := Nat.le_ceil (Real.exp A)
      have h2 : ((⌈Real.exp A⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn₀.le
      push_cast at h2; linarith
    have hL : A ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < n by omega))]; exact hnA
    have hA1 : 1 ≤ A := by have : 0 ≤ 2 * |C| / a := by positivity
                           linarith
    set Ln := Real.log n
    have hLpos : 0 < Ln := by linarith
    set P := ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))
    have hP : 0 < P := prod_one_sub_pos n
    have h1 := hC n hn
    have hCL : |C| / Ln ≤ a / 2 := by
      rw [div_le_iff₀ hLpos]
      have : 2 * |C| / a ≤ Ln := by linarith
      rw [div_le_iff₀ ha] at this; nlinarith
    have hPL : a - |C| / Ln ≤ P * Ln := by
      have := (abs_le.mp h1).1
      have h2 : C / Ln ≤ |C| / Ln := div_le_div_of_nonneg_right (le_abs_self C) hLpos.le
      linarith
    have hPL2 : a / 2 ≤ P * Ln := by linarith
    rw [prod_ratio_eq, hea]
    have hgoal : P⁻¹ ≤ 1 / a * Ln + K₁ := by
      rw [inv_le_iff_one_le_mul₀ hP]
      -- `1 ≤ P (Ln/a + 2|C|/a²)`
      have e : (1 / a * Ln + K₁) * P = P * Ln / a + 2 * |C| * P / a ^ 2 := by
        simp only [K₁]; field_simp
      rw [e]
      have h3 : (a - |C| / Ln) / a ≤ P * Ln / a := div_le_div_of_nonneg_right hPL ha.le
      have h4 : |C| / (Ln * a) ≤ 2 * |C| * P / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h6 : a ≤ 2 * P * Ln := by linarith
        have hC0 : 0 ≤ |C| := abs_nonneg C
        calc |C| * a ^ 2 = (|C| * a) * a := by ring
          _ ≤ (|C| * a) * (2 * P * Ln) := mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = 2 * |C| * P * (Ln * a) := by ring
      have h5 : (a - |C| / Ln) / a = 1 - |C| / (Ln * a) := by field_simp
      linarith
    calc P⁻¹ ≤ 1 / a * Ln + K₁ := hgoal
      _ ≤ 1 / a * Ln + max K₁ K₂ := by linarith [le_max_left K₁ K₂]

/-- `q/φ(q) = ∏_{p ∣ q} p/(p−1)` -/
lemma totient_ratio_eq (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / Nat.totient q = ∏ p ∈ q.primeFactors, ((p : ℝ) / (p - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors q
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      q * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have h2 := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h2
    rw [h2]
    congr 1
    refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
  have hpos : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := prod_pos (fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith)
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
  linarith

/-- `q/φ(q) ≤ e^γ log log q + K` (from Mertens III) -/
theorem totient_ratio_le (hM : MertensIII) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, Real.exp 60 ≤ q →
      (q : ℝ) / Nat.totient q ≤ Real.exp Real.eulerMascheroniConstant * Real.log (Real.log q) + K := by
  obtain ⟨K, hK0, hK⟩ := euler_le hM
  set eγ := Real.exp Real.eulerMascheroniConstant
  have heγ : 0 < eγ := Real.exp_pos _
  refine ⟨3 * K + 2 * eγ, by positivity, fun q hq => ?_⟩
  have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hq0 : 0 < q := by exact_mod_cast hqr
  set lq := Real.log q
  have hlq : 60 ≤ lq := by rw [Real.le_log_iff_exp_le hqr]; exact hq
  set y := ⌊lq⌋₊
  have hy1 : (y : ℝ) ≤ lq := Nat.floor_le (by linarith)
  have hy2 : lq < (y : ℝ) + 1 := Nat.lt_floor_add_one lq
  have hy59 : (59 : ℝ) ≤ y := by linarith
  have hyN : 2 ≤ y := by
    have : (2 : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have hyr : (0 : ℝ) < y := by linarith
  rw [totient_ratio_eq q hq0, ← prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ y)]
  set A := q.primeFactors.filter (fun p => p ≤ y)
  set B := q.primeFactors.filter (fun p => ¬ p ≤ y)
  have hfac_nonneg : ∀ p ∈ q.primeFactors, 0 ≤ (p : ℝ) / (p - 1) := fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact zero_le_one.trans (ratio_ge_one this)
  -- the small primes
  have hA : ∏ p ∈ A, ((p : ℝ) / (p - 1)) ≤ eγ * Real.log y + K := by
    refine le_trans ?_ (hK y hyN)
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      simp only [A, mem_filter] at hp
      rw [Nat.mem_primesLE]; exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    · intro p hp; exact hfac_nonneg p (mem_filter.mp hp).1
    · intro p hp _
      exact ratio_ge_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le)
  have hA0 : 0 ≤ ∏ p ∈ A, ((p : ℝ) / (p - 1)) := prod_nonneg (fun p hp => hfac_nonneg p (mem_filter.mp hp).1)
  -- the large primes
  set r := B.card
  have hB1 : ∏ p ∈ B, ((p : ℝ) / (p - 1)) ≤ (1 + 1 / (y : ℝ)) ^ r := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun p hp => hfac_nonneg p (mem_filter.mp hp).1)
    intro p hp
    simp only [B, mem_filter, not_le] at hp
    have hpy : (y : ℝ) + 1 ≤ p := by exact_mod_cast hp.2
    have hp1 : (0 : ℝ) < p - 1 := by linarith
    rw [div_le_iff₀ hp1]
    have : (p : ℝ) = (p - 1) + 1 := by ring
    rw [show (1 + 1 / (y : ℝ)) * (p - 1) = (p - 1) + (p - 1) / y by field_simp]
    have : 1 ≤ ((p : ℝ) - 1) / y := by rw [le_div_iff₀ hyr]; linarith
    linarith
  have hrq : (y + 1) ^ r ≤ q := by
    have h1 : (y + 1) ^ r ≤ ∏ p ∈ B, p := by
      rw [← prod_const]
      apply Finset.prod_le_prod
      intro p hp; simp only [B, mem_filter, not_le] at hp; omega
    have h2 : ∏ p ∈ B, p ≤ ∏ p ∈ q.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    have h3 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
    omega
  have hly : 4 ≤ Real.log ((y : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 4 < 60 := by
      have := Real.exp_one_lt_d9
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 2.7182818286 ^ 4 := by gcongr
        _ < 60 := by norm_num
    linarith
  have hrlog : (r : ℝ) * Real.log ((y : ℝ) + 1) ≤ lq := by
    have h1 : (((y + 1) ^ r : ℕ) : ℝ) ≤ q := by exact_mod_cast hrq
    push_cast at h1
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  set t := (r : ℝ) / ((y : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1 / Real.log ((y : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith), one_mul]
    nlinarith
  have ht4 : t ≤ 1 / 4 := ht.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  -- Bernoulli: `(1 − 1/(y+1))^r ≥ 1 − t`
  have hbern : 1 - t ≤ (1 - 1 / ((y : ℝ) + 1)) ^ r := by
    have h := one_add_mul_le_pow (a := -(1 / ((y : ℝ) + 1))) (by
      have : 1 / ((y : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) r
    have e : (1 : ℝ) + r * -(1 / ((y : ℝ) + 1)) = 1 - t := by simp only [t]; ring
    rw [e, ← sub_eq_add_neg] at h
    exact h
  have hprod1 : (1 + 1 / (y : ℝ)) * (1 - 1 / ((y : ℝ) + 1)) = 1 := by field_simp; ring
  have hB2 : (1 + 1 / (y : ℝ)) ^ r ≤ 1 + 2 * t := by
    have hpos : 0 < (1 - 1 / ((y : ℝ) + 1)) ^ r := by
      apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h1 : (1 + 1 / (y : ℝ)) ^ r * (1 - 1 / ((y : ℝ) + 1)) ^ r = 1 := by rw [← mul_pow, hprod1, one_pow]
    have h2 : (1 + 1 / (y : ℝ)) ^ r * (1 - t) ≤ 1 := by
      have h0 : 0 ≤ (1 + 1 / (y : ℝ)) ^ r := by positivity
      calc (1 + 1 / (y : ℝ)) ^ r * (1 - t) ≤ (1 + 1 / (y : ℝ)) ^ r * (1 - 1 / ((y : ℝ) + 1)) ^ r :=
            mul_le_mul_of_nonneg_left hbern h0
        _ = 1 := h1
    have h3 : (1 + 2 * t) * (1 - t) ≥ 1 := by nlinarith
    have h4 : 0 < 1 - t := by linarith
    nlinarith
  have hlogy : Real.log y ≤ Real.log lq := Real.log_le_log hyr hy1
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have htlog : t * Real.log y ≤ 1 := by
    have h1 : Real.log y ≤ Real.log ((y : ℝ) + 1) := Real.log_le_log hyr (by linarith)
    have h2 : t * Real.log ((y : ℝ) + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.log ((y : ℝ) + 1) by linarith)
      rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
    nlinarith
  calc (∏ p ∈ A, ((p : ℝ) / (p - 1))) * ∏ p ∈ B, ((p : ℝ) / (p - 1))
      ≤ (eγ * Real.log y + K) * (1 + 2 * t) := by
        apply mul_le_mul hA (hB1.trans hB2) (prod_nonneg (fun p hp => hfac_nonneg p (mem_filter.mp hp).1))
        positivity
    _ = eγ * Real.log y + K + 2 * eγ * (t * Real.log y) + 2 * t * K := by ring
    _ ≤ eγ * Real.log y + K + 2 * eγ * 1 + 2 * 1 * K := by
        have h1 : 2 * eγ * (t * Real.log y) ≤ 2 * eγ * 1 := mul_le_mul_of_nonneg_left htlog (by positivity)
        have h2 : 2 * t * K ≤ 2 * 1 * K := by nlinarith
        linarith
    _ ≤ eγ * Real.log lq + (3 * K + 2 * eγ) := by
        have := mul_le_mul_of_nonneg_left hlogy heγ.le
        linarith

/-- **P5 (i)**: the main term of a missing denominator, modulo `MertensIII` -/
theorem p5_floor_i (hM : MertensIII) (k : ℕ) (hk : 1 ≤ k) :
    ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ᶠ X : ℕ in atTop, ∀ q₀ : ℕ, Qc c k X < q₀ → q₀ ≤ X →
      1.25 * X / Nat.totient q₀ ≤
        1.25 * X / Qc c k X * (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log X) + K) := by
  intro c hc
  obtain ⟨K, hK0, hK⟩ := totient_ratio_le hM
  refine ⟨K, ?_⟩
  filter_upwards [Qc_ge k hk c hc (⌈Real.exp 60⌉₊)] with X hQ q₀ hq₀ hq₀X
  have hQr : Real.exp 60 ≤ Qc c k X := (Nat.le_ceil _).trans (by exact_mod_cast hQ)
  have hq0r : Real.exp 60 ≤ q₀ := hQr.trans (by exact_mod_cast hq₀.le)
  have hQpos : (0 : ℝ) < Qc c k X := lt_of_lt_of_le (Real.exp_pos _) hQr
  have hq0pos : (0 : ℝ) < q₀ := lt_of_lt_of_le (Real.exp_pos _) hq0r
  have hφ : (0 : ℝ) < Nat.totient q₀ := by
    exact_mod_cast Nat.totient_pos.mpr (by exact_mod_cast hq0pos)
  have hXq : (q₀ : ℝ) ≤ X := by exact_mod_cast hq₀X
  have hratio := hK q₀ hq0r
  have hlq0 : 60 ≤ Real.log q₀ := by rw [Real.le_log_iff_exp_le hq0pos]; exact hq0r
  have hll : Real.log (Real.log q₀) ≤ Real.log (Real.log X) :=
    Real.log_le_log (by linarith) (Real.log_le_log hq0pos hXq)
  have hll0 : 0 ≤ Real.log (Real.log q₀) := Real.log_nonneg (by linarith)
  set M := Real.exp Real.eulerMascheroniConstant * Real.log (Real.log X) + K
  have hM0 : 0 ≤ M := by
    have := Real.exp_pos Real.eulerMascheroniConstant
    have : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log (Real.log X) :=
      mul_nonneg (Real.exp_pos _).le (hll0.trans hll)
    linarith
  have hratio' : (q₀ : ℝ) / Nat.totient q₀ ≤ M := by
    have := mul_le_mul_of_nonneg_left hll (Real.exp_pos Real.eulerMascheroniConstant).le
    linarith
  have h1 : (1 : ℝ) / Nat.totient q₀ ≤ M / Qc c k X := by
    have e : (1 : ℝ) / Nat.totient q₀ = (q₀ : ℝ) / Nat.totient q₀ * (1 / q₀) := by field_simp
    rw [e]
    calc (q₀ : ℝ) / Nat.totient q₀ * (1 / q₀) ≤ M * (1 / q₀) :=
          mul_le_mul_of_nonneg_right hratio' (by positivity)
      _ ≤ M * (1 / Qc c k X) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact one_div_le_one_div_of_le hQpos (by exact_mod_cast hq₀.le)
      _ = M / Qc c k X := by ring
  have hX0 : (0 : ℝ) ≤ 1.25 * X := by positivity
  calc 1.25 * (X : ℝ) / Nat.totient q₀ = 1.25 * X * (1 / Nat.totient q₀) := by ring
    _ ≤ 1.25 * X * (M / Qc c k X) := mul_le_mul_of_nonneg_left h1 hX0
    _ = 1.25 * X / Qc c k X * M := by ring

end E7.Scale
