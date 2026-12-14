import E6.Deduction
import E6.Totient
import E6.SignedInterface

/-!
# The Ramanujan singular series: uniform tail and Euler product

`singularSeries_partial`: for any cutoff `Y(X) ≥ X^{1/4}` (eventually),
`Σ_{q ≤ Y} μ(q)² c_q(h)/φ(q)² → singularSeries h` uniformly in even `h ≤ X`.

* `ramanujanSum_eq` (Kluyver): `c_q(m) = Σ_{e ∣ q, e ∣ m} e μ(q/e)`.
* Tail (Rankin): `Σ_{q > Y} |μ²c_q(h)/φ(q)²| ≤ Y^{-1/2} Σ_q |c_q(h)| q^{1/2}/φ(q)²
  ≤ Y^{-1/2} K τ(h)` (`φ(em) ≥ φ(e)φ(m)`, `φ(n) ≫ n^{7/8}`), and `τ(h) ≪ h^{1/16}`.
* Euler product: `q ↦ μ(q)²c_q(h)/φ(q)²` is multiplicative with `p`-factor `1 + c_p(h)/(p−1)²`,
  i.e. `2` at `p = 2` (`h` even), `p/(p−1)` for odd `p ∣ h`, `1 − 1/(p−1)²` otherwise.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter

noncomputable section

namespace RamTail

local notation "μ" => ArithmeticFunction.moebius

/-- `Σ_{d ∣ n} μ(d) = [n = 1]` -/
lemma sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F => F n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  exact h

/-- `Σ_{j<n} e(jm/n) = n·[n ∣ m]` -/
lemma sum_exp_range (n m : ℕ) (hn : 0 < n) :
    ∑ j ∈ range n, Complex.exp (2 * Real.pi * Complex.I * j * m / n) =
      if n ∣ m then (n : ℂ) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I * m / n) with hζdef
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * j * m / n) = ζ ^ j := by
    intro j; rw [hζdef, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hζn : ζ ^ n = 1 := by
    rw [← hpow n, Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; field_simp⟩
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have : ζ = 1 := by
      rw [hζdef, Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; field_simp⟩
    simp [this]
  · have hζ : ζ ≠ 1 := by
      intro h
      rw [hζdef, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      apply hd
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hmk : (m : ℂ) = k * n := by
        have : 2 * Real.pi * Complex.I * (m : ℂ) = 2 * Real.pi * Complex.I * (k * n) := by
          rw [show 2 * Real.pi * Complex.I * (m : ℂ) = (2 * Real.pi * Complex.I * m / n) * n by
            field_simp, hk]; ring
        exact mul_left_cancel₀ h2 this
      have hz : ((m : ℤ) : ℂ) = ((k * n : ℤ) : ℂ) := by push_cast; exact hmk
      have hz' : (m : ℤ) = k * n := Int.cast_injective hz
      exact Int.natCast_dvd_natCast.1 ⟨k, by rw [hz']; ring⟩
    rw [geom_sum_eq hζ, hζn, sub_self, zero_div]

/-- Multiples of `d` below `q`, for `d ∣ q`. -/
lemma sum_filter_dvd_range (q d : ℕ) (hd : d ∣ q) (hd0 : 0 < d) (F : ℕ → ℂ) :
    ∑ b ∈ (range q).filter (fun b => d ∣ b), F b = ∑ j ∈ range (q / d), F (d * j) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left k hd0]
  refine Finset.sum_nbij' (fun b => b / d) (fun j => d * j) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_filter, mem_range] at hb
    rw [mem_range]
    obtain ⟨hb1, j, rfl⟩ := hb
    rw [Nat.mul_div_cancel_left j hd0]
    exact (Nat.mul_lt_mul_left hd0).1 hb1
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter, mem_range]
    exact ⟨(Nat.mul_lt_mul_left hd0).2 hj, dvd_mul_right d j⟩
  · intro b hb
    rw [mem_filter] at hb
    obtain ⟨-, j, rfl⟩ := hb
    rw [Nat.mul_div_cancel_left j hd0]
  · intro j _
    rw [Nat.mul_div_cancel_left j hd0]
  · intro b hb
    rw [mem_filter] at hb
    obtain ⟨-, j, rfl⟩ := hb
    rw [Nat.mul_div_cancel_left j hd0]

/-- **Kluyver's formula**: `c_q(m) = Σ_{e ∣ q} e·[e ∣ m]·μ(q/e)`. -/
theorem ramanujanSum_eq (q m : ℕ) (hq : 0 < q) :
    ramanujanSum q m = ∑ e ∈ q.divisors, (if e ∣ m then (e : ℝ) else 0) * μ (q / e) := by
  -- the complex version
  have hC : ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      Complex.exp (2 * Real.pi * Complex.I * b * m / q) =
      ∑ e ∈ q.divisors, (if e ∣ m then (e : ℂ) else 0) * μ (q / e) := by
    rw [sum_filter]
    have h1 : ∀ b ∈ range q, (if Nat.Coprime b q then
        Complex.exp (2 * Real.pi * Complex.I * b * m / q) else 0) =
        ∑ d ∈ q.divisors, (if d ∣ b then (μ d : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * b * m / q) := by
      intro b _
      have hg : (Nat.gcd b q).divisors = q.divisors.filter (fun d => d ∣ b) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
        · rintro ⟨⟨h2, -⟩, h1⟩
          exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right b hq).ne'⟩
      have hcop := sum_divisors_moebius (Nat.gcd b q)
      rw [hg, sum_filter] at hcop
      rw [← sum_mul, hcop]
      by_cases hc : Nat.Coprime b q
      · rw [if_pos hc, if_pos (Nat.Coprime.gcd_eq_one hc), one_mul]
      · rw [if_neg hc, if_neg (fun h => hc h), zero_mul]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ d ∈ q.divisors, ∑ b ∈ range q, (if d ∣ b then (μ d : ℂ) else 0) *
        Complex.exp (2 * Real.pi * Complex.I * b * m / q) =
        (μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
      intro d hd
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
      simp_rw [ite_mul, zero_mul]
      rw [← sum_filter, sum_filter_dvd_range q d hdq hd0, ← mul_sum]
      congr 1
      rw [← sum_exp_range (q / d) m hqd]
      apply sum_congr rfl
      intro j _
      congr 1
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hd0' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [Nat.cast_div hdq hd0']
      push_cast
      field_simp
    rw [sum_congr rfl h2]
    rw [← Nat.sum_div_divisors q (fun e => (if e ∣ m then (e : ℂ) else 0) * (μ (q / e) : ℂ))]
    apply sum_congr rfl
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_div_self hdq hq.ne']
    ring
  -- take real parts
  have hre := congrArg Complex.re hC
  unfold ramanujanSum
  rw [Complex.re_sum] at hre
  have e1 : ∀ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      (Complex.exp (2 * Real.pi * Complex.I * b * m / q)).re = Real.cos (2 * Real.pi * b * m / q) := by
    intro b _
    rw [show 2 * Real.pi * Complex.I * b * m / q = ((2 * Real.pi * b * m / q : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [sum_congr rfl e1] at hre
  rw [hre, Complex.re_sum]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

/-- `|c_q(m)| ≤ Σ_{e ∣ q, e ∣ m} e`. -/
lemma abs_ramanujanSum_le (q m : ℕ) (hq : 0 < q) :
    |ramanujanSum q m| ≤ ∑ e ∈ q.divisors, (if e ∣ m then (e : ℝ) else 0) := by
  rw [ramanujanSum_eq q m hq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  have hμ : |(μ (q / e) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h0 : 0 ≤ (if e ∣ m then (e : ℝ) else 0) := by split_ifs <;> positivity
  rw [abs_of_nonneg h0]
  nlinarith [abs_nonneg ((μ (q / e) : ℝ))]

/-- **Divisor bound**: `τ(n) ≤ C_δ n^δ`. -/
theorem card_divisors_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ δ := by
  set P := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hP
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B : ℝ := 1 + 1 / (δ * Real.log 2) with hB
  have hB1 : 1 ≤ B := by rw [hB]; have : 0 < 1 / (δ * Real.log 2) := by positivity
                         linarith
  refine ⟨B ^ P, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  have hnδ : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast; rfl
  -- factorwise bound
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (if p < P then B else 1) * ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set a := n.factorization p
    have hpa : ((p : ℝ) ^ a) ^ δ = ((p : ℝ) ^ δ) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [hpa]
    split_ifs with hpP
    · -- `p^{δa} ≥ 2^{δa} ≥ 1 + aδ log 2`
      have h1 : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      have h2 : ((2 : ℝ) ^ δ) ^ a ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by positivity) h1 a
      have h3 : 1 + a * δ * Real.log 2 ≤ ((2 : ℝ) ^ δ) ^ a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        have := Real.add_one_le_exp (Real.log 2 * (δ * a))
        nlinarith
      have h4 : (a : ℝ) + 1 ≤ B * (1 + a * δ * Real.log 2) := by
        rw [hB]
        have hδl : 0 < δ * Real.log 2 := by positivity
        have e : (1 + 1 / (δ * Real.log 2)) * (1 + a * δ * Real.log 2) =
            1 + a * (δ * Real.log 2) + 1 / (δ * Real.log 2) + a := by field_simp; ring
        rw [e]
        have : 0 ≤ (a : ℝ) * (δ * Real.log 2) := by positivity
        have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
        linarith
      calc (a : ℝ) + 1 ≤ B * (1 + a * δ * Real.log 2) := h4
        _ ≤ B * ((2 : ℝ) ^ δ) ^ a := by gcongr
        _ ≤ B * ((p : ℝ) ^ δ) ^ a := by gcongr
    · -- `p ≥ 2^{1/δ}`, so `p^δ ≥ 2`
      push_neg at hpP
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hpP)
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have := Real.rpow_le_rpow (by positivity) h1 hδ.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
      have h3 : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by norm_num) h2 a
      have h4 : (a : ℝ) + 1 ≤ 2 ^ a := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) a
        norm_num at this; linarith
      linarith
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P then B else 1) * ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
        prod_le_prod₀ (fun p _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < P then B else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := prod_mul_distrib
    _ ≤ B ^ P * (n : ℝ) ^ δ := by
        rw [← hnδ]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [prod_ite, prod_const_one, mul_one, prod_const]
        calc B ^ (n.primeFactors.filter (fun p => p < P)).card
            ≤ B ^ (range P).card := by
              apply pow_le_pow_right₀ hB1
              apply card_le_card
              intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
          _ = B ^ P := by rw [card_range]

/-- the summand `μ(q)² c_q(h)/φ(q)²` -/
def gg (h q : ℕ) : ℝ := (μ q : ℝ) ^ 2 * ramanujanSum q h / (Nat.totient q : ℝ) ^ 2

lemma gg_zero (h : ℕ) : gg h 0 = 0 := by simp [gg]

/-- the constant `c` with `φ(n) ≥ c n^{7/8}` -/
lemma totient_78 : ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (7 / 8 : ℝ) ≤ Nat.totient n := by
  obtain ⟨c, hc, h⟩ := Erdos10.Totient.totient_ge (1 / 8) (by norm_num)
  refine ⟨c, hc, fun n hn => ?_⟩
  have := h n hn
  rwa [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at this

/-- `m^{1/2}/φ(m)²` -/
def kk (m : ℕ) : ℝ := (m : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient m : ℝ) ^ 2

lemma kk_nonneg (m : ℕ) : 0 ≤ kk m := by unfold kk; positivity

lemma summable_kk : Summable kk := by
  obtain ⟨c, hc, hφ⟩ := totient_78
  have hs : Summable (fun m : ℕ => c⁻¹ ^ 2 * ((m : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.2 (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le kk_nonneg (fun m => ?_) hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kk]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := hφ m hm
  have hpos : 0 < c * (m : ℝ) ^ (7 / 8 : ℝ) := by positivity
  unfold kk
  rw [div_le_iff₀ (by have := hpos.trans_le h1; positivity)]
  have h2 : (c * (m : ℝ) ^ (7 / 8 : ℝ)) ^ 2 ≤ (Nat.totient m : ℝ) ^ 2 :=
    pow_le_pow_left₀ hpos.le h1 2
  have e : c⁻¹ ^ 2 * ((m : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (c * (m : ℝ) ^ (7 / 8 : ℝ)) ^ 2 =
      (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (7 / 8 : ℝ)), ← Real.rpow_mul hm0.le,
      ← Real.rpow_neg hm0.le]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    rw [mul_comm, ← Real.rpow_add hm0]
    norm_num
  have hpos' : 0 ≤ c⁻¹ ^ 2 * ((m : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by positivity
  calc (m : ℝ) ^ (1 / 2 : ℝ) = c⁻¹ ^ 2 * ((m : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (c * (m : ℝ) ^ (7 / 8 : ℝ)) ^ 2 :=
        e.symm
    _ ≤ c⁻¹ ^ 2 * ((m : ℝ) ^ (5 / 4 : ℝ))⁻¹ * (Nat.totient m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hpos'

lemma abs_gg_le (h q : ℕ) (hh : 1 ≤ h) :
    |gg h q| * (q : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ e ∈ h.divisors, (if e ∣ q then (e : ℝ) * kk q else 0) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [gg_zero, abs_zero, zero_mul]
    exact sum_nonneg fun e _ => by split_ifs <;> [exact mul_nonneg (by positivity) (kk_nonneg 0);
      exact le_rfl]
  have hφ0 : (0 : ℝ) ≤ (Nat.totient q : ℝ) ^ 2 := by positivity
  have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
    have : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [abs_nonneg ((μ q : ℝ)), sq_abs ((μ q : ℝ))]
  have h1 : |gg h q| ≤ |ramanujanSum q h| / (Nat.totient q : ℝ) ^ 2 := by
    unfold gg
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ0]
    apply div_le_div_of_nonneg_right _ hφ0
    have := abs_nonneg (ramanujanSum q h)
    nlinarith [sq_nonneg ((μ q : ℝ))]
  have h2 := abs_ramanujanSum_le q h hq
  have hcomm : ∑ e ∈ q.divisors, (if e ∣ h then (e : ℝ) else 0) =
      ∑ e ∈ h.divisors, (if e ∣ q then (e : ℝ) else 0) := by
    rw [← sum_filter, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, by omega⟩, h1⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  have hsq : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
  calc |gg h q| * (q : ℝ) ^ (1 / 2 : ℝ)
      ≤ (|ramanujanSum q h| / (Nat.totient q : ℝ) ^ 2) * (q : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hsq
    _ ≤ ((∑ e ∈ h.divisors, (if e ∣ q then (e : ℝ) else 0)) / (Nat.totient q : ℝ) ^ 2) *
          (q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hcomm]; gcongr
    _ = ∑ e ∈ h.divisors, (if e ∣ q then (e : ℝ) * kk q else 0) := by
        rw [sum_div, sum_mul]
        apply sum_congr rfl
        intro e _
        unfold kk
        split_ifs <;> ring

lemma kk_mul_le (e m : ℕ) (he : 1 ≤ e) :
    kk (e * m) ≤ (e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 * kk m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kk]
  have he0 : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hm0 : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 hm
  have hsup : (Nat.totient e : ℝ) * Nat.totient m ≤ Nat.totient (e * m) := by
    exact_mod_cast Nat.totient_super_multiplicative e m
  unfold kk
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have h1 : ((Nat.totient e : ℝ) * Nat.totient m) ^ 2 ≤ (Nat.totient (e * m) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsup 2
  rw [div_mul_div_comm, ← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- **Weighted partial sums**: `Σ_{q ∈ S} |g(q)| q^{1/2} ≤ τ(h)·c⁻²·K`. -/
lemma wsum_le (h : ℕ) (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (7 / 8 : ℝ) ≤ Nat.totient n) (S : Finset ℕ) :
    ∑ q ∈ S, |gg h q| * (q : ℝ) ^ (1 / 2 : ℝ) ≤
      (h.divisors.card : ℝ) * (c⁻¹ ^ 2 * ∑' m, kk m) := by
  set K := ∑' m, kk m with hK
  have hK0 : 0 ≤ K := tsum_nonneg kk_nonneg
  calc ∑ q ∈ S, |gg h q| * (q : ℝ) ^ (1 / 2 : ℝ)
      ≤ ∑ q ∈ S, ∑ e ∈ h.divisors, (if e ∣ q then (e : ℝ) * kk q else 0) :=
        sum_le_sum fun q _ => abs_gg_le h q hh
    _ = ∑ e ∈ h.divisors, ∑ q ∈ S, (if e ∣ q then (e : ℝ) * kk q else 0) := sum_comm
    _ ≤ ∑ e ∈ h.divisors, c⁻¹ ^ 2 * K := by
        apply sum_le_sum
        intro e he
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have he0 : (0 : ℝ) < e := by exact_mod_cast he1
        rw [← sum_filter, ← mul_sum]
        -- `Σ_{q ∈ S, e ∣ q} kk q ≤ (e^{1/2}/φ(e)²) K`
        have hinner : ∑ q ∈ S.filter (fun q => e ∣ q), kk q ≤
            (e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 * K := by
          calc ∑ q ∈ S.filter (fun q => e ∣ q), kk q
              ≤ ∑ q ∈ S.filter (fun q => e ∣ q),
                  (e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 * kk (q / e) := by
                apply sum_le_sum
                intro q hq
                rw [mem_filter] at hq
                obtain ⟨-, m, rfl⟩ := hq
                rw [Nat.mul_div_cancel_left m he1]
                exact kk_mul_le e m he1
            _ = (e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 *
                  ∑ m ∈ (S.filter (fun q => e ∣ q)).image (fun q => q / e), kk m := by
                rw [← mul_sum, sum_image]
                intro q1 hq1 q2 hq2 heq
                rw [coe_filter, Set.mem_setOf_eq] at hq1 hq2
                obtain ⟨-, m1, rfl⟩ := hq1
                obtain ⟨-, m2, rfl⟩ := hq2
                simp only [Nat.mul_div_cancel_left _ he1] at heq
                rw [heq]
            _ ≤ (e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 * K := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact summable_kk.sum_le_tsum _ (fun m _ => kk_nonneg m)
        -- `e^{3/2}/φ(e)² ≤ c⁻²`
        have hφe := hφ e he1
        have hpos : 0 < c * (e : ℝ) ^ (7 / 8 : ℝ) := by positivity
        have hbound : (e : ℝ) * ((e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2) ≤ c⁻¹ ^ 2 := by
          have hφ2 : (c * (e : ℝ) ^ (7 / 8 : ℝ)) ^ 2 ≤ (Nat.totient e : ℝ) ^ 2 :=
            pow_le_pow_left₀ hpos.le hφe 2
          have he32 : (e : ℝ) * (e : ℝ) ^ (1 / 2 : ℝ) ≤ ((e : ℝ) ^ (7 / 8 : ℝ)) ^ 2 := by
            have e1 : (e : ℝ) * (e : ℝ) ^ (1 / 2 : ℝ) = (e : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he0, Real.rpow_one]
            have e2 : ((e : ℝ) ^ (7 / 8 : ℝ)) ^ 2 = (e : ℝ) ^ (7 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul he0.le]; norm_num
            rw [e1, e2]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast he1) (by norm_num)
          have hφpos : 0 < (Nat.totient e : ℝ) ^ 2 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hφpos]
          calc (e : ℝ) * (e : ℝ) ^ (1 / 2 : ℝ) ≤ ((e : ℝ) ^ (7 / 8 : ℝ)) ^ 2 := he32
            _ = c⁻¹ ^ 2 * (c * (e : ℝ) ^ (7 / 8 : ℝ)) ^ 2 := by field_simp
            _ ≤ c⁻¹ ^ 2 * (Nat.totient e : ℝ) ^ 2 := by gcongr
        calc (e : ℝ) * ∑ q ∈ S.filter (fun q => e ∣ q), kk q
            ≤ (e : ℝ) * ((e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2 * K) :=
              mul_le_mul_of_nonneg_left hinner he0.le
          _ = (e : ℝ) * ((e : ℝ) ^ (1 / 2 : ℝ) / (Nat.totient e : ℝ) ^ 2) * K := by ring
          _ ≤ c⁻¹ ^ 2 * K := mul_le_mul_of_nonneg_right hbound hK0
    _ = (h.divisors.card : ℝ) * (c⁻¹ ^ 2 * K) := by rw [sum_const, nsmul_eq_mul]

lemma summable_abs_gg (h : ℕ) (hh : 1 ≤ h) : Summable (fun q => |gg h q|) := by
  obtain ⟨c, hc, hφ⟩ := totient_78
  refine @summable_of_sum_le _ _ ((h.divisors.card : ℝ) * (c⁻¹ ^ 2 * ∑' m, kk m))
    (fun q => abs_nonneg _) (fun S => ?_)
  refine le_trans ?_ (wsum_le h hh hc hφ S)
  apply sum_le_sum
  intro q _
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [gg_zero]
  · have : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
    nlinarith [abs_nonneg (gg h q)]

lemma summable_gg (h : ℕ) (hh : 1 ≤ h) : Summable (gg h) :=
  (summable_abs_gg h hh).of_abs

set_option maxHeartbeats 4000000 in
/-- **Tail**: `|Σ' g − Σ_{q ≤ N} g| ≤ (N+1)^{-1/2} τ(h) c⁻² K`. -/
lemma tail_le (h : ℕ) (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (7 / 8 : ℝ) ≤ Nat.totient n) (N : ℕ) :
    |∑' q, gg h q - ∑ q ∈ Icc 1 N, gg h q| ≤
      ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((h.divisors.card : ℝ) * (c⁻¹ ^ 2 * ∑' m, kk m)) := by
  set B := (h.divisors.card : ℝ) * (c⁻¹ ^ 2 * ∑' m, kk m) with hB
  have hsum := summable_gg h hh
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hIcc : ∑ q ∈ Icc 1 N, gg h q = ∑ q ∈ range (N + 1), gg h q := by
    rw [sum_range_succ', gg_zero, add_zero, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl; intro k _; rw [add_comm]
  rw [hIcc, ← hsplit, add_sub_cancel_left]
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have habs : Summable (fun i => |gg h (i + (N + 1))|) :=
    (summable_nat_add_iff (N + 1)).2 (summable_abs_gg h hh)
  have hnt : |∑' i, gg h (i + (N + 1))| ≤ ∑' i, |gg h (i + (N + 1))| := by
    have := norm_tsum_le_tsum_norm (f := fun i => gg h (i + (N + 1)))
      (by simpa [Real.norm_eq_abs] using habs)
    simpa [Real.norm_eq_abs] using this
  refine hnt.trans ?_
  · refine Real.tsum_le_of_sum_le (fun i => abs_nonneg _) (fun u => ?_)
    have hw := wsum_le h hh hc hφ (u.map ⟨fun i => i + (N + 1), add_left_injective _⟩)
    rw [sum_map] at hw
    have hpt : ∀ i ∈ u, |gg h (i + (N + 1))| ≤ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (|gg h (i + (N + 1))| * (((i + (N + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
      intro i _
      have hle : ((N : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (((i + (N + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
        Real.rpow_le_rpow hN0.le (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
          (by norm_num)
      have hinv : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hN0]; norm_num
      have h0 : 0 ≤ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by positivity
      calc |gg h (i + (N + 1))| = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) + 1) ^ (1 / 2 : ℝ) *
            |gg h (i + (N + 1))| := by rw [hinv, one_mul]
        _ ≤ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (((i + (N + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
            |gg h (i + (N + 1))| := by gcongr
        _ = _ := by ring
    calc ∑ i ∈ u, |gg h (i + (N + 1))|
        ≤ ∑ i ∈ u, ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            (|gg h (i + (N + 1))| * (((i + (N + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := sum_le_sum hpt
      _ = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            ∑ i ∈ u, |gg h (i + (N + 1))| * (((i + (N + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [mul_sum]
      _ ≤ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hB]; simpa using hw

/-! ### Multiplicativity and the Euler product -/

/-- `F(e) = e·[e ∣ h]` -/
def Fh (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun e => if e ∣ h ∧ e ≠ 0 then (e : ℝ) else 0, by simp⟩

lemma Fh_apply (h e : ℕ) : Fh h e = if e ∣ h ∧ e ≠ 0 then (e : ℝ) else 0 := rfl

lemma isMultiplicative_Fh (h : ℕ) (hh : 1 ≤ h) : (Fh h).IsMultiplicative := by
  refine ⟨by simp [Fh_apply], fun {m n} hmn => ?_⟩
  simp only [Fh_apply]
  by_cases hm : m ∣ h ∧ m ≠ 0
  · by_cases hn : n ∣ h ∧ n ≠ 0
    · rw [if_pos hm, if_pos hn, if_pos ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hmn hm.1 hn.1,
        mul_ne_zero hm.2 hn.2⟩]; push_cast; ring
    · rw [if_neg hn, mul_zero, if_neg]
      rintro ⟨h1, h2⟩
      exact hn ⟨(Dvd.intro_left m rfl).trans h1, right_ne_zero_of_mul h2⟩
  · rw [if_neg hm, zero_mul, if_neg]
    rintro ⟨h1, h2⟩
    exact hm ⟨(Dvd.intro n rfl).trans h1, left_ne_zero_of_mul h2⟩

/-- `c(h) = F * μ` -/
lemma ramanujanSum_eq_conv (q h : ℕ) :
    ramanujanSum q h = (Fh h * (μ : ArithmeticFunction ℝ)) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [ramanujanSum]
  rw [ramanujanSum_eq q h hq, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => Fh h a * (μ : ArithmeticFunction ℝ) b)]
  apply sum_congr rfl
  intro e he
  have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
  rw [Fh_apply, ArithmeticFunction.intCoe_apply]
  by_cases hd : e ∣ h
  · rw [if_pos hd, if_pos ⟨hd, he0⟩]
  · rw [if_neg hd, if_neg (fun h' => hd h'.1)]

lemma gg_mul (h : ℕ) (hh : 1 ≤ h) {m n : ℕ} (hmn : m.Coprime n) :
    gg h (m * n) = gg h m * gg h n := by
  have hF := (isMultiplicative_Fh h hh).mul (ArithmeticFunction.isMultiplicative_moebius.intCast)
  unfold gg
  rw [ramanujanSum_eq_conv, ramanujanSum_eq_conv, ramanujanSum_eq_conv,
    hF.map_mul_of_coprime hmn,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast
  rw [div_mul_div_comm]
  ring

lemma gg_one (h : ℕ) : gg h 1 = 1 := by
  simp [gg, ramanujanSum]

lemma gg_prime (h p : ℕ) (hp : p.Prime) :
    gg h p = ((if p ∣ h then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2 := by
  unfold gg
  rw [ArithmeticFunction.moebius_apply_prime hp, ramanujanSum_eq p h hp.pos, hp.divisors,
    sum_pair hp.one_lt.ne, Nat.totient_prime hp]
  rw [Nat.div_self hp.pos, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_one]
  push_cast [Nat.cast_sub hp.one_le]
  simp only [one_dvd, if_true]
  ring

lemma gg_prime_pow (h p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) : gg h (p ^ k) = 0 := by
  unfold gg
  rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  simp

lemma tsum_gg_prime_pow (h p : ℕ) (hp : p.Prime) :
    ∑' e, gg h (p ^ e) = 1 + gg h p := by
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ, gg_one]
  · intro e he
    simp only [mem_range, not_lt] at he
    exact gg_prime_pow h p e hp he

/-- **Euler product** for the singular series. -/
lemma euler_gg (h : ℕ) (hh : 1 ≤ h) :
    ∏' p : Nat.Primes, (1 + gg h p) = ∑' n, gg h n := by
  have := EulerProduct.eulerProduct_tprod (f := gg h) (gg_one h) (fun hmn => gg_mul h hh hmn)
    (by simpa [Real.norm_eq_abs] using summable_abs_gg h hh) (gg_zero h)
  rw [← this]
  exact tprod_congr fun p => (tsum_gg_prime_pow h p p.prop).symm

/-- the twin-prime factor `T(p)` -/
def Tfac (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1

/-- the correction `(p−1)/(p−2)` for odd `p ∣ h` -/
def Bfac (h n : ℕ) : ℝ :=
  if n ∈ h.primeFactors.filter (fun p => 2 < p) then ((n : ℝ) - 1) / ((n : ℝ) - 2) else 1

/-- the factor `2` at `p = 2` -/
def Dfac (n : ℕ) : ℝ := if n = 2 then 2 else 1

lemma twinConstant_eq : twinConstant = ∏' n, Tfac n := rfl

lemma multipliable_Tfac : Multipliable Tfac := by
  set f : ℕ → ℝ := fun n => if n.Prime ∧ 2 < n then -(1 / ((n : ℝ) - 1) ^ 2) else 0 with hf
  have hT : Tfac = fun n => 1 + f n := by
    funext n; simp only [Tfac, hf]; split_ifs <;> ring
  rw [hT]
  apply Real.multipliable_one_add_of_summable
  have hs : Summable (fun n : ℕ => 4 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 4
  refine Summable.of_norm_bounded hs (fun n => ?_)
  simp only [hf]
  split_ifs with hn
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn.2
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [norm_neg, Real.norm_of_nonneg (by positivity), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · simp only [norm_zero]; positivity

lemma prod_split (h : ℕ) (hh : 1 ≤ h) (heven : Even h) (n : ℕ) :
    (if n.Prime then 1 + gg h n else 1) = Tfac n * (Bfac h n * Dfac n) := by
  unfold Tfac Bfac Dfac
  by_cases hn : n.Prime
  · rw [if_pos hn, gg_prime h n hn]
    by_cases h2 : n = 2
    · subst h2
      have hd : 2 ∣ h := even_iff_two_dvd.1 heven
      simp [hd]
      norm_num
    · have hgt : 2 < n := lt_of_le_of_ne hn.two_le (Ne.symm h2)
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hgt
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
      rw [if_pos (show n.Prime ∧ 2 < n from ⟨hn, hgt⟩), if_neg h2, mul_one]
      by_cases hd : n ∣ h
      · have hmem : n ∈ h.primeFactors.filter (fun p => 2 < p) := by
          simp only [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hn, hd, by omega⟩, hgt⟩
        rw [if_pos hd, if_pos hmem]
        field_simp
        ring
      · have hmem : n ∉ h.primeFactors.filter (fun p => 2 < p) := by
          simp only [mem_filter, Nat.mem_primeFactors]; tauto
        rw [if_neg hd, if_neg hmem]
        field_simp
        ring
  · have hmem : n ∉ h.primeFactors.filter (fun p => 2 < p) := by
      simp only [mem_filter, Nat.mem_primeFactors]; tauto
    have h2 : n ≠ 2 := fun h2 => hn (h2 ▸ Nat.prime_two)
    rw [if_neg hn, if_neg (show ¬ (n.Prime ∧ 2 < n) from fun h' => hn h'.1), if_neg hmem, if_neg h2]
    ring

/-- **The Euler product equals the singular series** (even `h`). -/
lemma euler_eq_singularSeries (h : ℕ) (hh : 1 ≤ h) (heven : Even h) :
    ∏' p : Nat.Primes, (1 + gg h p) = singularSeries h := by
  have h1 : ∏' p : Nat.Primes, (1 + gg h p) =
      ∏' n : ℕ, (if n.Prime then 1 + gg h n else 1) := by
    refine (_root_.tprod_subtype {n : ℕ | n.Prime} (fun n => 1 + gg h n)).trans ?_
    apply tprod_congr
    intro n
    simp only [Set.mulIndicator_apply, Set.mem_setOf_eq]
  have hB : ∀ n ∉ h.primeFactors.filter (fun p => 2 < p), Bfac h n = 1 := fun n hn => by
    simp only [Bfac, if_neg hn]
  have hD : ∀ n ∉ ({2} : Finset ℕ), Dfac n = 1 := fun n hn => by
    simp only [mem_singleton] at hn; simp only [Dfac, if_neg hn]
  have hmB : Multipliable (Bfac h) := multipliable_of_ne_finset_one hB
  have hmD : Multipliable Dfac := multipliable_of_ne_finset_one hD
  rw [h1, tprod_congr (prod_split h hh heven), multipliable_Tfac.tprod_mul (hmB.mul hmD),
    hmB.tprod_mul hmD, tprod_eq_prod hB, tprod_eq_prod hD, ← twinConstant_eq]
  unfold singularSeries
  rw [prod_singleton]
  have : ∏ b ∈ h.primeFactors.filter (fun p => 2 < p), Bfac h b =
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    prod_congr rfl fun p hp => by simp only [Bfac, if_pos hp]
  rw [this]
  simp only [Dfac, if_true]
  ring

/-- `Σ' q, μ(q)² c_q(h)/φ(q)² = singularSeries h` for even `h ≥ 1`. -/
theorem tsum_gg_eq (h : ℕ) (hh : 1 ≤ h) (heven : Even h) : ∑' q, gg h q = singularSeries h := by
  rw [← euler_gg h hh, euler_eq_singularSeries h hh heven]

end RamTail

open RamTail in
/-- **Uniform tail of the Ramanujan singular series.** For any cutoff `Y(X) ≥ X^{1/4}`
(eventually), `Σ_{q ≤ Y(X)} μ(q)² c_q(h)/φ(q)² → singularSeries h`, uniformly in even
`1 ≤ h ≤ X`. -/
theorem singularSeries_partial (Y : ℝ → ℝ) (hY : ∀ᶠ X : ℝ in atTop, X ^ (1 / 4 : ℝ) ≤ Y X) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ X → Even h →
      |∑ q ∈ Icc 1 ⌊Y X⌋₊, (ArithmeticFunction.moebius q : ℝ) ^ 2 * ramanujanSum q h /
          (Nat.totient q : ℝ) ^ 2 - singularSeries h| ≤ ε := by
  intro ε hε
  obtain ⟨c, hc, hφ⟩ := totient_78
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le (1 / 16) (by norm_num)
  set K := ∑' m, kk m with hKdef
  have hK0 : 0 ≤ K := tsum_nonneg kk_nonneg
  set A := Cτ * (c⁻¹ ^ 2 * K) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have ht : Tendsto (fun X : ℝ => A * X ^ (-(1 / 16 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).const_mul A
  filter_upwards [hY, ht.eventually (Iic_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with
    X hYX hA hX1 h hh0 hhX heven
  have hh : 1 ≤ h := hh0
  have hX0 : 0 < X := by linarith
  set N := ⌊Y X⌋₊ with hN
  have hdef : ∑ q ∈ Icc 1 N, (ArithmeticFunction.moebius q : ℝ) ^ 2 * ramanujanSum q h /
      (Nat.totient q : ℝ) ^ 2 = ∑ q ∈ Icc 1 N, gg h q := rfl
  rw [hdef, ← tsum_gg_eq h hh heven, abs_sub_comm]
  refine (tail_le h hh hc hφ N).trans ?_
  -- `(N+1)^{-1/2} ≤ X^{-1/8}`
  have hX4 : 0 < X ^ (1 / 4 : ℝ) := by positivity
  have hNY : X ^ (1 / 4 : ℝ) ≤ (N : ℝ) + 1 := by
    have hYpos : 0 < Y X := hX4.trans_le hYX
    exact hYX.trans (Nat.lt_floor_add_one (Y X)).le
  have h1 : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 8 : ℝ)) := by
    calc ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (X ^ (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hX4 hNY (by norm_num)
      _ = X ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_mul hX0.le]; norm_num
  -- `τ(h) ≤ Cτ X^{1/16}`
  have h2 : ((h.divisors.card : ℕ) : ℝ) ≤ Cτ * X ^ (1 / 16 : ℝ) :=
    (hτ h hh).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hhX (by norm_num)) hCτ.le)
  have hB0 : 0 ≤ c⁻¹ ^ 2 * K := by positivity
  calc ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((h.divisors.card : ℝ) * (c⁻¹ ^ 2 * K))
      ≤ X ^ (-(1 / 8 : ℝ)) * ((Cτ * X ^ (1 / 16 : ℝ)) * (c⁻¹ ^ 2 * K)) := by
        gcongr
    _ = A * (X ^ (-(1 / 8 : ℝ)) * X ^ (1 / 16 : ℝ)) := by rw [hAdef]; ring
    _ = A * X ^ (-(1 / 16 : ℝ)) := by rw [← Real.rpow_add hX0]; norm_num
    _ ≤ ε := hA

end

end Erdos10.Explicit.Signed
