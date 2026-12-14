import E7.TailD
import E7.Char

/-!
# E7 / Lemma 8.5 `lem:fixed-ls` (large sieve for the models), preliminaries

`sum_inv_totient_le`: `Σ_{q ≤ Q squarefree} 1/φ(q) ≤ K log Q` (`Q ≥ 3`), via the Euler product
`Π_{p≤Q}(1 + 1/(p−1))` and Mertens II (E0's `Erdos10.mertens2_proof`).
-/

open Finset BigOperators

namespace E7.LS

lemma totient_sqfree (q : ℕ) (hq : Squarefree q) :
    (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have h := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  have h' : Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (by rw [h, mul_comm])
  rw [h']; push_cast
  apply prod_congr rfl; intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp

lemma sum_inv_sub_one_le (Q : ℕ) :
    ∑ p ∈ Nat.primesLE Q, (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ p ∈ Nat.primesLE Q, (1 : ℝ) / p + 1 := by
  have h1 : ∀ p ∈ Nat.primesLE Q, (1 : ℝ) / ((p : ℝ) - 1) = 1 / p + (1 / ((p : ℝ) - 1) - 1 / p) := by
    intro p _; ring
  rw [sum_congr rfl h1, sum_add_distrib]
  refine add_le_add le_rfl ?_
  -- Σ_{p ≤ Q} (1/(p−1) − 1/p) ≤ Σ_{2 ≤ n ≤ Q} (1/(n−1) − 1/n) = 1 − 1/Q ≤ 1
  have hsub : Nat.primesLE Q ⊆ Icc 2 Q := by
    intro p hp; rw [Nat.mem_primesLE] at hp; exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  have hnn : ∀ n ∈ Icc 2 Q, 0 ≤ (1 : ℝ) / ((n : ℝ) - 1) - 1 / n := by
    intro n hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    rw [sub_nonneg]; apply one_div_le_one_div_of_le (by linarith) (by linarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)).trans ?_
  have tele : ∀ M : ℕ, ∑ n ∈ Icc 2 (M + 1), ((1 : ℝ) / ((n : ℝ) - 1) - 1 / n) = 1 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; field_simp; ring
  rcases Nat.lt_or_ge Q 2 with hQ | hQ
  · have : Icc 2 Q = ∅ := by ext n; simp; omega
    rw [this, sum_empty]; norm_num
  · obtain ⟨M, rfl⟩ : ∃ M, Q = M + 1 := ⟨Q - 1, by omega⟩
    rw [tele]
    have : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

/-- `Σ_{q ≤ Q squarefree} 1/φ(q) ≤ K log Q` -/
theorem sum_inv_totient_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ, 3 ≤ Q →
    ∑ q ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q ≤ K * Real.log Q := by
  obtain ⟨B, C, hM⟩ := Erdos10.mertens2_proof
  refine ⟨Real.exp (B + |C| + 1), (Real.exp_pos _).le, fun Q hQ => ?_⟩
  have hQr : (3:ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog1 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  set P := Nat.primesLE Q
  -- (b) the Euler product
  have hb : ∑ q ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q ≤
      ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [prod_one_add]
    have hval : ∀ q ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q =
        ∏ p ∈ q.primeFactors, 1 / ((p : ℝ) - 1) := by
      intro q hq
      rw [totient_sqfree q (mem_filter.mp hq).2, one_div, ← prod_inv_distrib]
      simp only [one_div]
    rw [sum_congr rfl hval]
    rw [← sum_image (s := (Icc 1 Q).filter Squarefree) (g := Nat.primeFactors)
      (f := fun T : Finset ℕ => ∏ p ∈ T, 1 / ((p : ℝ) - 1)) (fun a ha b hb h => by
        have ha' := (mem_filter.mp (mem_coe.mp ha)).2; have hb' := (mem_filter.mp (mem_coe.mp hb)).2
        rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb']
        exact congrArg (fun T => ∏ p ∈ T, p) h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro T hT
      rw [mem_image] at hT
      obtain ⟨q, hq, rfl⟩ := hT
      rw [mem_powerset]
      intro p hp
      rw [Nat.mem_primesLE]
      have hq' := mem_filter.mp hq
      exact ⟨(Nat.le_of_dvd (by have := (mem_Icc.mp hq'.1).1; omega) (Nat.dvd_of_mem_primeFactors hp)).trans
        (mem_Icc.mp hq'.1).2, Nat.prime_of_mem_primeFactors hp⟩
    · intro T hT _
      rw [mem_powerset] at hT
      apply prod_nonneg; intro p hp
      have := (Nat.mem_primesLE.mp (hT hp)).2.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      apply div_nonneg zero_le_one; linarith
  -- (c) exp bound
  have hc : ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have := (Nat.mem_primesLE.mp hp).2.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    · intro p _; rw [add_comm]; exact Real.add_one_le_exp _
  -- (d) Mertens
  have hd := hM Q (by linarith)
  have heq : (Finset.range (⌊(Q : ℝ)⌋₊ + 1)).filter Nat.Prime = P := by
    rw [Nat.floor_natCast]; ext p; rw [mem_filter, mem_range, Nat.mem_primesLE]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [heq] at hd
  have hd' : ∑ p ∈ P, (1 : ℝ) / p ≤ Real.log (Real.log Q) + B + |C| := by
    have h1 := (abs_le.mp hd).2
    have h2 : C / Real.log Q ≤ |C| := by
      rw [div_le_iff₀ (by linarith)]
      have := le_abs_self C; have := abs_nonneg C; nlinarith
    linarith
  have he := sum_inv_sub_one_le Q
  calc _ ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := hb
    _ ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)) := hc
    _ ≤ Real.exp (Real.log (Real.log Q) + (B + |C| + 1)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (B + |C| + 1) * Real.log Q := by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm]

open E7.Char

/-- the Ramanujan sum `c_q(m)` -/
noncomputable def cq (q m : ℕ) : ℝ :=
  ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), Real.cos (2 * Real.pi * b * m / q)

/-- the model `Λ_Q(m) = 2·1_{m odd} Σ_{q≤Q odd} μ(q)c_q(m)/φ(q)` -/
noncomputable def LamQ (Q m : ℕ) : ℝ :=
  if Odd m then 2 * ∑ q ∈ (Icc 1 Q).filter Odd, (ArithmeticFunction.moebius q : ℝ) * cq q m / Nat.totient q
  else 0

/-- **named input**: the dual large sieve inequality (Montgomery–Vaughan 1973, Selberg; constant
`N − 1 + δ⁻¹`, stated here with the weaker `N + δ⁻¹`): for points `α_r` that are `δ`-spaced modulo 1,
`Σ_{M<n≤M+N} |Σ_r y_r e(nα_r)|² ≤ (N + δ⁻¹) Σ_r |y_r|²`. -/
def DualLargeSieve : Prop :=
  ∀ (R : Finset (ℕ × ℕ × ℕ)) (α : ℕ × ℕ × ℕ → ℝ) (y : ℕ × ℕ × ℕ → ℂ) (δ : ℝ), 0 < δ →
    (∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ n : ℤ, δ ≤ |α r - α r' - n|) → ∀ M N : ℕ,
    ∑ n ∈ Ioc M (M + N), ‖∑ r ∈ R, y r * ee (n * α r)‖ ^ 2 ≤ (N + 1 / δ) * ∑ r ∈ R, ‖y r‖ ^ 2

/-- the frequencies `(q, b, s)`: `q ≤ Q` odd, `b < q` coprime, `s ∈ {0,1}`; `α = b/q + s/2` -/
def Rset (Q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Icc 1 Q).filter Odd) ×ˢ (range Q) ×ˢ (range 2)).filter (fun x => x.2.1 < x.1 ∧ Nat.Coprime x.2.1 x.1)

noncomputable def alpha (x : ℕ × ℕ × ℕ) : ℝ := (x.2.1 : ℝ) / x.1 + (x.2.2 : ℝ) / 2

noncomputable def yv (x : ℕ × ℕ × ℕ) : ℂ :=
  ((ArithmeticFunction.moebius x.1 : ℝ) / Nat.totient x.1 * (if x.2.2 = 0 then 1 else -1) : ℝ)

lemma ee_half (m : ℕ) : ee ((m : ℝ) * (1 / 2)) = (-1) ^ m := by
  unfold ee
  have : 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * (1 / 2) : ℝ) : ℂ) = m * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma re_ee (x : ℝ) : (ee x).re = Real.cos (2 * Real.pi * x) := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma sum_Rset (Q : ℕ) (f : ℕ × ℕ × ℕ → ℂ) :
    ∑ r ∈ Rset Q, f r = ∑ q ∈ (Icc 1 Q).filter Odd, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ s ∈ range 2, f (q, b, s) := by
  rw [Finset.sum_finset_product (Rset Q) ((Icc 1 Q).filter Odd)
    (fun q => ((range q).filter (fun b => Nat.Coprime b q)) ×ˢ range 2)]
  · apply sum_congr rfl; intro q _; rw [sum_product]
  · intro p
    simp only [Rset, mem_filter, mem_product, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, h2⟩, ⟨h5, h6⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h5, h6⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, by omega, h4⟩, h5, h6⟩

/-- `Λ_Q(m) = Re Σ_r y_r e(mα_r)` -/
lemma LamQ_eq_re (Q m : ℕ) : LamQ Q m = (∑ r ∈ Rset Q, yv r * ee (m * alpha r)).re := by
  rw [sum_Rset, Complex.re_sum]
  unfold LamQ
  have hinner : ∀ q b : ℕ, (∑ s ∈ range 2, yv (q, b, s) * ee (m * alpha (q, b, s))).re =
      (ArithmeticFunction.moebius q : ℝ) / Nat.totient q * Real.cos (2 * Real.pi * b * m / q) * (1 - (-1) ^ m) := by
    intro q b
    simp only [sum_range_succ, sum_range_zero, zero_add, yv, alpha]
    simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, if_neg one_ne_zero, ↓reduceIte]
    have e1 : ee (m * ((b : ℝ) / q + 1 / 2)) = ee (m * ((b : ℝ) / q)) * (-1) ^ m := by
      rw [mul_add, ee_add, ee_half]
    rw [e1]
    have hre : (ee (m * ((b : ℝ) / q))).re = Real.cos (2 * Real.pi * b * m / q) := by
      rw [re_ee]; congr 1; ring
    have hpow : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_neg,
      zero_mul, sub_zero, hre, ↓reduceIte]
    ring
  simp only [Complex.re_sum, hinner]
  split_ifs with hm
  · rw [hm.neg_one_pow, mul_sum]
    apply sum_congr rfl; intro q _
    unfold cq
    rw [mul_sum, sum_div, mul_sum]
    apply sum_congr rfl; intro b _
    ring
  · rw [(Nat.not_odd_iff_even.mp hm).neg_one_pow, sub_self]; simp only [mul_zero, sum_const_zero]

lemma mem_Rset {Q : ℕ} {r : ℕ × ℕ × ℕ} (hr : r ∈ Rset Q) :
    1 ≤ r.1 ∧ r.1 ≤ Q ∧ Odd r.1 ∧ r.2.1 < r.1 ∧ Nat.Coprime r.2.1 r.1 ∧ r.2.2 < 2 := by
  simp only [Rset, mem_filter, mem_product, mem_Icc, mem_range] at hr
  exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.2.1, hr.2.2, hr.1.2.2⟩

/-- the frequencies are `1/(2Q²)`-spaced modulo 1 -/
lemma spacing (Q : ℕ) (hQ : 1 ≤ Q) (r : ℕ × ℕ × ℕ) (hr : r ∈ Rset Q) (r' : ℕ × ℕ × ℕ) (hr' : r' ∈ Rset Q)
    (hne : r ≠ r') (n : ℤ) : 1 / (2 * (Q : ℝ) ^ 2) ≤ |alpha r - alpha r' - n| := by
  obtain ⟨q, b, s⟩ := r
  obtain ⟨q', b', s'⟩ := r'
  obtain ⟨hq1, hqQ, hqo, hbq, hcop, hs⟩ := mem_Rset hr
  obtain ⟨hq1', hqQ', hqo', hbq', hcop', hs'⟩ := mem_Rset hr'
  simp only at *
  set K : ℤ := 2 * b * q' + s * q * q' - 2 * b' * q - s' * q * q' - 2 * n * q * q'
  have hK : alpha (q, b, s) - alpha (q', b', s') - n = K / (2 * q * q') := by
    simp only [alpha, K]; push_cast; field_simp; ring
  have hK0 : K ≠ 0 := by
    intro hK0
    simp only [K] at hK0
    obtain ⟨c, hc⟩ := hqo; obtain ⟨c', hc'⟩ := hqo'
    interval_cases s <;> interval_cases s'
    · -- s = s' = 0
      have h1 : (b : ℤ) * q' = b' * q + n * q * q' := by linarith
      have hqq' : q ∣ q' := by
        have : (q : ℤ) ∣ b * q' := ⟨b' + n * q', by rw [h1]; ring⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by exact_mod_cast this))
      have hq'q : q' ∣ q := by
        have : (q' : ℤ) ∣ b' * q := ⟨b - n * q, by linear_combination -h1⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hcop'.symm (by exact_mod_cast this))
      have hqe : q = q' := Nat.dvd_antisymm hqq' hq'q
      subst hqe
      have h2 : (b : ℤ) = b' + n * q := by
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        apply mul_right_cancel₀ hq0; linear_combination h1
      have hn : n = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have : n * (q : ℤ) ≤ -q := by nlinarith
          omega
        · have : n * (q : ℤ) ≥ q := by nlinarith
          omega
      subst hn
      have : b = b' := by omega
      exact hne (by rw [this])
    · exfalso
      have h : ((q : ℤ) * q') = 2 * (b * q' - b' * q - n * q * q') := by push_cast at hK0; linarith
      have hodd : Odd ((q : ℤ) * q') := by rw [hc, hc']; push_cast; exact ⟨2 * c * c' + c + c', by ring⟩
      exact (Int.not_even_iff_odd.mpr hodd) ⟨b * q' - b' * q - n * q * q', by rw [h]; ring⟩
    · exfalso
      have h : ((q : ℤ) * q') = 2 * (b' * q + n * q * q' - b * q') := by push_cast at hK0; linarith
      have hodd : Odd ((q : ℤ) * q') := by rw [hc, hc']; push_cast; exact ⟨2 * c * c' + c + c', by ring⟩
      exact (Int.not_even_iff_odd.mpr hodd) ⟨b' * q + n * q * q' - b * q', by rw [h]; ring⟩
    · -- s = s' = 1
      have h1 : (b : ℤ) * q' = b' * q + n * q * q' := by linarith
      have hqq' : q ∣ q' := by
        have : (q : ℤ) ∣ b * q' := ⟨b' + n * q', by rw [h1]; ring⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (by exact_mod_cast this))
      have hq'q : q' ∣ q := by
        have : (q' : ℤ) ∣ b' * q := ⟨b - n * q, by linear_combination -h1⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hcop'.symm (by exact_mod_cast this))
      have hqe : q = q' := Nat.dvd_antisymm hqq' hq'q
      subst hqe
      have h2 : (b : ℤ) = b' + n * q := by
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        apply mul_right_cancel₀ hq0; linear_combination h1
      have hn : n = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have : n * (q : ℤ) ≤ -q := by nlinarith
          omega
        · have : n * (q : ℤ) ≥ q := by nlinarith
          omega
      subst hn
      have : b = b' := by omega
      exact hne (by rw [this])
  rw [hK, abs_div]
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
    have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
    exact_mod_cast this
  have hd : |(2 * q * q' : ℝ)| ≤ 2 * (Q : ℝ) ^ 2 := by
    rw [abs_of_pos (by positivity)]
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    have : (0 : ℝ) ≤ q := by positivity
    nlinarith
  have hdpos : 0 < |(2 * q * q' : ℝ)| := by
    rw [abs_of_pos]; positivity
    have : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have : (1:ℝ) ≤ q' := by exact_mod_cast hq1'
    positivity
  calc 1 / (2 * (Q : ℝ) ^ 2) ≤ 1 / |(2 * q * q' : ℝ)| := one_div_le_one_div_of_le hdpos hd
    _ ≤ |(K : ℝ)| / |(2 * q * q' : ℝ)| := div_le_div_of_nonneg_right hK1 hdpos.le
    _ = _ := by push_cast; rfl

lemma sum_norm_y (Q : ℕ) :
    ∑ r ∈ Rset Q, ‖yv r‖ ^ 2 ≤ 2 * ∑ q ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient q := by
  have h : ∑ r ∈ Rset Q, ‖yv r‖ ^ 2 = ∑ q ∈ (Icc 1 Q).filter Odd, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ s ∈ range 2, ‖yv (q, b, s)‖ ^ 2 := by
    have := sum_Rset Q (fun r => ((‖yv r‖ ^ 2 : ℝ) : ℂ))
    exact_mod_cast this
  rw [h]
  have hval : ∀ q b s, s < 2 → ‖yv (q, b, s)‖ ^ 2 = ((ArithmeticFunction.moebius q : ℝ) / Nat.totient q) ^ 2 := by
    intro q b s hs
    unfold yv
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  have h2 : ∀ q ∈ (Icc 1 Q).filter Odd, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      ∑ s ∈ range 2, ‖yv (q, b, s)‖ ^ 2 = 2 * ((ArithmeticFunction.moebius q : ℝ) ^ 2 / Nat.totient q) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hφ : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [sum_congr rfl (fun b _ => sum_congr rfl (fun s hs => hval q b s (mem_range.mp hs)))]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have hcard : ((range q).filter (fun b => Nat.Coprime b q)).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]; congr 1; ext b; simp [Nat.coprime_comm]
    rw [hcard]; push_cast; field_simp
  rw [sum_congr rfl h2, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ q ∈ (Icc 1 Q).filter Odd, (ArithmeticFunction.moebius q : ℝ) ^ 2 / Nat.totient q
      ≤ ∑ q ∈ (Icc 1 Q).filter Odd, (if Squarefree q then (1 : ℝ) / Nat.totient q else 0) := by
          apply sum_le_sum; intro q _
          split_ifs with hsq
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            have : (((-1 : ℤ) ^ (ArithmeticFunction.cardFactors q) : ℤ) : ℝ) ^ 2 = 1 := by
              push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [this]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    _ ≤ ∑ q ∈ Icc 1 Q, (if Squarefree q then (1 : ℝ) / Nat.totient q else 0) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => by split_ifs <;> positivity)
    _ = _ := by rw [sum_filter]

/-- **Lemma 8.5 (ii)** (modulo `DualLargeSieve`): `Σ_{m∈J} Λ_Q(m)² ≤ K₀ X log Q` for every interval
`J` of at most `2X` integers (in particular `I' = [3X/4, 2X]`), whenever `4Q² ≤ X`, `Q ≥ 3`. -/
theorem ls_ii (hLS : DualLargeSieve) : ∃ K₀ : ℝ, ∀ X Q : ℕ, 3 ≤ Q → 4 * Q ^ 2 ≤ X → ∀ M N : ℕ, N ≤ 2 * X →
    ∑ m ∈ Ioc M (M + N), LamQ Q m ^ 2 ≤ K₀ * X * Real.log Q := by
  obtain ⟨K, hK0, hK⟩ := sum_inv_totient_le
  refine ⟨6 * K, fun X Q hQ hXQ M N hN => ?_⟩
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hδ : (0:ℝ) < 1 / (2 * (Q : ℝ) ^ 2) := by positivity
  have hls := hLS (Rset Q) alpha yv (1 / (2 * (Q : ℝ) ^ 2)) hδ
    (fun r hr r' hr' hne n => spacing Q (by omega) r hr r' hr' hne n) M N
  have h1 : ∀ m, LamQ Q m ^ 2 ≤ ‖∑ r ∈ Rset Q, yv r * ee (m * alpha r)‖ ^ 2 := by
    intro m
    rw [LamQ_eq_re]
    have := Complex.abs_re_le_norm (∑ r ∈ Rset Q, yv r * ee (m * alpha r))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hy := sum_norm_y Q
  have hsq := hK Q hQ
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg hQr
  have hXr : (4 * (Q : ℝ) ^ 2) ≤ X := by exact_mod_cast hXQ
  have hNr : (N : ℝ) ≤ 2 * X := by exact_mod_cast hN
  calc ∑ m ∈ Ioc M (M + N), LamQ Q m ^ 2
      ≤ ∑ m ∈ Ioc M (M + N), ‖∑ r ∈ Rset Q, yv r * ee (m * alpha r)‖ ^ 2 := sum_le_sum (fun m _ => h1 m)
    _ ≤ (N + 1 / (1 / (2 * (Q : ℝ) ^ 2))) * ∑ r ∈ Rset Q, ‖yv r‖ ^ 2 := by exact_mod_cast hls
    _ ≤ (3 * X) * (2 * (K * Real.log Q)) := by
        rw [one_div_one_div]
        apply mul_le_mul _ (hy.trans (by linarith)) (by positivity) (by positivity)
        linarith
    _ = 6 * K * X * Real.log Q := by ring

end E7.LS
