import E7.MaskC4

/-!
# E7 / masked primes (c), part 5: from the tests to the conclusions

* `disc_sum`: the numerics of the summed discrepancy;
* `disc_bound`: if all class tests at scale `x` pass, `Σ_{q≤√x} max_a |#(M ∩ (a mod q)) − |M|/q| ≤ 9 x^{3/4+5/32+θ}`;
* `eta_bound`: if the `M₂` test passes (and `x` is large), `η_k(E_k) ≥ (1/5) ω 2^{−3k−7} e^{−14(k+2)}`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

variable (k : ℕ)

lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- the numerics of the summed discrepancy -/
theorem disc_sum (x Q : ℕ) (hQ : Q ≤ Nat.sqrt x) (hx : 1 ≤ x) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ q ∈ Icc 1 Q, ((x : ℝ) ^ ((5 : ℝ) / 32 + θ) * Real.sqrt ((x : ℝ) / q + 1) + 2 +
      (x : ℝ) ^ ((5 : ℝ) / 32 + θ) * Real.sqrt ((x : ℝ) + 1) / q) ≤
      9 * (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + θ) := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set P := (x : ℝ) ^ ((5 : ℝ) / 32 + θ)
  have hP : 1 ≤ P := Real.one_le_rpow hx1 (by positivity)
  set u := (x : ℝ) ^ ((1 : ℝ) / 4)
  have hu : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have hsx : Real.sqrt x = u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hQr : (Q : ℝ) ≤ u ^ 2 := by
    rw [← hsx]
    calc (Q : ℝ) ≤ (Nat.sqrt x : ℝ) := by exact_mod_cast hQ
      _ ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt
  have hsQ : Real.sqrt Q ≤ u := by
    rw [Real.sqrt_le_left (by positivity)]; exact hQr
  have hsum := sum_inv_sqrt Q
  have hterm : ∀ q ∈ Icc 1 Q, (x : ℝ) ^ ((5 : ℝ) / 32 + θ) * Real.sqrt ((x : ℝ) / q + 1) + 2 +
      (x : ℝ) ^ ((5 : ℝ) / 32 + θ) * Real.sqrt ((x : ℝ) + 1) / q ≤
      P * u ^ 2 * (1 / Real.sqrt q) + P + 2 + P * (2 * u ^ 2) * (1 / Real.sqrt q) := by
    intro q hq
    rw [mem_Icc] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
    have hsq : 1 ≤ Real.sqrt (q : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : Real.sqrt ((x : ℝ) / q + 1) ≤ u ^ 2 * (1 / Real.sqrt q) + 1 := by
      have := sqrt_add_le' ((x : ℝ) / q) 1 (by positivity) (by norm_num)
      rw [Real.sqrt_div hx0.le, hsx, Real.sqrt_one] at this
      calc _ ≤ u ^ 2 / Real.sqrt q + 1 := this
        _ = _ := by ring
    have h2 : Real.sqrt ((x : ℝ) + 1) ≤ 2 * u ^ 2 := by
      rw [← hsx, Real.sqrt_le_left (by positivity)]
      have := Real.sq_sqrt hx0.le
      nlinarith [Real.sqrt_nonneg (x : ℝ), Real.one_le_sqrt.mpr hx1]
    have h3 : 1 / (q : ℝ) ≤ 1 / Real.sqrt q := one_div_le_one_div_of_le (by positivity)
      (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    have hP0 : 0 ≤ P := by linarith
    have hA : P * Real.sqrt ((x : ℝ) / q + 1) ≤ P * (u ^ 2 * (1 / Real.sqrt q) + 1) :=
      mul_le_mul_of_nonneg_left h1 hP0
    have hB : P * Real.sqrt ((x : ℝ) + 1) / q ≤ P * (2 * u ^ 2) * (1 / Real.sqrt q) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hP0) h3 (by positivity) (by positivity)
    have e : P * (u ^ 2 * (1 / Real.sqrt q) + 1) = P * u ^ 2 * (1 / Real.sqrt q) + P := by ring
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const,
    Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  have hPu : P * u ^ 3 = (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + θ) := by
    simp only [P, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; norm_num; ring
  rw [← hPu]
  have hs2 : ∑ q ∈ Icc 1 Q, 1 / Real.sqrt q ≤ 2 * u := hsum.trans (by linarith)
  have hs0 : 0 ≤ ∑ q ∈ Icc 1 Q, 1 / Real.sqrt q := sum_nonneg (fun q _ => by positivity)
  have hu2 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by norm_num)
  have hPu0 : 0 ≤ P * u ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs2 hPu0, mul_le_mul_of_nonneg_left hs2 (show 0 ≤ P * (2 * u ^ 2) by positivity),
    mul_le_mul_of_nonneg_left hQr (show (0 : ℝ) ≤ P by linarith), mul_le_mul_of_nonneg_left hu2 (show (0 : ℝ) ≤ P by linarith),
    mul_le_mul_of_nonneg_left hQr (show (0 : ℝ) ≤ 2 by norm_num)]

open Classical in
lemma Mset_filter_card (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (x q : ℕ) (a : Fin q) :
    (((Mset ω k x).filter (fun n => n % q = a)).card : ℝ) = GT (mX k x) (rm (mX k x) - k) (Iq k x q a) (ω (mX k x)) := by
  unfold Mset GT Iq
  rw [filter_filter, filter_filter]
  congr 2; ext n
  rw [Nat.mod_eq_of_lt a.isLt]
  simp only [mem_filter, mX]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

open Classical in
lemma Mset_card (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (x : ℕ) :
    ((Mset ω k x).card : ℝ) = GT (mX k x) (rm (mX k x) - k) (Iq k x 1 0) (ω (mX k x)) := by
  unfold Mset GT Iq
  congr 2
  rw [show (Itop (mX k x)).filter (fun n => n % 1 = 0 % 1) = Itop (mX k x) from filter_true_of_mem (fun n _ => by simp [Nat.mod_one])]

lemma pIn_le_one (w : ℝ) (hw : 0 ≤ w) (m : ℕ × ℕ) (ρ : ℕ) : 0 ≤ pIn w m ρ ∧ pIn w m ρ ≤ 1 := by
  unfold pIn
  have hmu : 0 ≤ muk w m.1 := by unfold muk; positivity
  have h0 : 0 ≤ muk w m.1 * ((B (Nm m) (Lm m) ρ).card / Bm m) := by
    have : (0 : ℝ) < Bm m := by exact_mod_cast Bm_pos m
    positivity
  constructor
  · rw [sub_nonneg, Real.exp_le_one_iff]; linarith
  · have := Real.exp_pos (-(muk w m.1 * ((B (Nm m) (Lm m) ρ).card / Bm m))); linarith

/-- **the summed discrepancy**, given the class tests -/
theorem disc_bound (w : ℝ) (hw : 0 ≤ w) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (x : ℕ) (hx : 1 ≤ x)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (htest : ∀ q ∈ Icc 1 (Nat.sqrt x), ∀ a ∈ range q, ω ∉ testC1 k w θ x q a) :
    (∑ q ∈ Icc 1 (Nat.sqrt x), ⨆ a : Fin q,
        |(((Mset ω k x).filter (fun n => n % q = a)).card : ℝ) - (Mset ω k x).card / q|) ≤
      9 * (x : ℝ) ^ ((3 : ℝ) / 4 + 5 / 32 + θ) := by
  refine le_trans ?_ (disc_sum x (Nat.sqrt x) le_rfl hx θ hθ)
  apply sum_le_sum
  intro q hq
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  apply ciSup_le
  intro a
  set p := pIn w (mX k x) (rm (mX k x) - k)
  obtain ⟨hp0, hp1⟩ := pIn_le_one w hw (mX k x) (rm (mX k x) - k)
  have h1 := htest q hq a (mem_range.mpr a.isLt)
  have h0 := htest 1 (by rw [mem_Icc]; exact ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr (by
    have := Nat.sqrt_pos.mpr (show 0 < x by omega); omega)⟩) 0 (by simp)
  unfold testC1 at h1 h0
  simp only [Set.mem_setOf_eq, not_le] at h1 h0
  rw [Mset_filter_card, Mset_card]
  set Ga := GT (mX k x) (rm (mX k x) - k) (Iq k x q a) (ω (mX k x))
  set G := GT (mX k x) (rm (mX k x) - k) (Iq k x 1 0) (ω (mX k x))
  have hI1 : Iq k x 1 0 = Itop (mX k x) := by
    unfold Iq; exact filter_true_of_mem (fun n _ => by simp [Nat.mod_one])
  rw [hI1] at h0
  -- class count
  have hcc := class_count q (Aend k x) (Nm (mX k x)) a (by omega) (Nat.sub_le _ _)
  have hIc : ((Itop (mX k x)).card : ℝ) = (Nm (mX k x) : ℝ) - Aend k x := by
    rw [Itop_eq, Nat.card_Ico, Nat.cast_sub (show Aend k x ≤ Nm (mX k x) by unfold Aend; exact Nat.sub_le _ _)]
  have hTa : |((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q| ≤ 2 := by
    rw [hIc]; unfold Iq; rw [Itop_eq]; exact hcc
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hx1r : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  simp only [Nat.cast_one, div_one] at h0
  have e : Ga - G / q = (Ga - (Iq k x q a).card * p) + p * (((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q) +
      (((Itop (mX k x)).card : ℝ) * p - G) / q := by field_simp; ring
  rw [e]
  have hA : |Ga - (Iq k x q a).card * p| ≤ thr θ x ((x : ℝ) / q + 1) := h1.le
  have hB : |p * (((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hp0]; nlinarith [abs_nonneg (((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q)]
  have hC : |(((Itop (mX k x)).card : ℝ) * p - G) / q| ≤ thr θ x ((x : ℝ) + 1) / q := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < q)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [abs_sub_comm]; exact h0.le
  calc |(Ga - (Iq k x q a).card * p) + p * (((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q) +
        (((Itop (mX k x)).card : ℝ) * p - G) / q|
      ≤ |Ga - (Iq k x q a).card * p| + |p * (((Iq k x q a).card : ℝ) - ((Itop (mX k x)).card : ℝ) / q)| +
        |(((Itop (mX k x)).card : ℝ) * p - G) / q| := abs_add_three _ _ _
    _ ≤ thr θ x ((x : ℝ) / q + 1) + 2 + thr θ x ((x : ℝ) + 1) / q := by linarith
    _ = _ := by unfold thr; ring

end E7.Mask
