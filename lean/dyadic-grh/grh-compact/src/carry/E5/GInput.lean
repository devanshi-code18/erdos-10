import E5.Gallagher
import E5.Totient
import E5.TiltRestrictedInput

/-!
# Theorem 6.14 (A‴): Lemma 6.13 in character form (named input) and the bounds it gives

`LemmaGchar` (paper Lemma 6.13, its main statement): there is `C` such that for all integers `x ≥ 2`,
`1 ≤ q ≤ x`, every Dirichlet character `χ` mod `q` and real `β`,
`|Σ_{n≤x} Λ(n) χ(n) e(nβ) − δ_χ Σ_{n≤x} e(nβ)| ≤ C x^{1/2} (1+|β|x)^{1/2} log²(qx)`,
with `δ_χ = 1` for the principal character and `0` otherwise.

From it: the residue-class variance (`meansq_f`) of the twisted sums and of their `β`-derivatives
(via partial summation), and the sup bound.
-/

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

open Classical in
/-- **Lemma 6.13** (character form), named input. -/
def LemmaGchar : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x → ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ,
    ‖∑ n ∈ Icc 1 x, ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β) -
      (if χ = 1 then ∑ n ∈ Icc 1 x, ee (n * β) else 0)‖ ≤
      C * √x * √(1 + |β| * x) * Real.log (q * x) ^ 2

/-- The unrestricted character estimate gives the restricted one. -/
theorem lemmaGchar_to_restricted (h : LemmaGchar) : LemmaGcharRestricted := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x hx q hq hqx χ β _ => hC x hx q hq hqx χ β⟩

/-- partial summation: `Σ_{n≤x} n a_n = Σ_{k<x} (A(x) − A(k))`, `A(m) = Σ_{n≤m} a_n` -/
lemma partial_sum (a : ℕ → ℂ) (x : ℕ) :
    ∑ n ∈ Icc 1 x, (n : ℂ) * a n = ∑ k ∈ range x, (∑ n ∈ Icc 1 x, a n - ∑ n ∈ Icc 1 k, a n) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, sum_Icc_succ_top (by omega)]
    have : ∑ k ∈ range x, (∑ n ∈ Icc 1 x, a n + a (x + 1) - ∑ n ∈ Icc 1 k, a n) =
        ∑ k ∈ range x, (∑ n ∈ Icc 1 x, a n - ∑ n ∈ Icc 1 k, a n) + x * a (x + 1) := by
      have e : ∀ k ∈ range x, ∑ n ∈ Icc 1 x, a n + a (x + 1) - ∑ n ∈ Icc 1 k, a n =
          (∑ n ∈ Icc 1 x, a n - ∑ n ∈ Icc 1 k, a n) + a (x + 1) := fun k _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [this]; push_cast; ring

lemma partial_sum_bound (a : ℕ → ℂ) (x : ℕ) (B : ℝ) (hB : ∀ m ≤ x, ‖∑ n ∈ Icc 1 m, a n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 x, (n : ℂ) * a n‖ ≤ 2 * x * B := by
  rw [partial_sum]
  calc ‖∑ k ∈ range x, (∑ n ∈ Icc 1 x, a n - ∑ n ∈ Icc 1 k, a n)‖
      ≤ ∑ k ∈ range x, ‖∑ n ∈ Icc 1 x, a n - ∑ n ∈ Icc 1 k, a n‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range x, (B + B) := by
        apply sum_le_sum; intro k hk
        refine (norm_sub_le _ _).trans (add_le_add (hB x le_rfl) (hB k (mem_range.1 hk).le))
    _ = 2 * x * B := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- the uniform bound `M̃ = (|C|+2) √x √(1+|β|x) (1 + log(qx))²` -/
noncomputable def Mt (C : ℝ) (x q : ℕ) (β : ℝ) : ℝ :=
  (|C| + 2) * √x * √(1 + |β| * x) * (1 + Real.log (q * x)) ^ 2

lemma Mt_nonneg (C : ℝ) (x q : ℕ) (β : ℝ) : 0 ≤ Mt C x q β := by unfold Mt; positivity

lemma vonMangoldt_le_log' (n : ℕ) : (vonMangoldt n : ℝ) ≤ Real.log n := vonMangoldt_le_log

open Classical in
/-- partial sums of the twisted sums, all `m ≤ x` (Lemma 6.13 for `m ≥ max(2, q)`, trivial below) -/
lemma partial_twisted (C : ℝ) (hC : TiltGBoundRestricted C)
    (x q : ℕ) (hx : 2 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ √x) (χ : DirichletCharacter ℂ q) (β : ℝ)
    (hβ : |β| * √(x : ℝ) ≤ 16) (m : ℕ) (hm : m ≤ x) :
    ‖∑ n ∈ Icc 1 m, (((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) * ee (n * β)‖ ≤
      Mt C x q β := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog0 : 0 ≤ Real.log (q * x) := Real.log_nonneg (by nlinarith)
  have hsplit : ∑ n ∈ Icc 1 m, (((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) * ee (n * β) =
      ∑ n ∈ Icc 1 m, ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β) -
        (if χ = 1 then ∑ n ∈ Icc 1 m, ee (n * β) else 0) := by
    simp_rw [sub_mul, sum_sub_distrib]
    split_ifs <;> simp
  rw [hsplit]
  by_cases hbig : 2 ≤ m ∧ q ≤ m
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmx : (m : ℝ) ≤ x := by exact_mod_cast hm
    have hβm : |β| * √(m : ℝ) ≤ 16 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmx) (abs_nonneg β)).trans hβ
    have h := hC m hbig.1 q hq hbig.2 χ β hβm
    refine h.trans ?_
    have hl1 : Real.log (q * m) ≤ Real.log (q * x) := Real.log_le_log (by nlinarith) (by nlinarith)
    have hl0 : 0 ≤ Real.log (q * m) := Real.log_nonneg (by nlinarith)
    have hs1 : √(m : ℝ) ≤ √x := Real.sqrt_le_sqrt hmx
    have hs2 : √(1 + |β| * m) ≤ √(1 + |β| * x) := Real.sqrt_le_sqrt (by nlinarith [abs_nonneg β])
    have hl2 : Real.log (q * m) ^ 2 ≤ (1 + Real.log (q * x)) ^ 2 := by nlinarith
    unfold Mt
    calc C * √(m : ℝ) * √(1 + |β| * m) * Real.log (q * m) ^ 2
        ≤ |C| * √(m : ℝ) * √(1 + |β| * m) * Real.log (q * m) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
      _ ≤ (|C| + 2) * √x * √(1 + |β| * x) * (1 + Real.log (q * x)) ^ 2 := by
          apply mul_le_mul _ hl2 (sq_nonneg _) (by positivity)
          apply mul_le_mul _ hs2 (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul (by linarith [abs_nonneg C]) hs1 (Real.sqrt_nonneg _) (by positivity)
  · -- trivial range: m < max(2, q) ≤ √x
    have hmq : (m : ℝ) ≤ √x := by
      push Not at hbig
      by_cases h2 : 2 ≤ m
      · have := hbig h2; have : (m : ℝ) ≤ q := by exact_mod_cast this.le
        linarith
      · push Not at h2
        have : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
        have : (1 : ℝ) ≤ √x := by rw [Real.one_le_sqrt]; exact hx1
        linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlx : Real.log x ≤ Real.log (q * x) := Real.log_le_log (by linarith) (by nlinarith)
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hterm : ∀ n ∈ Icc 1 m, ‖((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β)‖ ≤ Real.log x := by
      intro n hn
      simp only [mem_Icc] at hn
      rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      calc (vonMangoldt n : ℝ) * ‖χ (n : ZMod q)‖ ≤ (vonMangoldt n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) vonMangoldt_nonneg
        _ ≤ Real.log n := by rw [mul_one]; exact vonMangoldt_le_log
        _ ≤ Real.log x := Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
              (by exact_mod_cast (show n ≤ x by omega))
    have h1 : ‖∑ n ∈ Icc 1 m, ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β)‖ ≤ m * Real.log x := by
      calc _ ≤ ∑ n ∈ Icc 1 m, ‖((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 m, Real.log x := sum_le_sum hterm
        _ = m * Real.log x := by simp
    have h2 : ‖(if χ = 1 then ∑ n ∈ Icc 1 m, ee (n * β) else 0)‖ ≤ m := by
      split_ifs
      · calc ‖∑ n ∈ Icc 1 m, ee (n * β)‖ ≤ ∑ n ∈ Icc 1 m, ‖ee (n * β)‖ := norm_sum_le _ _
          _ = m := by simp [norm_ee]
      · simp
    calc _ ≤ m * Real.log x + m := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = m * (1 + Real.log x) := by ring
      _ ≤ √x * (1 + Real.log (q * x)) ^ 2 := by
          apply mul_le_mul hmq _ (by linarith) (Real.sqrt_nonneg _)
          nlinarith
      _ ≤ Mt C x q β := by
          unfold Mt
          have h3 : 1 ≤ √(1 + |β| * x) := by rw [Real.one_le_sqrt]; nlinarith [abs_nonneg β]
          have h4 : (1 : ℝ) ≤ |C| + 2 := by linarith [abs_nonneg C]
          have h5 : 0 ≤ √x * (1 + Real.log (q * x)) ^ 2 := by positivity
          calc √x * (1 + Real.log (q * x)) ^ 2 = 1 * √x * 1 * (1 + Real.log (q * x)) ^ 2 := by ring
            _ ≤ _ := by gcongr

end E5
