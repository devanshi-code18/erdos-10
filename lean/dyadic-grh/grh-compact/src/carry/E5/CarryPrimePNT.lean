import E5.CylGen

/-!
# Dyadic prime sums in characters (analytic bridge for the carry-convolution bound)

`dyadicPrimeCharInterval_of_grhchar2 : GRHchar2 → DyadicPrimeCharInterval`: for `χ` modulo `2^K`
and `2^K ≤ a ≤ b`,
`|Σ_{a<p≤b} χ(p) log p − δ_χ (b − a)| ≤ C b^{1/2} log²(2b)`.
Proof: difference of `ψ(·, χ)` at the two endpoints (`GRHchar2`), minus the prime powers, whose
total von Mangoldt mass up to `b` is `O(b^{1/2} log² b)` (`nonprime_lambda`), using `|χ| ≤ 1`.
-/

namespace E5.Carry

open Finset ArithmeticFunction Real

open Classical in
def DyadicPrimeCharInterval : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ (χ : DirichletCharacter ℂ (2 ^ K)) (a b : ℕ),
    2 ^ K ≤ a → a ≤ b →
    ‖(∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * χ (p : ZMod (2 ^ K))) -
      (if χ = 1 then ((b - a : ℕ) : ℂ) else 0)‖ ≤
      C * Real.sqrt (b : ℝ) * (Real.log (2 * (b : ℝ))) ^ 2

/-- Prime powers up to `b`: total von Mangoldt mass `≤ 15 b^{1/2} log²(2b)`. -/
theorem nonprime_mass_le (b : ℕ) (hb : 2 ≤ b) :
    ∑ n ∈ (Finset.range (2 ^ (Nat.log 2 b + 1))).filter (fun n => ¬ n.Prime), (vonMangoldt n : ℝ) ≤
      15 * Real.sqrt (b : ℝ) * (Real.log (2 * (b : ℝ))) ^ 2 := by
  set L := Nat.log 2 b + 1 with hL
  refine (E5.Cyl.nonprime_lambda L).trans ?_
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- 2^L ≤ 2b
  have h2L : ((2 : ℝ) ^ L) ≤ 2 * b := by
    have h := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
    have : ((2 ^ L : ℕ) : ℝ) ≤ 2 * b := by
      rw [hL, pow_succ]; push_cast
      have : ((2 ^ Nat.log 2 b : ℕ) : ℝ) ≤ b := by exact_mod_cast h
      push_cast at this; linarith
    exact_mod_cast this
  -- √(2^L) + 1 ≤ 3 √b
  have hsq : Real.sqrt ((2 : ℝ) ^ L) + 1 ≤ 3 * Real.sqrt b := by
    have h1 : Real.sqrt ((2 : ℝ) ^ L) ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt h2L
    have h2 : Real.sqrt (2 * (b : ℝ)) = Real.sqrt 2 * Real.sqrt b := Real.sqrt_mul (by norm_num) _
    have h3 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : 1 ≤ Real.sqrt b := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h5 : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
    nlinarith
  -- L ≤ log(2b)/log 2 and 1 ≤ log(2b)/log 2
  set lb := Real.log (2 * (b : ℝ)) with hlb
  have hlb4 : Real.log 4 ≤ lb := Real.log_le_log (by norm_num) (by linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLle : (L : ℝ) * Real.log 2 ≤ lb := by
    have h := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
    have h' : ((2 ^ L : ℕ) : ℝ) ≤ 2 * b := by exact_mod_cast h2L
    have := Real.log_le_log (by positivity) h'
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hL1 : ((L : ℝ) + 1) * Real.log 2 ≤ 2 * lb := by linarith
  have hlb0 : 0 ≤ lb := by linarith
  have hprod : ((L : ℝ) + 1) * L ≤ 5 * lb ^ 2 := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith
    have hA : ((L : ℝ) + 1) * L * (Real.log 2 * Real.log 2) ≤ 2 * lb * lb := by
      have : ((L : ℝ) + 1) * L * (Real.log 2 * Real.log 2) = (((L : ℝ) + 1) * Real.log 2) * ((L : ℝ) * Real.log 2) := by ring
      rw [this]
      exact mul_le_mul hL1 hLle (by positivity) (by linarith)
    have hB : (0.47 : ℝ) ≤ Real.log 2 * Real.log 2 := by nlinarith
    have hC : 0 ≤ ((L : ℝ) + 1) * L := by positivity
    nlinarith
  have hsb : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
  calc (Real.sqrt ((2 : ℝ) ^ L) + 1) * ((L : ℝ) + 1) * L
      = (Real.sqrt ((2 : ℝ) ^ L) + 1) * (((L : ℝ) + 1) * L) := by ring
    _ ≤ (3 * Real.sqrt b) * (5 * lb ^ 2) :=
        mul_le_mul hsq hprod (by positivity) (by positivity)
    _ = 15 * Real.sqrt (b : ℝ) * lb ^ 2 := by ring

theorem dyadicPrimeCharInterval_of_grhchar2 (hG : E5.Cyl.GRHchar2) : DyadicPrimeCharInterval := by
  obtain ⟨C₀, hC₀, hG⟩ := hG
  refine ⟨2 * C₀ + 15, by positivity, ?_⟩
  intro K hK χ a b hKa hab
  have h2K : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have ha2 : 2 ≤ a := le_trans h2K hKa
  have hb2 : 2 ≤ b := le_trans ha2 hab
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  set f : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * χ (n : ZMod (2 ^ K)) with hf
  -- ψ(b) − ψ(a) = Σ_{a<n≤b}
  have hdiff : E5.Cyl.psiChi χ b - E5.Cyl.psiChi χ a = ∑ n ∈ Finset.Ioc a b, f n := by
    unfold E5.Cyl.psiChi
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (a + 1))
      (by omega : a + 1 ≤ b + 1), add_sub_cancel_left, Finset.Ico_add_one_add_one_eq_Ioc]
  have hsplit : ∑ n ∈ Finset.Ioc a b, f n = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * χ (p : ZMod (2 ^ K)) +
      ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), f n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) Nat.Prime]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hf]; simp only
    rw [vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
  have hδ : (if χ = 1 then ((b - a : ℕ) : ℂ) else 0) =
      (if χ = 1 then (b : ℂ) else 0) - (if χ = 1 then (a : ℂ) else 0) := by
    split_ifs
    · push_cast [Nat.cast_sub hab]; ring
    · ring
  -- the nonprime part
  have hnp : ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), f n‖ ≤
      15 * Real.sqrt (b : ℝ) * (Real.log (2 * (b : ℝ))) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (nonprime_mass_le b hb2)
    have h1 : ∀ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), ‖f n‖ ≤ (vonMangoldt n : ℝ) := by
      intro n _
      rw [hf]; simp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
    refine (Finset.sum_le_sum h1).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg _ fun n _ _ => vonMangoldt_nonneg
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2⟩
    have := (Finset.mem_Ioc.1 h1).2
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) b
    omega
  -- GRH at the endpoints
  have hGb := hG K hK χ b (le_trans hKa hab)
  have hGa := hG K hK χ a hKa
  have hlogb : Real.log b ≤ Real.log (2 * b) := Real.log_le_log (by linarith) (by linarith)
  have hloga : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by exact_mod_cast hab)
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hsab : Real.sqrt (a : ℝ) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by exact_mod_cast hab)
  have hGa' : C₀ * Real.sqrt a * Real.log a ^ 2 ≤ C₀ * Real.sqrt b * (Real.log (2 * b)) ^ 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hsab hC₀) _ (by positivity) (by positivity)
    exact pow_le_pow_left₀ hla0 (hloga.trans hlogb) 2
  have hGb' : C₀ * Real.sqrt b * Real.log b ^ 2 ≤ C₀ * Real.sqrt b * (Real.log (2 * b)) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (hla0.trans hloga) hlogb 2
  have key : (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ (p : ZMod (2 ^ K))) -
      (if χ = 1 then ((b - a : ℕ) : ℂ) else 0) =
      (E5.Cyl.psiChi χ b - (if χ = 1 then (b : ℂ) else 0)) -
        (E5.Cyl.psiChi χ a - (if χ = 1 then (a : ℂ) else 0)) -
        ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), f n := by
    rw [hδ]
    have := hdiff.trans hsplit
    linear_combination -this
  rw [key]
  calc ‖(E5.Cyl.psiChi χ b - (if χ = 1 then (b : ℂ) else 0)) -
        (E5.Cyl.psiChi χ a - (if χ = 1 then (a : ℂ) else 0)) -
        ∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), f n‖
      ≤ ‖E5.Cyl.psiChi χ b - (if χ = 1 then (b : ℂ) else 0)‖ +
        ‖E5.Cyl.psiChi χ a - (if χ = 1 then (a : ℂ) else 0)‖ +
        ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => ¬ n.Prime), f n‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ C₀ * √b * Real.log b ^ 2 + C₀ * √a * Real.log a ^ 2 +
        15 * Real.sqrt (b : ℝ) * (Real.log (2 * (b : ℝ))) ^ 2 := by gcongr
    _ ≤ (2 * C₀ + 15) * Real.sqrt (b : ℝ) * (Real.log (2 * (b : ℝ))) ^ 2 := by
        have e1 : (√(b : ℝ)) = Real.sqrt b := rfl
        nlinarith [hGa', hGb']

end E5.Carry
