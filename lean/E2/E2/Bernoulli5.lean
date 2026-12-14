import E2.Bernoulli4
import E2.BlocksCount3

/-!
# Theorem 10.22, Bernoulli sharpness: the asymptotic statement

`bernoulli_sharp`: for `0 < η ≤ 1/3`, eventually in `T`,
`#{k mod 2^T − 1 : |S| ≥ T^{1−η}/8} ≥ 2^T exp(−14 T^{1−2η})`,
from `good_count` with `ε = T^{−η}`, `λ = T^{(1+η)/2}` (`λ² = T/ε`, `λε = T^{(1−η)/2} ≤ T^{1−2η}`).
Together with `count_asymp` (`≤ 2^T exp(−T^{1−2η−δ})` for every `δ > 0`) the exponent `1 − 2η`
is sharp. Nothing here depends on the factorization of `2^T − 1` (in particular it holds when
`2^T − 1` is prime).
-/

open Finset Real Filter

namespace Erdos10.E2.Bernoulli

open Erdos10.E2.Blocks

theorem ev_log_le (s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c) :
    ∀ᶠ T : ℕ in atTop, c * Real.log T + c ≤ (T : ℝ) ^ s := by
  have h := Erdos10.E2.BlocksCount.ev_L_nat s (2 * c * (Real.log 2 + 1)) hs (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with T hT hT1
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hlog : Real.log T = Real.logb 2 T * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hlb : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT1'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : c * Real.log T + c ≤ c * (Real.log 2 + 1) * (Real.logb 2 T + 5) := by
    rw [hlog]; nlinarith
  have h2 : c * (Real.log 2 + 1) * (Real.logb 2 T + 5) ≤ 2 * c * (Real.log 2 + 1) * (Real.logb 2 T + 5) ^ 2 := by
    have : (Real.logb 2 T + 5) ≤ 2 * (Real.logb 2 T + 5) ^ 2 := by nlinarith
    have hc' : 0 ≤ c * (Real.log 2 + 1) := by positivity
    nlinarith
  linarith

theorem two_mul_add_one_le (n : ℕ) (hn : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- **Theorem 10.22, sharpness of the counting bound.** -/
theorem bernoulli_sharp (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 3) :
    ∀ᶠ T : ℕ in atTop, 2 ^ T * Real.exp (-(14 * (T : ℝ) ^ (1 - 2 * η))) ≤
      (((range (2 ^ T - 1)).filter fun k : ℕ =>
        (T : ℝ) ^ (1 - η) / 8 ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card : ℝ) := by
  have hs : 0 < 1 - 2 * η := by linarith
  filter_upwards [eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hη0).eventually_ge_atTop 4),
    ev_log_le (1 - 2 * η) 3 hs (by norm_num),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0 < 2 * η by linarith)).eventually_ge_atTop (14 / Real.log 2 + 1))]
    with T hT4 hTη h3 h4
  classical
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  set ε : ℝ := (T : ℝ) ^ (-η) with hεdef
  set lam : ℝ := (T : ℝ) ^ ((1 + η) / 2) with hlamdef
  have hε : 0 < ε := Real.rpow_pos_of_pos hT0 _
  have hεTη : ε * (T : ℝ) ^ η = 1 := by
    rw [hεdef, ← Real.rpow_add hT0]; simp
  have hTηpos : 0 < (T : ℝ) ^ η := Real.rpow_pos_of_pos hT0 _
  have hε1 : ε ≤ 1 / 4 := by
    have : ε * 4 ≤ ε * (T : ℝ) ^ η := mul_le_mul_of_nonneg_left hTη hε.le
    linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos hT0 _
  have hlam2 : (T : ℝ) / ε ≤ lam ^ 2 := by
    have : lam ^ 2 = (T : ℝ) ^ (1 + η) := by
      rw [hlamdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    rw [this, div_le_iff₀ hε, hεdef, ← Real.rpow_add hT0]
    simp
  have hTe : (2 : ℝ) * T ≤ ((2 ^ T - 1 : ℕ) : ℝ) := by
    rw [e_cast]
    have : 2 * T + 1 ≤ 2 ^ T := two_mul_add_one_le T (by omega)
    have : (2 : ℝ) * T + 1 ≤ 2 ^ T := by exact_mod_cast this
    linarith
  have hTηT : (T : ℝ) ^ η ≤ T := by
    calc (T : ℝ) ^ η ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one _
  have he : Real.pi / (4 * ((2 ^ T - 1 : ℕ) : ℝ)) ≤ ε / 2 := by
    have hepos : (0 : ℝ) < ((2 ^ T - 1 : ℕ) : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpi := Real.pi_le_four
    have : (4 : ℝ) ≤ ε * (4 * ((2 ^ T - 1 : ℕ) : ℝ)) := by
      have h1 : ε * (4 * (2 * (T : ℝ) ^ η)) = 8 := by rw [show ε * (4 * (2 * (T : ℝ) ^ η)) = 8 * (ε * (T : ℝ) ^ η) by ring, hεTη]; ring
      have h2 : ε * (4 * (2 * (T : ℝ) ^ η)) ≤ ε * (4 * ((2 ^ T - 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le; linarith
      linarith
    nlinarith
  have hG := good_count T hT4 ε lam hε hε1 hlam hlam2 he
  -- exponents
  set x : ℝ := (T : ℝ) ^ (1 - 2 * η) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hT1 hs.le
  have hTε2 : (T : ℝ) * ε ^ 2 = x := by
    have : (T : ℝ) ^ (1 + (-η + -η)) = (T : ℝ) * ε ^ 2 := by
      rw [Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one, hεdef, sq]
    rw [← this, hxdef]; congr 1; ring
  have hlε : lam * ε ≤ x := by
    rw [hlamdef, hεdef, ← Real.rpow_add hT0, hxdef]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hε8 : Real.exp (-x) ≤ ε / 8 := by
    have hlogε : Real.log (ε / 8) = -η * Real.log T - Real.log 8 := by
      rw [Real.log_div hε.ne' (by norm_num), hεdef, Real.log_rpow hT0]
    rw [← Real.exp_log (show 0 < ε / 8 by positivity), Real.exp_le_exp, hlogε]
    have hl8 : Real.log 8 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 2 ^ 2 by norm_num)
      have h8 : Real.log 8 = Real.log (8 / 2 ^ 2) + 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
      have := Real.log_two_lt_d9
      norm_num at *
      linarith
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
    have : η * Real.log T ≤ 3 * Real.log T := by nlinarith
    linarith
  have hGx : Real.exp (T * Real.log 2 - 13 * x) ≤
      ((univ.filter fun w : Fin T → Bool => (1 / 2 - ε) * T - lam ≤ (wt w : ℝ) ∧
        T * ε / 8 ≤ ‖S ((kw w : ℕ) : ℤ) (2 ^ T - 1) T‖).card : ℝ) := by
    refine le_trans ?_ hG
    have : Real.exp (T * Real.log 2 - 13 * x) ≤
        Real.exp (-x) * Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : 4 * T * ε ^ 2 = 4 * x := by rw [← hTε2]; ring
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right hε8 (Real.exp_pos _).le)
  -- from words to `k`
  set G := univ.filter fun w : Fin T → Bool => (1 / 2 - ε) * T - lam ≤ (wt w : ℝ) ∧
    T * ε / 8 ≤ ‖S ((kw w : ℕ) : ℤ) (2 ^ T - 1) T‖
  set K := (range (2 ^ T - 1)).filter fun k : ℕ => (T : ℝ) ^ (1 - η) / 8 ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖
  have hTε : (T : ℝ) * ε = (T : ℝ) ^ (1 - η) := by
    rw [hεdef, show (1 : ℝ) - η = 1 + -η by ring, Real.rpow_add hT0, Real.rpow_one]
  have hK : (G.filter fun w => kw w < 2 ^ T - 1).card ≤ K.card := by
    apply Finset.card_le_card_of_injOn kw
    · intro w hw
      simp only [coe_filter, Set.mem_setOf_eq, G, mem_filter, mem_univ, true_and] at hw
      simp only [coe_filter, K, mem_range, Set.mem_setOf_eq]
      refine ⟨hw.2, ?_⟩
      rw [← hTε]; exact hw.1.2
    · intro a _ b _ h; exact kw_injective T h
  have hrest : (G.filter fun w => ¬ kw w < 2 ^ T - 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    have h1 := kw_lt a; have h2 := kw_lt b
    apply kw_injective T
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun w => kw w < 2 ^ T - 1)
  have hGK : (G.card : ℝ) ≤ K.card + 1 := by
    have : G.card ≤ K.card + 1 := by omega
    exact_mod_cast this
  -- final arithmetic
  have hfin : 2 ^ T * Real.exp (-(14 * x)) + 1 ≤ Real.exp (T * Real.log 2 - 13 * x) := by
    have e1 : (2 : ℝ) ^ T * Real.exp (-(14 * x)) = Real.exp (T * Real.log 2 - 14 * x) := by
      rw [show (T : ℝ) * Real.log 2 - 14 * x = T * Real.log 2 + -(14 * x) by ring, Real.exp_add,
        show (T : ℝ) * Real.log 2 = Real.log (2 ^ T) by rw [Real.log_pow], Real.exp_log (by positivity)]
    rw [e1]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hTx : (14 / Real.log 2 + 1) * x ≤ T := by
      have : (T : ℝ) = (T : ℝ) ^ (2 * η) * x := by
        rw [hxdef, ← Real.rpow_add hT0]; simp
      rw [this]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hA : Real.log 2 ≤ T * Real.log 2 - 13 * x := by
      have : (14 / Real.log 2 + 1) * x * Real.log 2 ≤ T * Real.log 2 := mul_le_mul_of_nonneg_right hTx hl2.le
      have e2 : (14 / Real.log 2 + 1) * x * Real.log 2 = 14 * x + x * Real.log 2 := by field_simp
      have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith
    have hB : 2 ≤ Real.exp (T * Real.log 2 - 13 * x) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hA
    have hC : Real.exp (-x) ≤ 1 / 2 := by
      calc Real.exp (-x) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by
            have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
            linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have e3 : Real.exp (T * Real.log 2 - 14 * x) = Real.exp (T * Real.log 2 - 13 * x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    rw [e3]
    have hE0 := Real.exp_pos (T * Real.log 2 - 13 * x)
    have hm : Real.exp (T * Real.log 2 - 13 * x) * Real.exp (-x) ≤
        Real.exp (T * Real.log 2 - 13 * x) * (1 / 2) := mul_le_mul_of_nonneg_left hC hE0.le
    linarith
  linarith

end Erdos10.E2.Bernoulli
