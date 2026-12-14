import E5.Terms

/-!
# Theorem 6.14 (A‴): the sum `Σ_h |ŵ(h/N)| |S − S_Q|(h/N)` split into three terms
-/

namespace E5

open Real Finset ArithmeticFunction

namespace Grid

variable (G : Grid)

/-- the constant part of the pointwise bound -/
noncomputable def KB (Am : ℕ) : ℝ :=
  ((G.L : ℝ) + 1) ^ 3 + 1 + (3 * √(2 * 2 ^ Am) * G.QD + (8 * Am + 6) * 4 ^ Am)

lemma theta_eq (h : ℕ) : G.θ h = (h : ℝ) / 2 ^ G.L := by unfold θ; push_cast; rfl

/-- **Pointwise bound at every grid point.** -/
theorem delta_pt (Am : ℕ) (hAm : 2 * 2 ^ Am ≤ G.QD) (h : ℕ) (hh : h < G.N) :
    ‖SL G.L ((h : ℝ) / 2 ^ G.L) - SQ G.L (2 ^ Am) ((h : ℝ) / 2 ^ G.L)‖ ≤ ‖G.E h‖ + G.KB Am + G.Vt Am h := by
  have hq := G.dq_spec h
  haveI : NeZero (G.dq h) := ⟨by omega⟩
  have hqL : G.dq h < 2 ^ G.L := by
    have : G.QD < 2 ^ G.L := by
      unfold QD; exact Nat.pow_lt_pow_right (by norm_num) (by have := G.hLD2; omega)
    omega
  have hd := delta_bound G.L Am G.LD hAm (G.dq h) (G.da h) (G.da_spec h).1 hqL (G.θ h)
    (by have := (G.da_spec h).2; unfold β at this; unfold QD at this; exact this)
  rw [← G.theta_eq]
  refine hd.trans ?_
  have hq0 : (G.dq h : ℝ) ≤ G.QD := by exact_mod_cast hq.2
  have h3 : 3 * √(2 * 2 ^ Am) * (G.dq h : ℝ) ≤ 3 * √(2 * 2 ^ Am) * G.QD :=
    mul_le_mul_of_nonneg_left hq0 (by positivity)
  unfold KB E Vt β
  have hx : (2 ^ G.L - 1 : ℕ) = G.x := rfl
  rw [hx]
  linarith

/-- **The three terms.** -/
theorem delta_sum (Am : ℕ) (hAm : 2 * 2 ^ Am ≤ G.QD) (q : ℝ) :
    ∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ *
        ‖SL G.L ((h : ℝ) / 2 ^ G.L) - SQ G.L (2 ^ Am) ((h : ℝ) / 2 ^ G.L)‖ ≤
      ∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ * ‖G.E h‖ +
      G.KB Am * ∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ +
      ∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ * G.Vt Am h := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro h hh
  have := G.delta_pt Am hAm h (mem_range.1 hh)
  have h0 := norm_nonneg (what q G.L (h / 2 ^ G.L))
  calc ‖what q G.L (h / 2 ^ G.L)‖ * ‖SL G.L ((h : ℝ) / 2 ^ G.L) - SQ G.L (2 ^ Am) ((h : ℝ) / 2 ^ G.L)‖
      ≤ ‖what q G.L (h / 2 ^ G.L)‖ * (‖G.E h‖ + G.KB Am + G.Vt Am h) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- **Term A, cubed.** -/
theorem termA_cube (C : ℝ) (hC : TiltGBoundRestricted C) (q : ℝ) :
    (∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ * ‖G.E h‖) ^ 3 ≤
      (Bsum q (3 / 2) G.L 0) ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)))) := by
  have hh := holder3 (range (2 ^ G.L)) (fun h => ‖what q G.L (h / 2 ^ G.L)‖) (fun h => ‖G.E h‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  rw [step0_p] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  set S := √((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4)
  have hS : ∀ h ∈ range (2 ^ G.L), ‖G.E h‖ ≤ S := by
    intro h hh
    exact Real.le_sqrt_of_sq_le (G.supE2 C hC h (mem_range.1 hh))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  calc ∑ h ∈ range (2 ^ G.L), ‖G.E h‖ ^ 3 ≤ ∑ h ∈ range (2 ^ G.L), S * ‖G.E h‖ ^ 2 := by
        apply sum_le_sum; intro h hh
        have := hS h hh
        have h0 := norm_nonneg (G.E h)
        calc ‖G.E h‖ ^ 3 = ‖G.E h‖ * ‖G.E h‖ ^ 2 := by ring
          _ ≤ S * ‖G.E h‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = S * ∑ h ∈ range (2 ^ G.L), ‖G.E h‖ ^ 2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.sumE2 C hC) hS0

/-- **Term C, cubed.** -/
theorem termC_cube (Am : ℕ) (c : ℝ) (hc : 0 < c)
    (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - (1 / 100 : ℝ)) ≤ Nat.totient n) (q : ℝ) :
    (∑ h ∈ range (2 ^ G.L), ‖what q G.L (h / 2 ^ G.L)‖ * G.Vt Am h) ^ 3 ≤
      (Bsum q (3 / 2) G.L 0) ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L)) := by
  have hh := holder3 (range (2 ^ G.L)) (fun h => ‖what q G.L (h / 2 ^ G.L)‖) (fun h => G.Vt Am h)
    (fun _ _ => norm_nonneg _) (fun h _ => G.Vt_nonneg Am h)
  rw [step0_p] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (G.sum_Vt_cubes Am c hc hφ) (sq_nonneg _))

end Grid

end E5
