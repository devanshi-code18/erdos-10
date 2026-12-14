import E5.Dirich

/-!
# Theorem 6.14 (A‴): Gallagher on one cluster, and the integrated mean square
-/

namespace E5

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral

/-- **One cluster.** For grid points `h/N` within `1/(qQ)` of `a/q` (`a ≥ 0`):
`Σ_h |f(h/N − a/q)|² ≤ N ∫_J |f|² + ∫_J 2|f||f'|`, `J = [−1/(qQ) − 1/N, 2/(qQ) + 3/N]`. -/
theorem cluster_gallagher (S : Finset ℕ) (α : ℕ → ℂ) (N q Q a : ℕ) (hN : 0 < N) (hq : 0 < q) (hQ : 0 < Q)
    (H : Finset ℕ) (hH : ∀ h ∈ H, |(h : ℝ) / N - a / q| ≤ 1 / ((q : ℝ) * Q)) :
    ∑ h ∈ H, ‖trig S α ((h : ℝ) / N - a / q)‖ ^ 2 ≤
      N * (∫ t in (-(1 / ((q : ℝ) * Q)) - 1 / N)..(2 / ((q : ℝ) * Q) + 3 / N), ‖trig S α t‖ ^ 2) +
      ∫ t in (-(1 / ((q : ℝ) * Q)) - 1 / N)..(2 / ((q : ℝ) * Q) + 3 / N),
        2 * (‖trig S α t‖ * ‖trigD S α t‖) := by
  set g : ℝ → ℝ := fun t => ‖trig S α t‖ ^ 2
  set g' : ℝ → ℝ := fun t => 2 * inner ℝ (trig S α t) (trigD S α t)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => hasDerivAt_normSq_trig S α t
  have hg'c : Continuous g' := continuous_deriv_normSq S α
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set y : ℝ := N * ((a : ℝ) / q - 1 / (q * Q))
  set h₁ : ℕ := ⌈y⌉₊
  set M : ℕ := ⌊2 * N / ((q : ℝ) * Q)⌋₊ + 2
  set s₀ : ℝ := -((a : ℝ) / q)
  set δ : ℝ := 1 / N
  have hrange : ∀ h ∈ H, h₁ ≤ h ∧ h < h₁ + M := by
    intro h hh
    have hb := hH h hh
    rw [abs_le] at hb
    constructor
    · apply Nat.ceil_le.2
      simp only [y]
      have : (a : ℝ) / q - 1 / (q * Q) ≤ (h : ℝ) / N := by linarith [hb.1]
      calc (N : ℝ) * ((a : ℝ) / q - 1 / (q * Q)) ≤ N * ((h : ℝ) / N) := mul_le_mul_of_nonneg_left this hN'.le
        _ = h := by field_simp
    · have h1 : y ≤ h₁ := Nat.le_ceil y
      have h2 : 2 * N / ((q : ℝ) * Q) < (⌊2 * N / ((q : ℝ) * Q)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (h : ℝ) ≤ N * ((a : ℝ) / q + 1 / (q * Q)) := by
        have : (h : ℝ) / N ≤ (a : ℝ) / q + 1 / (q * Q) := by linarith [hb.2]
        calc (h : ℝ) = N * ((h : ℝ) / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hN'.le
      have : (h : ℝ) < (h₁ : ℝ) + M := by
        simp only [M]; push_cast
        have e : (N : ℝ) * ((a : ℝ) / q + 1 / (q * Q)) = y + 2 * N / ((q : ℝ) * Q) := by
          simp only [y]; field_simp; ring
        linarith
      exact_mod_cast this
  have hG := gallagher_grid g g' hg hg'c (fun t => sq_nonneg _) s₀ δ (by positivity) H h₁ M hrange
  have e1 : ∀ h ∈ H, g (s₀ + h * δ) = ‖trig S α ((h : ℝ) / N - a / q)‖ ^ 2 := by
    intro h _; simp only [g, s₀, δ]; congr 3; ring
  rw [sum_congr rfl e1] at hG
  refine hG.trans ?_
  -- enlarge the interval
  set lo := -(1 / ((q : ℝ) * Q)) - 1 / N
  set hi := 2 / ((q : ℝ) * Q) + 3 / N
  have hlo : lo ≤ s₀ + h₁ * δ := by
    have : y ≤ h₁ := Nat.le_ceil y
    have hh0 : (0 : ℝ) ≤ h₁ := Nat.cast_nonneg _
    simp only [lo, s₀, δ]
    have : (a : ℝ) / q - 1 / (q * Q) ≤ (h₁ : ℝ) / N := by
      rw [le_div_iff₀ hN']; simp only [y] at this; linarith
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [mul_one_div]; linarith
  have hI : s₀ + h₁ * δ ≤ s₀ + (h₁ + M) * δ := by
    have : (0 : ℝ) ≤ M * δ := by positivity
    nlinarith
  have hhi : s₀ + (h₁ + M) * δ ≤ hi := by
    have ha0 : (0 : ℝ) ≤ (a : ℝ) / q := by positivity
    have hc : (h₁ : ℝ) ≤ max y 0 + 1 := by
      rcases le_or_gt y 0 with hy | hy
      · have : h₁ = 0 := by simp only [h₁]; exact Nat.ceil_eq_zero.2 hy
        rw [this, Nat.cast_zero]; linarith [le_max_right y 0]
      · have := Nat.ceil_lt_add_one hy.le
        have : y ≤ max y 0 := le_max_left _ _
        linarith
    have hM : (M : ℝ) ≤ 2 * N / ((q : ℝ) * Q) + 2 := by
      simp only [M]; push_cast
      have := Nat.floor_le (show 0 ≤ 2 * (N : ℝ) / ((q : ℝ) * Q) by positivity)
      linarith
    simp only [hi, s₀, δ]
    have hmax : max y 0 / N ≤ (a : ℝ) / q := by
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy, zero_div]; exact ha0
      · rw [max_eq_left hy]
        have e : y / N = (a : ℝ) / q - 1 / (q * Q) := by simp only [y]; field_simp
        rw [e]; linarith [show (0 : ℝ) < 1 / (q * Q) by positivity]
    have : ((h₁ : ℝ) + M) * (1 / N) ≤ (max y 0 + 1 + 2 * N / ((q : ℝ) * Q) + 2) / N := by
      rw [mul_one_div]; apply div_le_div_of_nonneg_right _ hN'.le; linarith
    have e : (max y 0 + 1 + 2 * N / ((q : ℝ) * Q) + 2) / N = max y 0 / N + 2 / ((q : ℝ) * Q) + 3 / N := by
      field_simp; ring
    linarith
  have habs : ∀ t, |g' t| ≤ 2 * (‖trig S α t‖ * ‖trigD S α t‖) := fun t => abs_deriv_normSq_le S α t
  have hc2 : Continuous (fun t => 2 * (‖trig S α t‖ * ‖trigD S α t‖)) :=
    continuous_const.mul ((continuous_trig S α).norm.mul (continuous_trigD S α).norm)
  apply add_le_add
  · have hδN : 1 / δ = (N : ℝ) := by simp only [δ]; field_simp
    rw [hδN]
    apply mul_le_mul_of_nonneg_left _ hN'.le
    exact integral_mono_interval hlo hI hhi (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (hgc.intervalIntegrable _ _)
  · calc ∫ t in (s₀ + h₁ * δ)..(s₀ + (h₁ + M) * δ), |g' t|
        ≤ ∫ t in (s₀ + h₁ * δ)..(s₀ + (h₁ + M) * δ), 2 * (‖trig S α t‖ * ‖trigD S α t‖) :=
          integral_mono_on hI ((continuous_abs.comp hg'c).intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
            (fun t _ => habs t)
      _ ≤ _ := integral_mono_interval hlo hI hhi
          (Filter.Eventually.of_forall fun t => by positivity) (hc2.intervalIntegrable _ _)

end E5

namespace E5

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral

/-- `M̃` with `|β|` replaced by a bound `B` -/
noncomputable def MtB (C : ℝ) (x q : ℕ) (B : ℝ) : ℝ :=
  (|C| + 2) * √x * √(1 + B * x) * (1 + Real.log (q * x)) ^ 2

lemma Mt_le_MtB (C : ℝ) (x q : ℕ) (β B : ℝ) (hβ : |β| ≤ B) : Mt C x q β ≤ MtB C x q B := by
  unfold Mt MtB
  have h1 : √(1 + |β| * x) ≤ √(1 + B * x) := Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)])
  have h2 : 0 ≤ (|C| + 2) * √(x : ℝ) := by positivity
  have h3 : 0 ≤ (1 + Real.log (q * x)) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3

lemma integral_le_const (F : ℝ → ℝ) (hF : Continuous F) (lo hi K : ℝ) (hlh : lo ≤ hi)
    (hK : ∀ t ∈ Set.Icc lo hi, F t ≤ K) : ∫ t in lo..hi, F t ≤ (hi - lo) * K := by
  have := integral_mono_on hlh (hF.intervalIntegrable lo hi) (continuous_const.intervalIntegrable (μ := volume) lo hi) hK
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

/-- **All clusters with a given denominator `q`.** -/
theorem q_level (C : ℝ) (hC : TiltGBoundRestricted C) (L Q q : ℕ) [NeZero q] (hQ : 0 < Q)
    (hx : 2 ≤ 2 ^ L - 1) (hqx : (q : ℝ) ≤ √((2 ^ L - 1 : ℕ) : ℝ))
    (hBx : (2 / ((q : ℝ) * Q) + 3 / (2 ^ L : ℕ)) * √((2 ^ L - 1 : ℕ) : ℝ) ≤ 16)
    (H : ℕ → Finset ℕ) (hH : ∀ a ∈ Aq q, ∀ h ∈ H a, |(h : ℝ) / (2 ^ L : ℕ) - a / q| ≤ 1 / ((q : ℝ) * Q)) :
    ∑ a ∈ Aq q, ∑ h ∈ H a, ‖trig (Icc 1 (2 ^ L - 1)) (αc q a) ((h : ℝ) / (2 ^ L : ℕ) - a / q)‖ ^ 2 ≤
      (3 / ((q : ℝ) * Q) + 4 / (2 ^ L : ℕ)) * (8 * q * MtB C (2 ^ L - 1) q (2 / ((q : ℝ) * Q) + 3 / (2 ^ L : ℕ)) ^ 2) *
        ((2 ^ L : ℕ) + 8 * π * ((2 ^ L - 1 : ℕ) : ℝ)) := by
  set N : ℕ := 2 ^ L
  set x : ℕ := 2 ^ L - 1
  set S := Icc 1 x
  have hN : 0 < N := by positivity
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set lo := -(1 / ((q : ℝ) * Q)) - 1 / N
  set hi := 2 / ((q : ℝ) * Q) + 3 / N
  set B := 2 / ((q : ℝ) * Q) + 3 / N
  set MB := MtB C x q B
  have hlh : lo ≤ hi := by
    simp only [lo, hi]; have : (0 : ℝ) < 1 / ((q : ℝ) * Q) := by positivity
    have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have : 2 / ((q : ℝ) * Q) = 2 * (1 / ((q : ℝ) * Q)) := by ring
    have : 3 / (N : ℝ) = 3 * (1 / (N : ℝ)) := by ring
    linarith
  have hlen : hi - lo = 3 / ((q : ℝ) * Q) + 4 / N := by simp only [hi, lo]; ring
  have hB : ∀ t ∈ Set.Icc lo hi, |t| ≤ B := by
    intro t ht
    rw [abs_le]; constructor
    · have : (0 : ℝ) < 1 / ((q : ℝ) * Q) := by positivity
      have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      have : 2 / ((q : ℝ) * Q) = 2 * (1 / ((q : ℝ) * Q)) := by ring
      have : 3 / (N : ℝ) = 3 * (1 / (N : ℝ)) := by ring
      simp only [lo] at ht; linarith [ht.1]
    · exact ht.2
  have hBt : ∀ t ∈ Set.Icc lo hi, |t| * √(x : ℝ) ≤ 16 := fun t ht =>
    (mul_le_mul_of_nonneg_right (hB t ht) (Real.sqrt_nonneg _)).trans hBx
  have hMB0 : 0 ≤ MB := by unfold MB MtB; have : 0 ≤ 1 + B * x := by positivity
                           positivity
  -- per-cluster Gallagher
  have hcl : ∀ a ∈ Aq q, ∑ h ∈ H a, ‖trig S (αc q a) ((h : ℝ) / N - a / q)‖ ^ 2 ≤
      N * (∫ t in lo..hi, ‖trig S (αc q a) t‖ ^ 2) + ∫ t in lo..hi, 2 * (‖trig S (αc q a) t‖ * ‖trigD S (αc q a) t‖) :=
    fun a ha => cluster_gallagher S (αc q a) N q Q a hN hq hQ (H a) (hH a ha)
  refine (sum_le_sum hcl).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_finsetSum]
  rotate_left
  · intro a _; exact (continuous_const.mul ((continuous_trig _ _).norm.mul (continuous_trigD _ _).norm)).intervalIntegrable _ _
  · intro a _; exact ((continuous_trig _ _).norm.pow 2).intervalIntegrable _ _
  -- pointwise bounds of the integrands
  have hpt1 : ∀ t ∈ Set.Icc lo hi, ∑ a ∈ Aq q, ‖trig S (αc q a) t‖ ^ 2 ≤ 8 * q * MB ^ 2 := by
    intro t ht
    refine (meansq_fA C hC x q hx hqx t (hBt t ht)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (Mt_nonneg _ _ _ _) (Mt_le_MtB C x q t B (hB t ht)) 2
  have hpt2 : ∀ t ∈ Set.Icc lo hi, ∑ a ∈ Aq q, 2 * (‖trig S (αc q a) t‖ * ‖trigD S (αc q a) t‖) ≤
      8 * q * MB ^ 2 * (8 * π * x) := by
    intro t ht
    have h1 := (meansq_fA C hC x q hx hqx t (hBt t ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Mt_nonneg _ _ _ _) (Mt_le_MtB C x q t B (hB t ht)) 2) (by positivity))
    have h2 := (meansq_fD C hC x q hx hqx t (hBt t ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := Mt_nonneg C x q t; positivity)
        (mul_le_mul_of_nonneg_left (Mt_le_MtB C x q t B (hB t ht)) (by positivity)) 2) (by positivity))
    rw [← mul_sum]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Aq q) (fun a => ‖trig S (αc q a) t‖) (fun a => ‖trigD S (αc q a) t‖)
    have hs1 : √(∑ a ∈ Aq q, ‖trig S (αc q a) t‖ ^ 2) ≤ √(8 * q * MB ^ 2) := Real.sqrt_le_sqrt h1
    have hs2 : √(∑ a ∈ Aq q, ‖trigD S (αc q a) t‖ ^ 2) ≤ √(8 * q * (4 * π * x * MB) ^ 2) := Real.sqrt_le_sqrt h2
    have e1 : √(8 * q * MB ^ 2) * √(8 * q * (4 * π * x * MB) ^ 2) = 8 * q * MB ^ 2 * (4 * π * x) := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show 8 * (q : ℝ) * MB ^ 2 * (8 * q * (4 * π * x * MB) ^ 2) = (8 * q * MB ^ 2 * (4 * π * x)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    calc 2 * ∑ a ∈ Aq q, ‖trig S (αc q a) t‖ * ‖trigD S (αc q a) t‖
        ≤ 2 * (√(∑ a ∈ Aq q, ‖trig S (αc q a) t‖ ^ 2) * √(∑ a ∈ Aq q, ‖trigD S (αc q a) t‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * (√(8 * q * MB ^ 2) * √(8 * q * (4 * π * x * MB) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 8 * q * MB ^ 2 * (8 * π * x) := by rw [e1]; ring
  have hi1 := integral_le_const (fun t => ∑ a ∈ Aq q, ‖trig S (αc q a) t‖ ^ 2)
    (continuous_finsetSum _ fun a _ => (continuous_trig _ _).norm.pow 2) lo hi _ hlh hpt1
  have hi2 := integral_le_const (fun t => ∑ a ∈ Aq q, 2 * (‖trig S (αc q a) t‖ * ‖trigD S (αc q a) t‖))
    (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((continuous_trig _ _).norm.mul (continuous_trigD _ _).norm)) lo hi _ hlh hpt2
  rw [hlen] at hi1 hi2
  calc (N : ℝ) * (∫ t in lo..hi, ∑ a ∈ Aq q, ‖trig S (αc q a) t‖ ^ 2) +
        ∫ t in lo..hi, ∑ a ∈ Aq q, 2 * (‖trig S (αc q a) t‖ * ‖trigD S (αc q a) t‖)
      ≤ N * ((3 / ((q : ℝ) * Q) + 4 / N) * (8 * q * MB ^ 2)) +
        (3 / ((q : ℝ) * Q) + 4 / N) * (8 * q * MB ^ 2 * (8 * π * x)) :=
        add_le_add (mul_le_mul_of_nonneg_left hi1 hN'.le) hi2
    _ = _ := by ring

end E5
