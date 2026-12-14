import E7.MaskIn5

/-!
# E7 / masked primes, inputs clause (6): the tests at scale `x` and Borel–Cantelli

At scale `x` (parameter `ε`): `2x^4` additive tests (real and imaginary parts at the grid `j/x^4`) and
`≤ x²(x+1)` progression tests, each with threshold `x^{5/32+ε} √M` (`M = x+1`, resp. `x/q+1`);
`bad_le`: `P(some test fails) ≤ 1/(x+1)²` eventually; `ae_good`: almost surely all tests pass for all
large `x`, for every `ε = 1/(n+1)` simultaneously.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- the primes up to `y` -/
def Pr (y : ℕ) : Finset ℕ := (Icc 1 y).filter Nat.Prime

/-- the primes up to `y` in the class of `a` mod `q` -/
def PrAP (q a y : ℕ) : Finset ℕ := (Pr y).filter (fun p => p % q = a % q)

lemma mem_Pr {y p : ℕ} (h : p ∈ Pr y) : 1 ≤ p ∧ p ≤ y ∧ p.Prime := by
  unfold Pr at h; rw [mem_filter, mem_Icc] at h; exact ⟨h.1.1, h.1.2, h.2⟩

lemma card_Pr_le (y : ℕ) : ((Pr y).card : ℝ) ≤ y + 1 := by
  have : (Pr y).card ≤ y := (card_filter_le _ _).trans (by simp)
  have : ((Pr y).card : ℝ) ≤ y := by exact_mod_cast this
  linarith

lemma card_PrAP_le (q a y : ℕ) (hq : 1 ≤ q) : ((PrAP q a y).card : ℝ) ≤ (y : ℝ) / q + 1 := by
  have h : (PrAP q a y).card ≤ y / q + 1 := by
    calc (PrAP q a y).card ≤ (range (y / q + 1)).card := by
          apply card_le_card_of_injOn (fun p => p / q)
          · intro p hp
            rw [mem_coe] at hp; unfold PrAP at hp; rw [mem_filter] at hp
            rw [mem_coe, mem_range]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Pr hp.1).2.1)
          · intro p hp p' hp' h
            rw [mem_coe] at hp hp'; unfold PrAP at hp hp'; rw [mem_filter] at hp hp'
            have e1 := Nat.div_add_mod p q
            have e2 := Nat.div_add_mod p' q
            have h' : p / q = p' / q := h
            rw [h', hp.2, ← hp'.2] at e1
            omega
      _ = y / q + 1 := card_range _
  have : (((y / q : ℕ) : ℝ)) ≤ (y : ℝ) / q := Nat.cast_div_le
  have : ((PrAP q a y).card : ℝ) ≤ ((y / q : ℕ) : ℝ) + 1 := by exact_mod_cast h
  linarith

/-- the threshold -/
noncomputable def thr (ε : ℝ) (x : ℕ) (M : ℝ) : ℝ := (x : ℝ) ^ ((5 : ℝ) / 32 + ε) * Real.sqrt M

/-- a failing test -/
def testBad (w ε : ℝ) (x : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) : Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  {ω | thr ε x M ≤ |∑ p ∈ S, a p * (bw w ω p - 1)|}

/-- **one test** fails with probability `≤ 2 e^{−x^ε}`, eventually and uniformly -/
theorem test_prob (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ (S : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), (∀ p ∈ S, p ≤ x ∧ p.Prime) →
      (∀ p ∈ S, |a p| ≤ Real.log x + 1) → 1 ≤ M → (S.card : ℝ) ≤ M →
        Pm w (testBad w ε x S a M) ≤ 2 * ENNReal.ofReal (Real.exp (-(x : ℝ) ^ ε)) := by
  filter_upwards [ratio_bound ε hε, eventually_ge_atTop 1] with x hrat hx1 S a M hS ha hM hSM
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hA0 : 0 ≤ Real.log x + 1 := by have := Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx1); linarith
  have hs : 0 < thr ε x M := by
    unfold thr
    have h1 := Real.rpow_pos_of_pos hx0 ((5 : ℝ) / 32 + ε)
    have h2 := Real.sqrt_pos.mpr (show 0 < M by linarith)
    positivity
  refine (conc_Pm hMc w hw0.le x S hS a (Real.log x + 1) hA0 ha (thr ε x M) hs).trans ?_
  gcongr
  -- `−2s²/V_S ≤ −x^ε`
  have hr := hrat M hM
  have hVS : Vx w x S (Real.log x + 1) ≤
      2 * ((Real.log x + 1) ^ 2 * Real.exp 1 * BX x ^ 2 * (Nat.log 2 x + 1) * M) + 2 := by
    unfold Vx
    have hB : 0 ≤ BX x ^ 2 := sq_nonneg _
    have he : Real.exp w ≤ Real.exp 1 := Real.exp_le_exp.mpr hw1
    have hl : (0 : ℝ) ≤ Nat.log 2 x + 1 := by positivity
    have h1 : (Real.log x + 1) ^ 2 * Real.exp w * BX x ^ 2 * (Nat.log 2 x + 1) * S.card ≤
        (Real.log x + 1) ^ 2 * Real.exp 1 * BX x ^ 2 * (Nat.log 2 x + 1) * M := by gcongr
    linarith
  have hVpos := Vx_pos w x S (Real.log x + 1)
  have hs2 : 0 ≤ 2 * thr ε x M ^ 2 := by positivity
  have h2 : 2 * thr ε x M ^ 2 / (2 * ((Real.log x + 1) ^ 2 * Real.exp 1 * BX x ^ 2 * (Nat.log 2 x + 1) * M) + 2) ≤
      2 * thr ε x M ^ 2 / Vx w x S (Real.log x + 1) := div_le_div_of_nonneg_left hs2 hVpos hVS
  unfold thr at h2
  rw [neg_mul, neg_div, neg_le_neg_iff]
  unfold thr
  linarith

/-- the additive test at grid point `j` (real part if `b`, imaginary part otherwise) -/
noncomputable def coefA (x j : ℕ) (re : Bool) (p : ℕ) : ℝ :=
  Real.log p * (if re then Real.cos (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p))
    else Real.sin (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p)))

/-- the bad event at scale `x` -/
noncomputable def badX (w ε : ℝ) (x : ℕ) : Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  (⋃ j ∈ range (x ^ 4), (testBad w ε x (Pr x) (coefA x j true) (x + 1) ∪
      testBad w ε x (Pr x) (coefA x j false) (x + 1))) ∪
  (⋃ q ∈ Icc 1 x, ⋃ a ∈ range q, ⋃ y ∈ range (x + 1),
      testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1))

lemma coefA_le (x j : ℕ) (re : Bool) (p : ℕ) (hp : 1 ≤ p) (hpx : p ≤ x) : |coefA x j re p| ≤ Real.log x + 1 := by
  unfold coefA
  have hl0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have hl : Real.log p ≤ Real.log x := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpx)
  rw [abs_mul, abs_of_nonneg hl0]
  have : |(if re then Real.cos (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p))
      else Real.sin (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p)))| ≤ 1 := by
    split_ifs
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  nlinarith [abs_nonneg (if re then Real.cos (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p))
      else Real.sin (2 * Real.pi * ((j : ℝ) / (x : ℝ) ^ 4 * p)))]

/-- **the union bound** -/
theorem badX_le (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, Pm w (badX w ε x) ≤ ENNReal.ofReal (1 / ((x : ℝ) + 1) ^ 2) := by
  filter_upwards [test_prob hMc w hw0 hw1 ε hε, exp_small ε hε, eventually_ge_atTop 1] with x ht hexp hx1
  set E := ENNReal.ofReal (Real.exp (-(x : ℝ) ^ ε))
  have hPrS : ∀ p ∈ Pr x, p ≤ x ∧ p.Prime := fun p hp => ⟨(mem_Pr hp).2.1, (mem_Pr hp).2.2⟩
  have hM1 : (1 : ℝ) ≤ x + 1 := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  have hA : ∀ j re, Pm w (testBad w ε x (Pr x) (coefA x j re) (x + 1)) ≤ 2 * E := fun j re =>
    ht (Pr x) _ _ hPrS (fun p hp => coefA_le x j re p (mem_Pr hp).1 (mem_Pr hp).2.1) hM1 (card_Pr_le x)
  have hB : ∀ q ∈ Icc 1 x, ∀ a y, y ≤ x →
      Pm w (testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1)) ≤ 2 * E := by
    intro q hq a y hy
    rw [mem_Icc] at hq
    have hS : ∀ p ∈ PrAP q a y, p ≤ x ∧ p.Prime := by
      intro p hp; unfold PrAP at hp; rw [mem_filter] at hp
      exact ⟨(mem_Pr hp.1).2.1.trans hy, (mem_Pr hp.1).2.2⟩
    have ha : ∀ p ∈ PrAP q a y, |Real.log p| ≤ Real.log x + 1 := by
      intro p hp
      have := hS p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast this.2.one_lt.le
      rw [abs_of_nonneg (Real.log_nonneg hp1)]
      have := Real.log_le_log (by linarith) (show (p : ℝ) ≤ x by exact_mod_cast this.1); linarith
    have hM : (1 : ℝ) ≤ (x : ℝ) / q + 1 := by
      have : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
      linarith
    have hSM : ((PrAP q a y).card : ℝ) ≤ (x : ℝ) / q + 1 := by
      refine (card_PrAP_le q a y hq.1).trans ?_
      have : (y : ℝ) / q ≤ (x : ℝ) / q := div_le_div_of_nonneg_right (by exact_mod_cast hy) (by positivity)
      linarith
    exact ht _ _ _ hS ha hM hSM
  unfold badX
  refine (measure_union_le _ _).trans ?_
  have h1 : Pm w (⋃ j ∈ range (x ^ 4), (testBad w ε x (Pr x) (coefA x j true) (x + 1) ∪
      testBad w ε x (Pr x) (coefA x j false) (x + 1))) ≤ (x ^ 4 : ℕ) * (4 * E) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ range (x ^ 4), Pm w (testBad w ε x (Pr x) (coefA x j true) (x + 1) ∪
          testBad w ε x (Pr x) (coefA x j false) (x + 1)) ≤ ∑ _j ∈ range (x ^ 4), 4 * E := by
          apply sum_le_sum; intro j _
          refine (measure_union_le _ _).trans ?_
          calc _ ≤ 2 * E + 2 * E := add_le_add (hA j true) (hA j false)
            _ = 4 * E := by ring
      _ = (x ^ 4 : ℕ) * (4 * E) := by rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : Pm w (⋃ q ∈ Icc 1 x, ⋃ a ∈ range q, ⋃ y ∈ range (x + 1),
      testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1)) ≤ (x * (x * (x + 1)) : ℕ) * (2 * E) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ q ∈ Icc 1 x, Pm w (⋃ a ∈ range q, ⋃ y ∈ range (x + 1),
          testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1))
        ≤ ∑ _q ∈ Icc 1 x, ((x * (x + 1) : ℕ) : ℝ≥0∞) * (2 * E) := by
          apply sum_le_sum; intro q hq
          refine (measure_biUnion_finset_le _ _).trans ?_
          calc ∑ a ∈ range q, Pm w (⋃ y ∈ range (x + 1),
                testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1))
              ≤ ∑ _a ∈ range q, ((x + 1 : ℕ) : ℝ≥0∞) * (2 * E) := by
                apply sum_le_sum; intro a _
                refine (measure_biUnion_finset_le _ _).trans ?_
                calc ∑ y ∈ range (x + 1), Pm w (testBad w ε x (PrAP q a y) (fun p => Real.log p) ((x : ℝ) / q + 1))
                    ≤ ∑ _y ∈ range (x + 1), 2 * E := by
                      apply sum_le_sum; intro y hy
                      exact hB q hq a y (by rw [mem_range] at hy; omega)
                  _ = ((x + 1 : ℕ) : ℝ≥0∞) * (2 * E) := by rw [sum_const, card_range, nsmul_eq_mul]
            _ = (q : ℝ≥0∞) * (((x + 1 : ℕ) : ℝ≥0∞) * (2 * E)) := by rw [sum_const, card_range, nsmul_eq_mul]
            _ ≤ ((x * (x + 1) : ℕ) : ℝ≥0∞) * (2 * E) := by
                rw [← mul_assoc]; gcongr
                rw [mem_Icc] at hq; push_cast; gcongr; exact_mod_cast hq.2
      _ = (x : ℝ≥0∞) * (((x * (x + 1) : ℕ) : ℝ≥0∞) * (2 * E)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = (x * (x * (x + 1)) : ℕ) * (2 * E) := by push_cast; ring
  refine (add_le_add h1 h2).trans ?_
  -- numerics
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hEr : E = ENNReal.ofReal (Real.exp (-(x : ℝ) ^ ε)) := rfl
  have hcount : ((x ^ 4 : ℕ) : ℝ) * 4 + ((x * (x * (x + 1)) : ℕ) : ℝ) * 2 ≤ 8 * ((x : ℝ) + 1) ^ 6 := by
    push_cast
    have : (1 : ℝ) ≤ x + 1 := by linarith
    nlinarith [pow_le_pow_left₀ hx0 (show (x : ℝ) ≤ x + 1 by linarith) 4,
      pow_le_pow_right₀ this (show 4 ≤ 6 by norm_num), pow_le_pow_right₀ this (show 3 ≤ 6 by norm_num),
      pow_le_pow_left₀ hx0 (show (x : ℝ) ≤ x + 1 by linarith) 3]
  calc ((x ^ 4 : ℕ) : ℝ≥0∞) * (4 * E) + ((x * (x * (x + 1)) : ℕ) : ℝ≥0∞) * (2 * E)
      = ENNReal.ofReal ((((x ^ 4 : ℕ) : ℝ) * 4 + ((x * (x * (x + 1)) : ℕ) : ℝ) * 2) * Real.exp (-(x : ℝ) ^ ε)) := by
        rw [hEr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_natCast]
        rw [show ENNReal.ofReal 4 = 4 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num]
        ring
    _ ≤ ENNReal.ofReal (8 * ((x : ℝ) + 1) ^ 6 * Real.exp (-(x : ℝ) ^ ε)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (1 / ((x : ℝ) + 1) ^ 2) := ENNReal.ofReal_le_ofReal hexp

/-- **Borel–Cantelli**: almost surely, for every `ε = 1/(n+1)`, all tests pass for all large `x` -/
theorem ae_good (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    ∀ᵐ ω ∂(Pm w), ∀ n : ℕ, ∀ᶠ x : ℕ in atTop, ω ∉ badX w (1 / (n + 1 : ℝ)) x := by
  rw [ae_all_iff]
  intro n
  have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (badX_le hMc w hw0 hw1 _ hε)
  have hsum : (∑' i : ℕ, Pm w (badX w (1 / (n + 1 : ℝ)) (i + x₀))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun i => hx₀ (i + x₀) (by omega)))
    have hs : Summable (fun i : ℕ => 1 / (((i + x₀ : ℕ) : ℝ) + 1) ^ 2) := by
      have := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).comp_injective
        (show Function.Injective (fun i : ℕ => i + x₀ + 1) from fun a b h => by simpa using h)
      refine this.congr (fun i => ?_)
      simp only [Function.comp]; push_cast; ring_nf
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨N + x₀, fun x hx => by
    have := hN (x - x₀) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this⟩

end E7.Mask
