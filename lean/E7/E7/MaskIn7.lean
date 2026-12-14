import E7.MaskIn6

/-!
# E7 / Proposition `prop:barriers-maskedprimes`, inputs clause (modulo McDiarmid)

`masked_inputs : McDiarmidProd → MaskedInputsS w`: almost surely, for every `ε > 0` and all large `x`,
* (additive sums) `|Σ_{p≤x} (b(p) − 1) log p e(αp)| ≤ x^{21/32+ε}` uniformly in real `α`;
* (progressions) `|Σ_{p≤y, p≡a (q)} (b(p) − 1) log p| ≤ x^{5/32+ε} √(x/q + 1)` for all `1 ≤ q ≤ x`, `a`, `y ≤ x`;
and deterministically `b = 0` off `𝒫'`, `1 ≤ b ≤ e^{ω/2}` on `𝒫'` (`bw_bounds`).
Here `5/32 = α₀` (`|B_r| ≤ N^{5/32}`); McDiarmid gives the exponent `1/2 + α₀ = 21/32 < 3/4`, the precision the
proposition uses (the paper's `1/2 + α₀/2` comes from Freedman's martingale inequality).
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- **the inputs clause**, as proved -/
def MaskedInputsS (w : ℝ) : Prop :=
  ∀ᵐ ω ∂(Pm w), ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (∀ α : ℝ, ‖∑ p ∈ Pr x, ((bw w ω p - 1) * Real.log p : ℝ) * ee (α * p)‖ ≤ (x : ℝ) ^ ((21 : ℝ) / 32 + ε)) ∧
    (∀ q ∈ Icc 1 x, ∀ a y : ℕ, y ≤ x →
      |∑ p ∈ PrAP q a y, (bw w ω p - 1) * Real.log p| ≤
        (x : ℝ) ^ ((5 : ℝ) / 32 + ε) * Real.sqrt ((x : ℝ) / q + 1))

/-- the deterministic part: `b = 0` off `𝒫'`, `1 ≤ b ≤ e^{ω/2}` on `𝒫'` -/
theorem bw_bounds (w : ℝ) (hw : 0 ≤ w) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (p : ℕ) :
    (p ∉ Psurv ω → bw w ω p = 0) ∧ (p ∈ Psurv ω → 1 ≤ bw w ω p ∧ bw w ω p ≤ Real.exp (w / 2)) := by
  classical
  unfold bw
  refine ⟨fun h => by rw [if_neg h], fun h => ?_⟩
  rw [if_pos h]
  exact ⟨one_le_inv_aw w hw p, inv_aw_le w hw p⟩

lemma bw_abs_sub_le (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (p : ℕ) :
    |bw w ω p - 1| ≤ 1 := by
  have h := bw_bounds w hw0 ω p
  have he : Real.exp (w / 2) ≤ 2 := by
    have h1 : Real.exp (w / 2) ^ 2 = Real.exp w := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp w ≤ Real.exp 1 := Real.exp_le_exp.mpr hw1
    have h3 := Real.exp_one_lt_d9
    have h4 := Real.exp_pos (w / 2)
    nlinarith
  by_cases hp : p ∈ Psurv ω
  · obtain ⟨h1, h2⟩ := h.2 hp; rw [abs_le]; constructor <;> linarith
  · rw [h.1 hp]; norm_num

lemma ee_eq (t : ℝ) : ee t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold ee; push_cast; ring_nf

lemma ee_re (t : ℝ) : (ee t).re = Real.cos (2 * Real.pi * t) := by rw [ee_eq, Complex.exp_ofReal_mul_I_re]

lemma ee_im (t : ℝ) : (ee t).im = Real.sin (2 * Real.pi * t) := by rw [ee_eq, Complex.exp_ofReal_mul_I_im]

lemma ee_add_int (t : ℝ) (n : ℤ) : ee (t + n) = ee t := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * ((t + n : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * (t : ℂ) + n * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma ee_lip (u v : ℝ) : ‖ee u - ee v‖ ≤ 2 * Real.pi * |u - v| := by
  rw [ee_eq, ee_eq]
  have e : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * ((2 * Real.pi * (u - v) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, ← mul_sub_one, norm_mul]
  have h1 : ‖Complex.exp (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma ee_norm (t : ℝ) : ‖ee t‖ = 1 := by rw [ee_eq]; exact Complex.norm_exp_ofReal_mul_I _

/-- the grid point below `α` -/
theorem grid (α : ℝ) (x : ℕ) (hx : 1 ≤ x) :
    ∃ j ∈ range (x ^ 4), ∀ p : ℕ, p ≤ x → ‖ee (α * p) - ee ((j : ℝ) / (x : ℝ) ^ 4 * p)‖ ≤ 2 * Real.pi * x / (x : ℝ) ^ 4 := by
  set α' := Int.fract α
  have hα0 : 0 ≤ α' := Int.fract_nonneg α
  have hα1 : α' < 1 := Int.fract_lt_one α
  have hX : (0 : ℝ) < (x : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    positivity
  set j := ⌊α' * (x : ℝ) ^ 4⌋₊
  have hj1 : (j : ℝ) ≤ α' * (x : ℝ) ^ 4 := Nat.floor_le (by positivity)
  have hj2 : α' * (x : ℝ) ^ 4 < j + 1 := Nat.lt_floor_add_one _
  refine ⟨j, ?_, fun p hp => ?_⟩
  · rw [mem_range]
    have : (j : ℝ) < (x : ℝ) ^ 4 := lt_of_le_of_lt hj1 (by nlinarith)
    exact_mod_cast this
  · have e : ee (α * p) = ee (α' * p) := by
      rw [show α * p = α' * p + ((⌊α⌋ * p : ℤ) : ℝ) by
        have := Int.fract_add_floor α; push_cast; simp only [α']; nlinarith [this]]
      exact ee_add_int _ _
    rw [e]
    refine (ee_lip _ _).trans ?_
    have hd : |α' - (j : ℝ) / (x : ℝ) ^ 4| ≤ 1 / (x : ℝ) ^ 4 := by
      have e1 : (j : ℝ) / (x : ℝ) ^ 4 ≤ α' := by rw [div_le_iff₀ hX]; exact hj1
      have e2 : α' < ((j : ℝ) + 1) / (x : ℝ) ^ 4 := by rw [lt_div_iff₀ hX]; exact hj2
      have e3 : ((j : ℝ) + 1) / (x : ℝ) ^ 4 = (j : ℝ) / (x : ℝ) ^ 4 + 1 / (x : ℝ) ^ 4 := by ring
      rw [abs_of_nonneg (by linarith)]; linarith
    have hp' : (p : ℝ) ≤ x := by exact_mod_cast hp
    rw [show α' * p - (j : ℝ) / (x : ℝ) ^ 4 * p = (α' - (j : ℝ) / (x : ℝ) ^ 4) * p by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
    calc 2 * Real.pi * (|α' - (j : ℝ) / (x : ℝ) ^ 4| * p) ≤ 2 * Real.pi * (1 / (x : ℝ) ^ 4 * x) := by
          gcongr
      _ = 2 * Real.pi * x / (x : ℝ) ^ 4 := by ring

/-- **Proposition `prop:barriers-maskedprimes`, inputs clause**, modulo McDiarmid -/
theorem masked_inputs (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) : MaskedInputsS w := by
  filter_upwards [ae_good hMc w hw0 hw1] with ω hω
  intro ε hε
  set n := ⌈2 / ε⌉₊
  set ε' := 1 / (n + 1 : ℝ)
  have hε'0 : 0 < ε' := by positivity
  have hε' : ε' ≤ ε / 2 := by
    have h1 := Nat.le_ceil (2 / ε)
    simp only [ε']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ hε] at h1
    have : (n : ℝ) = ⌈2 / ε⌉₊ := rfl
    nlinarith
  have ht5 : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hω n, eventually_ge_atTop 40, ht5.eventually (eventually_ge_atTop 5)] with x hgood hx40 h5
  have hx1 : 1 ≤ x := by omega
  have hxr : (40 : ℝ) ≤ x := by exact_mod_cast hx40
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1r : (1 : ℝ) ≤ x := by linarith
  unfold badX at hgood
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hgood
  obtain ⟨hgA, hgB⟩ := hgood
  have hmono : ∀ a b : ℝ, a ≤ b → (x : ℝ) ^ a ≤ (x : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1r h
  constructor
  · -- additive sums
    intro α
    obtain ⟨j, hj, hjp⟩ := grid α x hx1
    obtain ⟨hre, him⟩ := hgA j hj
    unfold testBad at hre him
    simp only [Set.mem_setOf_eq, not_le] at hre him
    set s := thr ε' x (x + 1)
    set αj := (j : ℝ) / (x : ℝ) ^ 4
    set f : ℝ → ℂ := fun β => ∑ p ∈ Pr x, ((bw w ω p - 1) * Real.log p : ℝ) * ee (β * p)
    -- the grid value
    have hre' : (f αj).re = ∑ p ∈ Pr x, coefA x j true p * (bw w ω p - 1) := by
      simp only [f, Complex.re_sum, Complex.re_ofReal_mul, ee_re]
      apply sum_congr rfl; intro p _; unfold coefA; simp only [if_true, αj]; ring
    have him' : (f αj).im = ∑ p ∈ Pr x, coefA x j false p * (bw w ω p - 1) := by
      simp only [f, Complex.im_sum, Complex.im_ofReal_mul, ee_im]
      apply sum_congr rfl; intro p _; unfold coefA; simp only [Bool.false_eq_true, if_false, αj]; ring
    have hgrid : ‖f αj‖ ≤ 2 * s := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre', him']; linarith
    -- the grid error
    have herr : ‖f α - f αj‖ ≤ 1 := by
      simp only [f]
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ p ∈ Pr x, ‖((bw w ω p - 1) * Real.log p : ℝ) * ee (α * p) - ((bw w ω p - 1) * Real.log p : ℝ) * ee (αj * p)‖ ≤
          (Real.log x + 1) * (2 * Real.pi * x / (x : ℝ) ^ 4) := by
        intro p hp
        obtain ⟨hp1, hpx, _⟩ := mem_Pr hp
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h1 := bw_abs_sub_le w hw0.le hw1 ω p
        have hl0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp1)
        have hl : Real.log p ≤ Real.log x := Real.log_le_log (by exact_mod_cast hp1) (by exact_mod_cast hpx)
        rw [abs_of_nonneg hl0]
        have h2 := hjp p hpx
        have h3 : |bw w ω p - 1| * Real.log p ≤ Real.log x + 1 := by nlinarith [abs_nonneg (bw w ω p - 1)]
        exact mul_le_mul h3 h2 (norm_nonneg _) (by have := Real.log_nonneg hx1r; linarith)
      refine (sum_le_sum hb).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard := card_Pr_le x
      have hlog : Real.log x + 1 ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
      have hpi : Real.pi ≤ 4 := by have := Real.pi_lt_d2; linarith
      have hX : 0 < (x : ℝ) ^ 4 := by positivity
      rw [show ((Pr x).card : ℝ) * ((Real.log x + 1) * (2 * Real.pi * x / (x : ℝ) ^ 4)) =
          ((Pr x).card : ℝ) * (Real.log x + 1) * (2 * Real.pi) * x / (x : ℝ) ^ 4 by ring, div_le_one hX]
      have hl0 : 0 ≤ Real.log x + 1 := by have := Real.log_nonneg hx1r; linarith
      calc ((Pr x).card : ℝ) * (Real.log x + 1) * (2 * Real.pi) * x ≤ (x + 1) * x * (2 * 4) * x := by gcongr
        _ ≤ (x : ℝ) ^ 4 := by nlinarith
    -- combine
    have hfα : ‖f α‖ ≤ 2 * s + 1 := by
      have := norm_le_norm_add_norm_sub' (f α) (f αj)
      calc ‖f α‖ ≤ ‖f αj‖ + ‖f α - f αj‖ := by
            have := norm_sub_norm_le (f α) (f αj); linarith
        _ ≤ 2 * s + 1 := by linarith
    refine hfα.trans ?_
    -- `2 x^{5/32+ε'} √(x+1) + 1 ≤ x^{21/32+ε}`
    have hsq : Real.sqrt ((x : ℝ) + 1) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt ((x : ℝ) + 1) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hp1 : (0 : ℝ) ≤ (x : ℝ) ^ ((5 : ℝ) / 32 + ε') := Real.rpow_nonneg hx0.le _
    have hs : s ≤ 2 * (x : ℝ) ^ ((21 : ℝ) / 32 + ε') := by
      simp only [s, thr]
      calc (x : ℝ) ^ ((5 : ℝ) / 32 + ε') * Real.sqrt ((x : ℝ) + 1) ≤
            (x : ℝ) ^ ((5 : ℝ) / 32 + ε') * (2 * (x : ℝ) ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsq hp1
        _ = 2 * ((x : ℝ) ^ ((5 : ℝ) / 32 + ε') * (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2 * (x : ℝ) ^ ((21 : ℝ) / 32 + ε') := by rw [← Real.rpow_add hx0]; congr 2; ring
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ ((21 : ℝ) / 32 + ε') := Real.one_le_rpow hx1r (by positivity)
    have h2 : (x : ℝ) ^ ((21 : ℝ) / 32 + ε') ≤ (x : ℝ) ^ ((21 : ℝ) / 32 + ε / 2) := hmono _ _ (by linarith)
    have h3 : (x : ℝ) ^ ((21 : ℝ) / 32 + ε) = (x : ℝ) ^ ((21 : ℝ) / 32 + ε / 2) * (x : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h4 : 0 ≤ (x : ℝ) ^ ((21 : ℝ) / 32 + ε / 2) := Real.rpow_nonneg hx0.le _
    rw [h3]
    nlinarith
  · -- progressions
    intro q hq a y hy
    have hy' : y ∈ range (x + 1) := mem_range.mpr (by omega)
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hB := hgB q hq (a % q) (mem_range.mpr (Nat.mod_lt _ (by omega))) y hy'
    unfold testBad at hB
    simp only [Set.mem_setOf_eq, not_le] at hB
    have hPr : PrAP q (a % q) y = PrAP q a y := by unfold PrAP; simp only [Nat.mod_mod]
    rw [hPr] at hB
    have e : ∑ p ∈ PrAP q a y, (bw w ω p - 1) * Real.log p = ∑ p ∈ PrAP q a y, Real.log p * (bw w ω p - 1) :=
      sum_congr rfl (fun p _ => mul_comm _ _)
    rw [e]
    refine hB.le.trans ?_
    unfold thr
    exact mul_le_mul_of_nonneg_right (hmono _ _ (by linarith)) (Real.sqrt_nonneg _)

end E7.Mask
