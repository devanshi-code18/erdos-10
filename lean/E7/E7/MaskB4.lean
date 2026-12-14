import E7.MaskB3

/-!
# E7 / masked primes (b), part 4: concentration of `Σ R_b²` and Borel–Cantelli

`FF_tail`: `P(FF ≤ E FF − s) ≤ exp(−2s²/V)` (McDiarmid, through `tail_generic`), and with `s = θ X N²`
the exponent is `≥ x^{1/2}` (`x = 2X`), so `ae_FF`: almost surely, for every `θ = 1/(n+1)` and all large `X`,
`FF(proj ω) ≥ E FF − θ X N²`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
open ArithmeticFunction

namespace E7.Mask

lemma poly_small6 (ε : ℝ) (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, C * (Real.log x + 1) ^ 6 ≤ (x : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hε).bound (show (0 : ℝ) < 1 / (64 * C + 1) by positivity)
  have hn : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h, hn.eventually (eventually_ge_atTop (Real.exp 1))] with x hx hx3
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hx3
  have hlog : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx3
  have e6 : Real.log x ^ (6 : ℝ) = Real.log x ^ (6 : ℕ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e6, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have h1 : (Real.log x + 1) ^ 6 ≤ (2 * Real.log x) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h2 : (2 * Real.log x) ^ 6 = 64 * Real.log x ^ 6 := by ring
  have hxe : 0 ≤ (x : ℝ) ^ ε := Real.rpow_nonneg hx0.le _
  calc C * (Real.log x + 1) ^ 6 ≤ C * (64 * Real.log x ^ 6) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C * (64 * (1 / (64 * C + 1) * (x : ℝ) ^ ε)) := by gcongr
    _ = (64 * C / (64 * C + 1)) * (x : ℝ) ^ ε := by ring
    _ ≤ 1 * (x : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right _ hxe
        rw [div_le_one (by positivity)]; linarith
    _ = (x : ℝ) ^ ε := one_mul _

/-- the constant of the bounded differences -/
noncomputable def AF (w : ℝ) (k X : ℕ) : ℝ :=
  2 * (LX k X : ℝ) ^ k * (LX k X : ℝ) ^ k * Real.exp (w / 2) * Real.log (2 * X) ^ 2

/-- the primes up to `x` -/
abbrev Sx (x : ℕ) : Finset ℕ := (Icc 1 x).filter Nat.Prime

/-- **the lower tail of `FF`** -/
theorem FF_tail (hMc : McDiarmidProd) (w : ℝ) (hw : 0 ≤ w) (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X)
    (s : ℝ) (hs : 0 < s) :
    Pm w {ω | FF w (2 * X) (proj (2 * X) ω) k X ≤ (∫ y, FF w (2 * X) y k X ∂(lawX w (2 * X))) - s} ≤
      ENNReal.ofReal (Real.exp (-2 * s ^ 2 / Vx w (2 * X) (Sx (2 * X)) (AF w k X))) := by
  set E := ∫ y, FF w (2 * X) y k X ∂(lawX w (2 * X))
  have hset : {ω | FF w (2 * X) (proj (2 * X) ω) k X ≤ E - s} =
      proj (2 * X) ⁻¹' {y | FF w (2 * X) y k X - E ≤ -s} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage]; constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (measurable_proj _) (measurableSet_fin _ _), map_proj]
  have hA0 : 0 ≤ AF w k X := by unfold AF; positivity
  refine tail_generic hMc w (2 * X) (Sx (2 * X)) (AF w k X) hA0 (fun y => FF w (2 * X) y k X - E) ?_ ?_ s hs
  · rw [integral_sub (integrable_fin w _ _) (integrable_const _), integral_const, probReal_univ]; simp [E]
  · intro y i b
    rw [show FF w (2 * X) (Function.update y i b) k X - E - (FF w (2 * X) y k X - E) =
      FF w (2 * X) (Function.update y i b) k X - FF w (2 * X) y k X by ring]
    exact FF_bdd w hw k X hk hX y i b

/-- **the exponent is large** -/
theorem FF_exponent (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, ((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      2 * (θ * X * ((LX k X : ℝ) ^ k) ^ 2) ^ 2 / Vx w (2 * X) (Sx (2 * X)) (AF w k X) := by
  have h2X : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X two_pos) tendsto_id
  set C := 2 / θ ^ 2 * (256 * Real.exp 2 + 2)
  have hC : 0 ≤ C := by positivity
  filter_upwards [h2X.eventually (poly_small6 (3 / 16) (by norm_num) C hC), eventually_ge_atTop (8 * k),
    eventually_ge_atTop 2] with X hpoly hX4 hX2
  set x := 2 * X with hxdef
  set N := (LX k X : ℝ) ^ k
  have hX2r : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hxr : (4 : ℝ) ≤ x := by simp only [x]; push_cast; linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  -- `N ≥ 1`
  have hL1 : 1 ≤ LX k X := by
    unfold LX Erdos10.E1.exponentBoxLength
    exact Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hN1 : 1 ≤ N := one_le_pow₀ (by exact_mod_cast hL1)
  set ℓ := Real.log (x : ℝ)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hℓX : Real.log (2 * (X : ℝ)) = ℓ := by simp only [ℓ, x]; push_cast; ring_nf
  -- `log₂ x ≤ 2 ℓ`
  have hlam2 : (Nat.log 2 x : ℝ) ≤ 2 * ℓ := by
    have := Real.natLog_le_logb x 2
    rw [Real.logb] at this
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlp : 0 < Real.log 2 := by linarith
    calc (Nat.log 2 x : ℝ) ≤ Real.log (x : ℕ) / Real.log ((2 : ℕ) : ℝ) := this
      _ ≤ 2 * ℓ := by push_cast; rw [div_le_iff₀ hlp]; nlinarith
  have hS : ((Sx x).card : ℝ) ≤ x := by
    have : (Sx x).card ≤ x := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hBX : BX x ^ 2 ≤ 16 * (ℓ + 1) * (x : ℝ) ^ (5 / 16 : ℝ) := by
    rw [BX_sq]
    have h1 := rpow_small_le ((8 * Nat.log 2 x : ℕ) : ℝ) (by positivity)
    have hx5 : 0 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := Real.rpow_nonneg hx0.le _
    have h2 : ((8 * Nat.log 2 x : ℕ) : ℝ) + 1 ≤ 16 * (ℓ + 1) := by push_cast; linarith
    calc ((8 * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 16 : ℝ) * (x : ℝ) ^ (5 / 16 : ℝ)
        ≤ (16 * (ℓ + 1)) * (x : ℝ) ^ (5 / 16 : ℝ) := mul_le_mul_of_nonneg_right (h1.trans h2) hx5
      _ = _ := by ring
  have hew : Real.exp w * Real.exp w ≤ Real.exp 2 := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hx5 : 0 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := Real.rpow_nonneg hx0.le _
  have hx2116 : (x : ℝ) ^ (5 / 16 : ℝ) * x = (x : ℝ) ^ (21 / 16 : ℝ) := by
    rw [show (21 / 16 : ℝ) = 5 / 16 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hx21 : 1 ≤ (x : ℝ) ^ (21 / 16 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  -- `V ≤ N⁴ x^{21/16} (256 e² (ℓ+1)⁶ + 2)`
  have hV : Vx w x (Sx x) (AF w k X) ≤ N ^ 4 * (x : ℝ) ^ (21 / 16 : ℝ) * ((256 * Real.exp 2 + 2) * (ℓ + 1) ^ 6) := by
    unfold Vx AF
    rw [hℓX]
    have hA2 : (2 * N * N * Real.exp (w / 2) * ℓ ^ 2) ^ 2 = 4 * N ^ 4 * Real.exp w * ℓ ^ 4 := by
      rw [show Real.exp w = Real.exp (w / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]; ring
    rw [hA2]
    have hl1 : ℓ ^ 4 ≤ (ℓ + 1) ^ 4 := pow_le_pow_left₀ hℓ0 (by linarith) 4
    have hlam : (Nat.log 2 x : ℝ) + 1 ≤ 2 * (ℓ + 1) := by linarith
    have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
    have hl6 : 1 ≤ (ℓ + 1) ^ 6 := one_le_pow₀ (by linarith)
    have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hBX0 : 0 ≤ BX x ^ 2 := sq_nonneg _
    have hew0 : 0 ≤ Real.exp w := (Real.exp_pos _).le
    -- main term
    have hmain : 4 * N ^ 4 * Real.exp w * ℓ ^ 4 * Real.exp w * BX x ^ 2 * ((Nat.log 2 x : ℝ) + 1) * (Sx x).card ≤
        128 * Real.exp 2 * N ^ 4 * (ℓ + 1) ^ 6 * ((x : ℝ) ^ (5 / 16 : ℝ) * x) := by
      have e : 4 * N ^ 4 * Real.exp w * ℓ ^ 4 * Real.exp w * BX x ^ 2 * ((Nat.log 2 x : ℝ) + 1) * (Sx x).card =
          4 * N ^ 4 * (Real.exp w * Real.exp w) * ℓ ^ 4 * BX x ^ 2 * ((Nat.log 2 x : ℝ) + 1) * (Sx x).card := by ring
      rw [e]
      calc 4 * N ^ 4 * (Real.exp w * Real.exp w) * ℓ ^ 4 * BX x ^ 2 * ((Nat.log 2 x : ℝ) + 1) * (Sx x).card
          ≤ 4 * N ^ 4 * Real.exp 2 * (ℓ + 1) ^ 4 * (16 * (ℓ + 1) * (x : ℝ) ^ (5 / 16 : ℝ)) * (2 * (ℓ + 1)) * x := by
            gcongr
        _ = 128 * Real.exp 2 * N ^ 4 * (ℓ + 1) ^ 6 * ((x : ℝ) ^ (5 / 16 : ℝ) * x) := by ring
    rw [hx2116] at hmain
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hN4 hx21 (by norm_num) (by positivity))
      (show (0 : ℝ) ≤ 2 * (ℓ + 1) ^ 6 by positivity)]
  -- the ratio
  have hpoly' : C * (ℓ + 1) ^ 6 ≤ (x : ℝ) ^ (3 / 16 : ℝ) := by
    have := hpoly; simp only [x] at this ⊢; push_cast at this ⊢; exact this
  have hVpos : 0 < Vx w x (Sx x) (AF w k X) := Vx_pos _ _ _ _
  rw [le_div_iff₀ hVpos]
  have hsq : 2 * (θ * X * N ^ 2) ^ 2 = θ ^ 2 / 2 * (x : ℝ) ^ 2 * N ^ 4 := by
    simp only [x]; push_cast; ring
  rw [hsq]
  have hxsplit : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (21 / 16 : ℝ) * (x : ℝ) ^ (3 / 16 : ℝ) = (x : ℝ) ^ 2 := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hx12 : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  calc (x : ℝ) ^ (1 / 2 : ℝ) * Vx w x (Sx x) (AF w k X)
      ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (N ^ 4 * (x : ℝ) ^ (21 / 16 : ℝ) * ((256 * Real.exp 2 + 2) * (ℓ + 1) ^ 6)) :=
        mul_le_mul_of_nonneg_left hV hx12
    _ = N ^ 4 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (21 / 16 : ℝ)) * (θ ^ 2 / 2 * (C * (ℓ + 1) ^ 6)) := by
        simp only [C]; field_simp
    _ ≤ N ^ 4 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (21 / 16 : ℝ)) * (θ ^ 2 / 2 * (x : ℝ) ^ (3 / 16 : ℝ)) := by
        gcongr
    _ = θ ^ 2 / 2 * (x : ℝ) ^ 2 * N ^ 4 := by rw [← hxsplit]; ring

/-- **Borel–Cantelli for the lower tail of `FF`** -/
theorem ae_FF (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(Pm w), ∀ n : ℕ, ∀ᶠ X : ℕ in atTop,
      (∫ y, FF w (2 * X) y k X ∂(lawX w (2 * X))) - 1 / (n + 1 : ℝ) * X * ((LX k X : ℝ) ^ k) ^ 2 ≤
        FF w (2 * X) (proj (2 * X) ω) k X := by
  rw [ae_all_iff]
  intro n
  set θ := 1 / (n + 1 : ℝ)
  have hθ : 0 < θ := by positivity
  have h2X : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X two_pos) tendsto_id
  set bad : ℕ → Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) := fun X =>
    {ω | FF w (2 * X) (proj (2 * X) ω) k X ≤ (∫ y, FF w (2 * X) y k X ∂(lawX w (2 * X))) - θ * X * ((LX k X : ℝ) ^ k) ^ 2}
  have hev : ∀ᶠ X : ℕ in atTop, Pm w (bad X) ≤ ENNReal.ofReal (1 / ((X : ℝ) + 1) ^ 2) := by
    filter_upwards [FF_exponent w hw0 hw1 k hk θ hθ, h2X.eventually (exp_small (1 / 2) (by norm_num)),
      eventually_ge_atTop (8 * k), eventually_ge_atTop 1] with X hexp hsm hX8 hX1
    have hX4 : 4 * k ≤ X := by omega
    have hL1 : 1 ≤ LX k X := by
      unfold LX Erdos10.E1.exponentBoxLength
      exact Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    have hs : 0 < θ * X * ((LX k X : ℝ) ^ k) ^ 2 := by
      have : (0 : ℝ) < X := by exact_mod_cast hX1
      have : (0 : ℝ) < LX k X := by exact_mod_cast hL1
      positivity
    refine (FF_tail hMc w hw0 k X hk hX4 _ hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hVpos := Vx_pos w (2 * X) (Sx (2 * X)) (AF w k X)
    have h1 : Real.exp (-2 * (θ * X * ((LX k X : ℝ) ^ k) ^ 2) ^ 2 / Vx w (2 * X) (Sx (2 * X)) (AF w k X)) ≤
        Real.exp (-((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div, neg_le_neg_iff]; exact hexp
    have h2 : Real.exp (-((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ≤ 1 / (((2 * X : ℕ) : ℝ) + 1) ^ 2 := by
      have hpos : 0 < 8 * (((2 * X : ℕ) : ℝ) + 1) ^ 6 := by positivity
      have h8 : 1 ≤ 8 * (((2 * X : ℕ) : ℝ) + 1) ^ 6 := by
        have : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (2 * X) : (0 : ℝ) ≤ _)]
        nlinarith [one_le_pow₀ (n := 6) this]
      have := hsm
      calc Real.exp (-((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ≤ 8 * (((2 * X : ℕ) : ℝ) + 1) ^ 6 * Real.exp (-((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
            nlinarith [Real.exp_pos (-((2 * X : ℕ) : ℝ) ^ (1 / 2 : ℝ))]
        _ ≤ _ := this
    have h3 : 1 / (((2 * X : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((X : ℝ) + 1) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity); push_cast; linarith [(Nat.cast_nonneg X : (0 : ℝ) ≤ _)]
    exact h1.trans (h2.trans h3)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  have hsum : (∑' i : ℕ, Pm w (bad (i + x₀))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun i => hx₀ (i + x₀) (by omega)))
    have hs : Summable (fun i : ℕ => 1 / (((i + x₀ : ℕ) : ℝ) + 1) ^ 2) := by
      have := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).comp_injective
        (show Function.Injective (fun i : ℕ => i + x₀ + 1) from fun a b h => by simpa using h)
      refine this.congr (fun i => ?_)
      simp only [Function.comp]; push_cast; ring_nf
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨N0 + x₀, fun X hX => ?_⟩
  have := hN0 (X - x₀) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  simp only [bad, Set.mem_setOf_eq, not_le] at this
  exact this.le

end E7.Mask
