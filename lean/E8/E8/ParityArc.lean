import E8.Romanoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The high block at the parity centres

The periodicity, mean square, interval bounds, and geometric-sum estimate are unconditional.
The later oscillatory estimates are deductions from explicit local envelopes, not additional
literature axioms.
-/

namespace E8.ParityArc

open E8.Romanoff Finset MeasureTheory
open scoped Interval

/-- Unscaled high-block kernel. -/
noncomputable def kernel (H : ℕ) (x : ℝ) : ℂ :=
  (∑ v ∈ range H, phase v x) / (H : ℂ)

/-- `W(β) = H⁻¹ ∑_{v<H} e(R v β)`. -/
noncomputable def W (R H : ℕ) (β : ℝ) : ℂ := kernel H ((R : ℝ) * β)

lemma W_eq_sum (R H : ℕ) (β : ℝ) :
    W R H β = (∑ v ∈ range H, E8.circleExp ((R : ℝ) * v * β)) / (H : ℂ) := by
  unfold W kernel
  apply congrArg (fun z : ℂ => z / (H : ℂ))
  apply sum_congr rfl
  intro v _
  calc
    phase (v : ℤ) ((R : ℝ) * β) = E8.circleExp ((v : ℝ) * ((R : ℝ) * β)) := by
      simpa only [Int.cast_natCast] using phase_eq_circleExp (v : ℤ) ((R : ℝ) * β)
    _ = E8.circleExp ((R : ℝ) * v * β) := congrArg E8.circleExp (by ring)

lemma kernel_continuous (H : ℕ) : Continuous (kernel H) := by
  exact (continuous_finsetSum _ (fun _ _ => phase_continuous _)).div_const _

lemma W_continuous (R H : ℕ) : Continuous (W R H) :=
  (kernel_continuous H).comp (continuous_const.mul continuous_id)

lemma norm_kernel_le_one (H : ℕ) (x : ℝ) : ‖kernel H x‖ ≤ 1 := by
  rcases eq_or_ne H 0 with rfl | hH
  · simp [kernel]
  rw [kernel, norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hH)]
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

lemma norm_W_le_one (R H : ℕ) (x : ℝ) : ‖W R H x‖ ≤ 1 := norm_kernel_le_one _ _

lemma phase_add_one (n : ℤ) (x : ℝ) : phase n (x + 1) = phase n x := by
  unfold phase
  push_cast
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma kernel_periodic (H : ℕ) : Function.Periodic (kernel H) 1 := by
  intro x
  simp only [kernel, phase_add_one]

lemma W_periodic (R H : ℕ) (hR : 0 < R) : Function.Periodic (W R H) (R : ℝ)⁻¹ := by
  intro x
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold W
  rw [mul_add, mul_inv_cancel₀ hRr]
  exact kernel_periodic H _

/-- The block is the same function of the offset at both parity centres. -/
theorem W_parity (R H : ℕ) (hR : Even R) (β : ℝ) : W R H (β + 1 / 2) = W R H β := by
  obtain ⟨r, hr⟩ := hR
  have hr' : (R : ℝ) = r + r := by exact_mod_cast hr
  unfold W
  rw [show (R : ℝ) * (β + 1 / 2) = (R : ℝ) * β + (r : ℝ) by rw [mul_add, hr']; ring]
  have hp := (kernel_periodic H).nsmul r
  simpa [nsmul_eq_mul] using hp ((R : ℝ) * β)

lemma kernel_mean_square (H : ℕ) (hH : 0 < H) :
    (∫ x : ℝ in 0..1, ‖kernel H x‖ ^ 2) = 1 / (H : ℝ) := by
  have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hp := integral_polynomial_sq (range H) (fun _ => (1 : ℝ))
  simp only [polynomial, Complex.ofReal_one, one_mul, one_pow, sum_const, card_range,
    nsmul_eq_mul, mul_one] at hp
  simp_rw [kernel, norm_div, Complex.norm_natCast, div_pow]
  rw [intervalIntegral.integral_div, hp]
  field_simp [hHr]

/-- Exact integral over any one period. Equivalently, the mean square is `1/H`. -/
theorem W_period_square (R H : ℕ) (hR : 0 < R) (hH : 0 < H) (a : ℝ) :
    (∫ x : ℝ in a..a + (R : ℝ)⁻¹, ‖W R H x‖ ^ 2) = 1 / ((R : ℝ) * H) := by
  let f : ℝ → ℝ := fun x => ‖W R H x‖ ^ 2
  have hf : Function.Periodic f (R : ℝ)⁻¹ := fun x => by
    dsimp [f]
    rw [W_periodic R H hR x]
  change (∫ x in a..a + (R : ℝ)⁻¹, f x) = _
  rw [hf.intervalIntegral_add_eq a 0, zero_add]
  change (∫ x : ℝ in 0..(R : ℝ)⁻¹, ‖kernel H ((R : ℝ) * x)‖ ^ 2) = _
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => ‖kernel H x‖ ^ 2) hRr,
    mul_zero, mul_inv_cancel₀ hRr, kernel_mean_square H hH, smul_eq_mul]
  ring

/-- Arbitrary interval bound, with explicit length and one-period overhead. -/
theorem W_interval_square (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ in a..b, ‖W R H x‖ ^ 2) ≤ 1 / ((R : ℝ) * H) + (b - a) / (H : ℝ) := by
  let f : ℝ → ℝ := fun x => ‖W R H x‖ ^ 2
  have hf : Function.Periodic f (R : ℝ)⁻¹ := fun x => by dsimp [f]; rw [W_periodic R H hR x]
  have hfc : Continuous f := ((W_continuous R H).norm).pow 2
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  let n : ℕ := ⌈(R : ℝ) * (b - a)⌉₊
  let c : ℝ := a + (n : ℤ) • (R : ℝ)⁻¹
  have hbelow : (R : ℝ) * (b - a) ≤ n := Nat.le_ceil _
  have habove : (n : ℝ) ≤ (R : ℝ) * (b - a) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hRr.le (sub_nonneg.mpr hab))).le
  have hbc : b ≤ c := by
    dsimp only [c]
    rw [zsmul_eq_mul, Int.cast_natCast, ← div_eq_mul_inv]
    have hh : b - a ≤ (n : ℝ) / (R : ℝ) :=
      (le_div_iff₀ hRr).2 (by simpa only [mul_comm (b-a)] using hbelow)
    linarith
  change (∫ x in a..b, f x) ≤ _
  calc
    (∫ x in a..b, f x) ≤ ∫ x in a..c, f x := by
      exact intervalIntegral.integral_mono_interval le_rfl hab hbc
        (by filter_upwards with x; exact sq_nonneg _) (hfc.intervalIntegrable _ _)
    _ = (n : ℝ) * (1 / ((R : ℝ) * H)) := by
      rw [show c = a + (n : ℤ) • (R : ℝ)⁻¹ from rfl,
        hf.intervalIntegral_add_zsmul_eq _ _ (fun a b => hfc.intervalIntegrable a b)]
      change (n : ℤ) • (∫ x in a..a + (R : ℝ)⁻¹, ‖W R H x‖ ^ 2) = _
      rw [W_period_square R H hR hH, zsmul_eq_mul, Int.cast_natCast]
    _ ≤ ((R : ℝ) * (b - a) + 1) * (1 / ((R : ℝ) * H)) :=
      mul_le_mul_of_nonneg_right habove (by positivity)
    _ = 1 / ((R : ℝ) * H) + (b - a) / (H : ℝ) := by field_simp; ring

/-- The interval-bound scale from the paper, using only `Y ≤ 32 R H` and `|J| ≤ D V/Y`. -/
theorem W_interval_square_scaled (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {a b Y V D : ℝ} (hab : a ≤ b) (hY : 0 < Y)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (hlen : b - a ≤ D * V / Y) :
    (∫ x : ℝ in a..b, ‖W R H x‖ ^ 2) ≤ (32 + D * V / H) / Y := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    (∫ x : ℝ in a..b, ‖W R H x‖ ^ 2) ≤ 1 / ((R : ℝ) * H) + (b - a) / (H : ℝ) :=
      W_interval_square R H hR hH hab
    _ ≤ 32 / Y + (D * V / Y) / H := by
      apply add_le_add
      · rw [div_le_div_iff₀ (mul_pos hRr hHr) hY]
        simpa only [one_mul, mul_assoc] using hscale
      · exact div_le_div_of_nonneg_right hlen hHr.le
    _ = (32 + D * V / H) / Y := by ring

lemma phase_one_pow (n : ℕ) (x : ℝ) : phase 1 x ^ n = phase n x := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, phase_add]

lemma phase_chord_bound {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖phase 1 x - 1‖ := by
  rw [phase_eq_circleExp, Int.cast_one, one_mul, E8.circleExp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hpx : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hpx
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  have he : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
  rw [he] at hs
  linarith

/-- Quantitative geometric-sum bound anywhere within half a period of zero. -/
theorem norm_kernel_le_inv (H : ℕ) (hH : 0 < H) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) :
    ‖kernel H x‖ ≤ 1 / (2 * (H : ℝ) * |x|) := by
  let z := phase 1 x
  have hz1 : ‖z‖ = 1 := phase_norm _ _
  have hzm : 4 * |x| ≤ ‖z - 1‖ := phase_chord_bound hx
  have hgeom := congrArg norm (geom_sum_mul z H)
  simp only [norm_mul] at hgeom
  have hnum : ‖z ^ H - 1‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by norm_num [norm_pow, hz1])
  have hHx : (0 : ℝ) < H := by exact_mod_cast hH
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have hW : ‖kernel H x‖ * (H : ℝ) = ‖∑ v ∈ range H, z ^ v‖ := by
    simp only [kernel, norm_div, Complex.norm_natCast, z, phase_one_pow]
    exact div_mul_cancel₀ _ hHx.ne'
  apply (le_div_iff₀ (by positivity)).2
  have hb := mul_le_mul_of_nonneg_left hzm (norm_nonneg (∑ v ∈ range H, z ^ v))
  have hh := hb.trans (hgeom.le.trans hnum)
  rw [← hW] at hh
  nlinarith only [hh]

/-- Geometric bound in the paper's physical variable. At zero use `norm_W_le_one`. -/
theorem norm_W_le_min (R H : ℕ) (hR : 0 < R) (hH : 0 < H) {β Y : ℝ}
    (hβ : β ≠ 0) (hY : 0 < Y) (hhalf : (R : ℝ) * |β| ≤ 1 / 2)
    (hscale : Y ≤ 32 * (R : ℝ) * H) : ‖W R H β‖ ≤ min 1 (16 / (Y * |β|)) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hβr : 0 < |β| := abs_pos.mpr hβ
  apply le_min (norm_W_le_one _ _ _)
  have hb := norm_kernel_le_inv H hH (mul_ne_zero hRr.ne' hβ)
    (show |(R : ℝ) * β| ≤ 1 / 2 by simpa [abs_mul, abs_of_pos hRr] using hhalf)
  apply hb.trans
  rw [abs_mul, abs_of_pos hRr, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hscale hβr.le]

/-- Local oscillatory hypotheses for a single zero, with amplitude `A` (in the paper,
`A` is a constant times `Y^σ`). They are not asserted as literature inputs. -/
structure OscillatoryEnvelope (Y A V C : ℝ) (F : ℝ → ℂ) : Prop where
  continuous : Continuous F
  uniform : ∀ x, ‖F x‖ ≤ A / Real.sqrt V
  tail : ∀ x, C * V / Y < |x| → ‖F x‖ ≤ A / (Y * |x|) ^ 2

/-- Central shell of the high-zero second-moment estimate. -/
theorem central_square (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C : ℝ} (hY : 0 < Y) (hV : 0 < V) (hC : 0 ≤ C) (_hA : 0 ≤ A)
    (hscale : Y ≤ 32 * (R : ℝ) * H) {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in -(C * V / Y)..C * V / Y, ‖F x * W R H x‖ ^ 2) ≤
      A ^ 2 * (32 / V + 2 * C / (H : ℝ)) / Y := by
  let r := C * V / Y
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hF' := (hF.continuous.mul (W_continuous R H)).norm.pow 2
  have hW := (W_continuous R H).norm.pow 2
  have hf : Continuous (fun x => (A / Real.sqrt V) ^ 2 * ‖W R H x‖ ^ 2) :=
    continuous_const.mul hW
  have hmono : (∫ x : ℝ in -r..r, ‖F x * W R H x‖ ^ 2) ≤
      ∫ x : ℝ in -r..r, (A / Real.sqrt V) ^ 2 * ‖W R H x‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hF'.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    intro x hx
    change ‖F x * W R H x‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF.uniform x) _) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnorm := W_interval_square_scaled R H hR hH (a := -r) (b := r) (D := 2 * C) (V := V)
    (by linarith) hY hscale (by dsimp [r]; ring_nf; rfl)
  have hs := mul_le_mul_of_nonneg_left hnorm (sq_nonneg (A / Real.sqrt V))
  have he : (A / Real.sqrt V) ^ 2 = A ^ 2 / V := by rw [div_pow, Real.sq_sqrt hV.le]
  rw [he] at hs hmono
  apply hmono.trans (hs.trans_eq ?_)
  have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  field_simp [hV.ne', hY.ne', hHr]

/-- The elementary power-tail integral used in all outer shells. -/
lemma integral_inv_pow_le (k : ℕ) (hk : 1 < k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, 1 / x ^ k) ≤ 1 / a ^ (k - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro hx
    have ha0 := hx.1
    linarith
  have hz := integral_zpow (a := a) (b := b) (n := -(k : ℤ)) (Or.inr ⟨by omega, h0⟩)
  have hkn : (-(k : ℤ)) + 1 = -((k - 1 : ℕ) : ℤ) := by omega
  have hkr : (-(k : ℝ)) + 1 = -((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkn
  rw [hkn, Int.cast_neg, Int.cast_natCast, hkr] at hz
  simp_rw [zpow_neg, zpow_natCast, ← one_div] at hz
  rw [hz, div_neg, ← neg_div, neg_sub]
  have hkm : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
  apply (div_le_iff₀ (by linarith)).2
  have hi : (0 : ℝ) ≤ 1 / a ^ (k - 1) := by positivity
  have hj : (0 : ℝ) ≤ 1 / b ^ (k - 1) := by have : 0 < b := ha.trans_le hab; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hkm hi, hj]

/-- Integrating a power-law envelope on a positive finite shell. -/
lemma shell_integral_le (k : ℕ) (hk : 1 < k) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : Continuous f)
    (henv : ∀ x ∈ Set.Ioo a b, f x ≤ M / x ^ k) :
    (∫ x : ℝ in a..b, f x) ≤ M / a ^ (k - 1) := by
  have hcont : ContinuousOn (fun x : ℝ => M / x ^ k) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuous_id.pow k).continuousOn ?_
    intro x hx
    exact pow_ne_zero _ (ha.trans_le hx.1).ne'
  calc
    (∫ x : ℝ in a..b, f x) ≤ ∫ x : ℝ in a..b, M / x ^ k :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab (hf.intervalIntegrable _ _)
        hcont.intervalIntegrable henv
    _ = M * ∫ x : ℝ in a..b, 1 / x ^ k := by
      simp_rw [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
    _ ≤ M / a ^ (k - 1) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (integral_inv_pow_le k hk ha hab) hM

/-- The high-zero far-square shell on the positive side. Passing `F(-x)` gives the other side. -/
theorem far_square_right (R H : ℕ) {Y A V C b : ℝ} (hY : 0 < Y) (hV : 0 < V)
    (hC : 0 < C) (hb : C * V / Y ≤ b) {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in C * V / Y..b, ‖F x * W R H x‖ ^ 2) ≤ A ^ 2 / (Y * (C * V) ^ 3) := by
  have henv (x : ℝ) (hx : x ∈ Set.Ioo (C * V / Y) b) :
      ‖F x * W R H x‖ ^ 2 ≤ (A ^ 2 / Y ^ 4) / x ^ 4 := by
    have hxpos : 0 < x := (by positivity : 0 < C * V / Y).trans hx.1
    have hf : ‖F x‖ ≤ A / (Y * x) ^ 2 := by
      simpa only [abs_of_pos hxpos] using hF.tail x (by simpa only [abs_of_pos hxpos] using hx.1)
    have hm : ‖F x * W R H x‖ ≤ ‖F x‖ := by
      simpa only [norm_mul, mul_one] using
        mul_le_mul_of_nonneg_left (norm_W_le_one R H x) (norm_nonneg (F x))
    calc
      ‖F x * W R H x‖ ^ 2 ≤ (A / (Y * x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm.trans hf) _
      _ = (A ^ 2 / Y ^ 4) / x ^ 4  := by field_simp
  have hh := shell_integral_le 4 (by omega) (by positivity) hb (by positivity)
    ((hF.continuous.mul (W_continuous R H)).norm.pow 2) henv
  exact hh.trans_eq (by norm_num only [Nat.reduceSub, div_pow]; field_simp [hY.ne', hV.ne', hC.ne'])

/-- The low-zero middle shell, where both the oscillatory decay and the geometric sum apply. -/
theorem middle_linear_right (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C b : ℝ} (hY : 0 < Y) (hV : 0 < V) (hC : 0 < C) (hA : 0 ≤ A)
    (hb : C * V / Y ≤ b) (hhalf : (R : ℝ) * b ≤ 1 / 2) (hscale : Y ≤ 32 * (R : ℝ) * H)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in C * V / Y..b, ‖F x * W R H x‖) ≤ 16 * A / (Y * (C * V) ^ 2) := by
  have hRr : 0 ≤ (R : ℝ) := by positivity
  have henv (x : ℝ) (hx : x ∈ Set.Ioo (C * V / Y) b) :
      ‖F x * W R H x‖ ≤ (16 * A / Y ^ 3) / x ^ 3 := by
    have hxpos : 0 < x := (by positivity : 0 < C * V / Y).trans hx.1
    have hf : ‖F x‖ ≤ A / (Y * x) ^ 2 := by
      simpa only [abs_of_pos hxpos] using hF.tail x (by simpa only [abs_of_pos hxpos] using hx.1)
    have hw := (norm_W_le_min R H hR hH hxpos.ne' hY
      (by rw [abs_of_pos hxpos]; exact (mul_le_mul_of_nonneg_left hx.2.le hRr).trans hhalf)
      hscale).trans (min_le_right _ _)
    rw [abs_of_pos hxpos] at hw
    calc
      ‖F x * W R H x‖ ≤ (A / (Y * x) ^ 2) * (16 / (Y * x)) := by
        rw [norm_mul]
        exact mul_le_mul hf hw (norm_nonneg _) (by positivity)
      _ = (16 * A / Y ^ 3) / x ^ 3  := by field_simp
  have hh := shell_integral_le 3 (by omega) (by positivity) hb (by positivity)
    ((hF.continuous.mul (W_continuous R H)).norm) henv
  exact hh.trans_eq (by norm_num only [Nat.reduceSub, div_pow]; field_simp [hY.ne', hV.ne', hC.ne'])

/-- The outer linear shell from `s/Y`; take `s` proportional to `H` for the low-zero bound. -/
theorem far_linear_right (R H : ℕ) {Y A V C s b : ℝ} (hY : 0 < Y) (hs : 0 < s)
    (hA : 0 ≤ A) (hr : C * V ≤ s) (hb : s / Y ≤ b)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in s / Y..b, ‖F x * W R H x‖) ≤ A / (Y * s) := by
  have henv (x : ℝ) (hx : x ∈ Set.Ioo (s / Y) b) : ‖F x * W R H x‖ ≤ (A / Y ^ 2) / x ^ 2 := by
    have hxpos : 0 < x := (by positivity : 0 < s / Y).trans hx.1
    have hf : ‖F x‖ ≤ A / (Y * x) ^ 2 := by
      have hlt : C * V / Y < x := (div_le_div_of_nonneg_right hr hY.le).trans_lt hx.1
      simpa only [abs_of_pos hxpos] using hF.tail x (by simpa only [abs_of_pos hxpos] using hlt)
    calc
      ‖F x * W R H x‖ ≤ ‖F x‖ := by
        simpa only [norm_mul, mul_one] using
          mul_le_mul_of_nonneg_left (norm_W_le_one R H x) (norm_nonneg (F x))
      _ ≤ A / (Y * x) ^ 2 := hf
      _ = (A / Y ^ 2) / x ^ 2 := by rw [mul_pow, div_div]
  have hh := shell_integral_le 2 (by omega) (by positivity) hb (by positivity)
    ((hF.continuous.mul (W_continuous R H)).norm) henv
  exact hh.trans_eq (by norm_num only [Nat.reduceSub, pow_one]; field_simp [hY.ne', hs.ne'])

/-- The low-zero central linear shell on the positive side, split at `1/Y`.
The factor `1 + 16 log(C V)` gives the paper's logarithmic loss for fixed `C`. -/
theorem central_linear_right (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C : ℝ} (hY : 0 < Y) (hV : 0 < V) (hA : 0 ≤ A) (hCV : 1 ≤ C * V)
    (hhalf : (R : ℝ) * (C * V / Y) ≤ 1 / 2) (hscale : Y ≤ 32 * (R : ℝ) * H)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in 0..C * V / Y, ‖F x * W R H x‖) ≤
      A / (Y * Real.sqrt V) * (1 + 16 * Real.log (C * V)) := by
  let q := Y⁻¹
  let r := C * V / Y
  let f : ℝ → ℝ := fun x => ‖F x * W R H x‖
  have hc : Continuous f := (hF.continuous.mul (W_continuous R H)).norm
  have hq : 0 < q := inv_pos.mpr hY
  have hqr : q ≤ r := by dsimp [q, r]; rw [← one_div]; exact div_le_div_of_nonneg_right hCV hY.le
  have hd : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have hsmall : (∫ x : ℝ in 0..q, f x) ≤ (A / Real.sqrt V) * q := by
    calc
      (∫ x : ℝ in 0..q, f x) ≤ ∫ _ : ℝ in 0..q, A / Real.sqrt V := by
        apply intervalIntegral.integral_mono_on hq.le (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro x _
        dsimp [f]
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hF.uniform x) (norm_W_le_one R H x)
          (norm_nonneg _) (div_nonneg hA hd.le)
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  let M := 16 * A / (Y * Real.sqrt V)
  have hcontM : ContinuousOn (fun x : ℝ => M / x) (Set.uIcc q r) := by
    rw [Set.uIcc_of_le hqr]
    exact continuousOn_const.div continuousOn_id (fun x hx => (hq.trans_le hx.1).ne')
  have hlarge : (∫ x : ℝ in q..r, f x) ≤ M * Real.log (C * V) := by
    calc
      (∫ x : ℝ in q..r, f x) ≤ ∫ x : ℝ in q..r, M / x := by
        apply intervalIntegral.integral_mono_on hqr (hc.intervalIntegrable _ _) hcontM.intervalIntegrable
        intro x hx
        have hxpos := hq.trans_le hx.1
        have hw := (norm_W_le_min R H hR hH hxpos.ne' hY
          (by rw [abs_of_pos hxpos]; exact (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans hhalf)
          hscale).trans (min_le_right _ _)
        rw [abs_of_pos hxpos] at hw
        dsimp [f]
        rw [norm_mul]
        calc ‖F x‖ * ‖W R H x‖ ≤ (A / Real.sqrt V) * (16 / (Y * x)) :=
              mul_le_mul (hF.uniform x) hw (norm_nonneg _) (by positivity)
          _ = M / x := by dsimp [M]; field_simp
      _ = M * Real.log (C * V) := by
        rw [show (∫ x : ℝ in q..r, M / x) = M * (∫ x : ℝ in q..r, 1 / x) by
          simp_rw [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul] ]
        rw [integral_one_div_of_pos hq (hq.trans_le hqr)]
        congr 2
        dsimp [r, q]
        field_simp [hY.ne']
  change (∫ x : ℝ in 0..r, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 q)
    (hc.intervalIntegrable q r)]
  exact (add_le_add hsmall hlarge).trans_eq (by dsimp [q, M]; ring)

/-- Coefficient integrals with an interval-integrable product and a multiplier bounded by one.
A character and the cutoffs in the paper can be put into the multiplier. -/
theorem coefficient_le_linear (R H : ℕ) {a b : ℝ} (hab : a ≤ b)
    {F G : ℝ → ℂ} (hF : Continuous F) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hi : IntervalIntegrable (fun x => F x * W R H x * G x) volume a b) :
    ‖∫ x : ℝ in a..b, F x * W R H x * G x‖ ≤ ∫ x : ℝ in a..b, ‖F x * W R H x‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  apply intervalIntegral.integral_mono_on hab hi.norm
    ((hF.mul (W_continuous R H)).norm.intervalIntegrable _ _)
  intro x _
  change ‖F x * W R H x * G x‖ ≤ ‖F x * W R H x‖
  simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hG x) (norm_nonneg (F x * W R H x))

lemma norm_W_neg (R H : ℕ) (x : ℝ) : ‖W R H (-x)‖ = ‖W R H x‖ := by
  simp only [W, kernel, mul_neg, norm_div, Complex.norm_natCast]
  rw [show (∑ v ∈ range H, phase v (-((R : ℝ) * x))) =
    (starRingEnd ℂ) (∑ v ∈ range H, phase v ((R : ℝ) * x)) by
      rw [map_sum]
      apply sum_congr rfl
      intro v _
      rw [phase_conj]
      unfold phase
      push_cast
      congr 1
      ring]
  rw [Complex.norm_conj]

lemma OscillatoryEnvelope.reflect {Y A V C : ℝ} {F : ℝ → ℂ} (h : OscillatoryEnvelope Y A V C F) :
    OscillatoryEnvelope Y A V C (fun x => F (-x)) :=
  ⟨h.continuous.comp continuous_neg, fun x => h.uniform (-x), fun x hx => by
    simpa only [abs_neg] using h.tail (-x) (by simpa only [abs_neg] using hx)⟩

/-- Second moment for one high zero, over the full symmetric parity window. -/
theorem high_zero_square (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C b : ℝ} (hY : 0 < Y) (hA : 0 ≤ A) (hV : 1 ≤ V) (hC : 1 ≤ C)
    (hhi : Real.sqrt (H : ℝ) ≤ V) (hb : C * V / Y ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in -b..b, ‖F x * W R H x‖ ^ 2) ≤ A ^ 2 / Y * ((34 + 2 * C) / Real.sqrt (H : ℝ)) := by
  let r := C * V / Y
  let f : ℝ → ℝ := fun x => ‖F x * W R H x‖ ^ 2
  have hc : Continuous f := (hF.continuous.mul (W_continuous R H)).norm.pow 2
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C := by linarith
  have hs := central_square R H hR hH hY hV0 hC0.le hA hscale hF
  have hright := far_square_right R H hY hV0 hC0 hb hF
  have hleft := far_square_right R H hY hV0 hC0 hb hF.reflect
  change (∫ x : ℝ in r..b, ‖F (-x) * W R H x‖ ^ 2) ≤ _ at hleft
  have hleft' : (∫ x : ℝ in -b..-r, f x) ≤ A ^ 2 / (Y * (C * V) ^ 3) := by
    rw [← intervalIntegral.integral_comp_neg f (a := r) (b := b)]
    simpa only [f, norm_mul, norm_W_neg] using hleft
  change (∫ x : ℝ in -b..b, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-b) (-r))
    (hc.intervalIntegrable (-r) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) r)
      (hc.intervalIntegrable r b)]
  refine (add_le_add hleft' (add_le_add hs hright)).trans ?_
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hS0 : 0 < Real.sqrt (H : ℝ) := by positivity
  have hSV : 1 / V ≤ 1 / Real.sqrt (H : ℝ) := one_div_le_one_div_of_le hS0 hhi
  have hSH : 1 / (H : ℝ) ≤ 1 / Real.sqrt (H : ℝ) :=
    one_div_le_one_div_of_le hS0 (Real.sqrt_le_self_iff.2 (.inr hH1))
  have hCV : V ≤ C * V := by simpa using mul_le_mul_of_nonneg_right hC hV0.le
  have hCV' : V ≤ (C * V) ^ 3 := hCV.trans (le_self_pow₀ (hV.trans hCV) (by norm_num))
  have htail := one_div_le_one_div_of_le hS0 (hhi.trans hCV')
  have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSV (by norm_num : (0 : ℝ) ≤ 32))
    (mul_le_mul_of_nonneg_left hSH (by positivity : 0 ≤ 2 * C)))
    (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2))
  calc
    A ^ 2 / (Y * (C * V) ^ 3) + (A ^ 2 * (32 / V + 2 * C / (H : ℝ)) / Y + A ^ 2 / (Y * (C * V) ^ 3))
        = A ^ 2 / Y * (32 * (1 / V) + 2 * C * (1 / (H : ℝ)) + 2 * (1 / (C * V) ^ 3)) := by ring
    _ ≤ A ^ 2 / Y * ((34 + 2 * C) / Real.sqrt (H : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hh.trans_eq (by ring)

/-- Linear integral for one low zero, first on the positive half of a symmetric window. -/
theorem low_zero_linear_right (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C b : ℝ} (hY : 0 < Y) (hV : 0 < V) (hC : 0 < C) (hA : 0 ≤ A)
    (hCV : 1 ≤ C * V) (hCH : C * V ≤ H) (hb : (H : ℝ) / Y ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (hscale' : 16 * (R : ℝ) * H ≤ Y)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in 0..b, ‖F x * W R H x‖) ≤ A / Y *
      ((1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2 + 1 / (H : ℝ)) := by
  let r := C * V / Y
  let s := (H : ℝ) / Y
  let f : ℝ → ℝ := fun x => ‖F x * W R H x‖
  have hRr : (0 : ℝ) ≤ R := by positivity
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hc : Continuous f := (hF.continuous.mul (W_continuous R H)).norm
  have hrs : r ≤ s := div_le_div_of_nonneg_right hCH hY.le
  have hhalf : (R : ℝ) * s ≤ 1 / 2 := by
    dsimp [s]
    rw [← mul_div_assoc, div_le_iff₀ hY]
    linarith only [hscale', mul_nonneg hRr hHr.le]
  have hhalf' := (mul_le_mul_of_nonneg_left hrs hRr).trans hhalf
  have hnear := central_linear_right R H hR hH hY hV hA hCV hhalf' hscale hF
  have hmid := middle_linear_right R H hR hH hY hV hC hA hrs hhalf hscale hF
  have hfar := far_linear_right R H hY hHr hA hCH hb hF
  change (∫ x : ℝ in 0..b, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
    (hc.intervalIntegrable r b),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable r s)
      (hc.intervalIntegrable s b)]
  exact (add_le_add hnear (add_le_add hmid hfar)).trans_eq (by ring)

/-- Symmetric low-zero linear bound. It bounds each Fourier coefficient via `coefficient_le_linear`. -/
theorem low_zero_linear (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C b : ℝ} (hY : 0 < Y) (hV : 0 < V) (hC : 0 < C) (hA : 0 ≤ A)
    (hCV : 1 ≤ C * V) (hCH : C * V ≤ H) (hb : (H : ℝ) / Y ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (hscale' : 16 * (R : ℝ) * H ≤ Y)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in -b..b, ‖F x * W R H x‖) ≤ 2 * (A / Y) *
      ((1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2 + 1 / (H : ℝ)) := by
  let f : ℝ → ℝ := fun x => ‖F x * W R H x‖
  have hc : Continuous f := (hF.continuous.mul (W_continuous R H)).norm
  have hr := low_zero_linear_right R H hR hH hY hV hC hA hCV hCH hb hscale hscale' hF
  have hl := low_zero_linear_right R H hR hH hY hV hC hA hCV hCH hb hscale hscale' hF.reflect
  have hl' : (∫ x : ℝ in -b..0, f x) ≤ A / Y *
      ((1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2 + 1 / (H : ℝ)) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg f (a := 0) (b := b)]
    simpa only [f, norm_mul, norm_W_neg] using hl
  change (∫ x : ℝ in -b..b, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-b) 0)
    (hc.intervalIntegrable 0 b)]
  exact (add_le_add hl' hr).trans_eq (by ring)

private lemma integral_to_window {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {a b B : ℝ} (hab : a ≤ b) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (∫ x in a..b, f x) ≤ ∫ x in -B..B, f x :=
  intervalIntegral.integral_mono_interval ((neg_le_neg ha).trans (neg_abs_le a)) hab
    ((le_abs_self b).trans hb) (by filter_upwards with x; exact h0 x) (hf.intervalIntegrable _ _)

/-- High-zero bound on any clipped interval; the integration radius need not reach the outer shell. -/
theorem high_zero_square_on (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C a b : ℝ} (hY : 0 < Y) (hA : 0 ≤ A) (hV : 1 ≤ V) (hC : 1 ≤ C)
    (hhi : Real.sqrt (H : ℝ) ≤ V) (hab : a ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in a..b, ‖F x * W R H x‖ ^ 2) ≤ A ^ 2 / Y * ((34 + 2 * C) / Real.sqrt (H : ℝ)) := by
  let B := max (max |a| |b|) (C * V / Y)
  have h1 : |a| ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |b| ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  exact (integral_to_window ((hF.continuous.mul (W_continuous R H)).norm.pow 2)
    (fun x => sq_nonneg _) hab h1 h2).trans
      (high_zero_square R H hR hH hY hA hV hC hhi (le_max_right _ _) hscale hF)

/-- Low-zero linear bound on any clipped interval. The conditions `V ≤ √H` and `C ≤ √H`
are precisely what put the full central shell in the range of the geometric-sum estimate. -/
theorem low_zero_linear_on (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C a b : ℝ} (hY : 0 < Y) (hV : 1 ≤ V) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hlo : V ≤ Real.sqrt (H : ℝ)) (hlarge : C ≤ Real.sqrt (H : ℝ)) (hab : a ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (hscale' : 16 * (R : ℝ) * H ≤ Y)
    {F : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) :
    (∫ x : ℝ in a..b, ‖F x * W R H x‖) ≤ 2 * (A / Y) *
      ((1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2 + 1 / (H : ℝ)) := by
  let B := max (max |a| |b|) ((H : ℝ) / Y)
  have h1 : |a| ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |b| ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hCH : C * V ≤ H := by
    have hp := mul_le_mul hlarge hlo (by linarith : 0 ≤ V) (Real.sqrt_nonneg (H : ℝ))
    rw [← pow_two, Real.sq_sqrt (by positivity)] at hp
    exact hp
  have hCV : 1 ≤ C * V := one_le_mul_of_one_le_of_one_le hC hV
  exact (integral_to_window ((hF.continuous.mul (W_continuous R H)).norm)
    (fun x => norm_nonneg _) hab h1 h2).trans
      (low_zero_linear R H hR hH hY (by linarith) (by linarith) hA hCV hCH
        (le_max_right _ _) hscale hscale' hF)

/-- Weighted finite second-moment assembly. The high-zero amplitude sum from the log-free
estimate can be substituted for `∑ p`; there is no factor equal to the number of zeros. -/
theorem square_sum_le_of_weighted {ι : Type*} (s : Finset ι) (p : ι → ℝ) (F : ι → ℝ → ℂ)
    {a b K : ℝ} (hab : a ≤ b) (hp : ∀ i ∈ s, 0 < p i)
    (hF : ∀ i ∈ s, Continuous (F i))
    (henergy : ∀ i ∈ s, (∫ x : ℝ in a..b, ‖F i x‖ ^ 2) ≤ (p i) ^ 2 * K) :
    (∫ x : ℝ in a..b, ‖∑ i ∈ s, F i x‖ ^ 2) ≤ (∑ i ∈ s, p i) ^ 2 * K := by
  let P := ∑ i ∈ s, p i
  have hP : 0 ≤ P := sum_nonneg (fun i hi => (hp i hi).le)
  have hpoint (x : ℝ) : ‖∑ i ∈ s, F i x‖ ^ 2 ≤ P * ∑ i ∈ s, ‖F i x‖ ^ 2 / p i := by
    have he (i : ι) (hi : i ∈ s) : Real.sqrt (p i) * (‖F i x‖ / Real.sqrt (p i)) = ‖F i x‖ := by
      have hne := (Real.sqrt_pos.2 (hp i hi)).ne'
      field_simp
    have ha (i : ι) (hi : i ∈ s) : (Real.sqrt (p i)) ^ 2 = p i := Real.sq_sqrt (hp i hi).le
    have hb (i : ι) (hi : i ∈ s) : (‖F i x‖ / Real.sqrt (p i)) ^ 2 = ‖F i x‖ ^ 2 / p i := by
      rw [div_pow, ha i hi]
    have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
      (fun i => ‖F i x‖ / Real.sqrt (p i))
    rw [sum_congr rfl he, sum_congr rfl ha, sum_congr rfl hb] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans hcs
  have hcont (i : ι) (hi : i ∈ s) : Continuous (fun x => ‖F i x‖ ^ 2 / p i) :=
    (((hF i hi).norm).pow 2).div_const _
  have hf := (continuous_finsetSum _ hF).norm.pow 2
  have hg : Continuous (fun x : ℝ => P * ∑ i ∈ s, ‖F i x‖ ^ 2 / p i) :=
    continuous_const.mul (continuous_finsetSum _ hcont)
  calc
    (∫ x : ℝ in a..b, ‖∑ i ∈ s, F i x‖ ^ 2) ≤ ∫ x : ℝ in a..b, P * ∑ i ∈ s, ‖F i x‖ ^ 2 / p i := by
      exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
        (fun x _ => hpoint x)
    _ = P * ∑ i ∈ s, (∫ x : ℝ in a..b, ‖F i x‖ ^ 2) / p i := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_div]
      · exact fun i hi => (hcont i hi).intervalIntegrable _ _
    _ ≤ P * ∑ i ∈ s, p i * K := by
      apply mul_le_mul_of_nonneg_left _ hP
      apply sum_le_sum
      intro i hi
      apply (div_le_iff₀ (hp i hi)).2
      calc (∫ x : ℝ in a..b, ‖F i x‖ ^ 2) ≤ p i ^ 2 * K := henergy i hi
        _ = (p i * K) * p i := by ring
    _ = P ^ 2 * K := by rw [← sum_mul]; ring

/-- High-zero assembly with a uniform log-free amplitude budget `M`. In applications
`p i = Y^(σᵢ-1)` and `Y * p i` is the single-zero amplitude. -/
theorem high_zeros_square_on {ι : Type*} (s : Finset ι) (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y C a b M : ℝ} (hY : 0 < Y) (hC : 1 ≤ C) (hab : a ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (p V : ι → ℝ) (F : ι → ℝ → ℂ)
    (hp : ∀ i ∈ s, 0 < p i) (hM : ∑ i ∈ s, p i ≤ M)
    (hV : ∀ i ∈ s, 1 ≤ V i ∧ Real.sqrt (H : ℝ) ≤ V i)
    (hF : ∀ i ∈ s, OscillatoryEnvelope Y (Y * p i) (V i) C (F i)) :
    (∫ x : ℝ in a..b, ‖∑ i ∈ s, F i x * W R H x‖ ^ 2) ≤
      M ^ 2 * (Y * ((34 + 2 * C) / Real.sqrt (H : ℝ))) := by
  refine (square_sum_le_of_weighted s p (fun i x => F i x * W R H x)
    (K := Y * ((34 + 2 * C) / Real.sqrt (H : ℝ))) hab hp
    (fun i hi => (hF i hi).continuous.mul (W_continuous R H)) (fun i hi => ?_)).trans ?_
  · have hh := high_zero_square_on R H hR hH hY (mul_nonneg hY.le (hp i hi).le)
      (hV i hi).1 hC (hV i hi).2 hab hscale (hF i hi)
    exact hh.trans_eq (by field_simp [hY.ne'])
  · apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun i hi => (hp i hi).le) hM 2)
    have hC0 : 0 ≤ C := by linarith
    positivity

/-- Coefficientwise loss from one low zero, allowing the bounded multipliers of Step 5. -/
theorem low_zero_coefficient_on (R H : ℕ) (hR : 0 < R) (hH : 0 < H)
    {Y A V C a b : ℝ} (hY : 0 < Y) (hV : 1 ≤ V) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hlo : V ≤ Real.sqrt (H : ℝ)) (hlarge : C ≤ Real.sqrt (H : ℝ)) (hab : a ≤ b)
    (hscale : Y ≤ 32 * (R : ℝ) * H) (hscale' : 16 * (R : ℝ) * H ≤ Y)
    {F G : ℝ → ℂ} (hF : OscillatoryEnvelope Y A V C F) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hi : IntervalIntegrable (fun x => F x * W R H x * G x) volume a b) :
    ‖∫ x : ℝ in a..b, F x * W R H x * G x‖ ≤ 2 * (A / Y) *
      ((1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2 + 1 / (H : ℝ)) :=
  (coefficient_le_linear R H hab hF.continuous hG hi).trans
    (low_zero_linear_on R H hR hH hY hV hC hA hlo hlarge hab hscale hscale' hF)

open Filter in
/-- The `V`-dependent part of the low-zero envelope tends to zero. -/
theorem low_zero_shape_tendsto (C : ℝ) (hC : 0 < C) :
    Tendsto (fun V : ℝ => (1 + 16 * Real.log (C * V)) / Real.sqrt V + 16 / (C * V) ^ 2)
      atTop (nhds 0) := by
  have hi : Tendsto (fun V : ℝ => (Real.sqrt V)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hl : Tendsto (fun V : ℝ => Real.log V / Real.sqrt V) atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have ht : Tendsto (fun V : ℝ => ((C * V) ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (Tendsto.const_mul_atTop hC (tendsto_id (α := ℝ))))
  have h := ((hi.const_mul (1 + 16 * Real.log C)).add (hl.const_mul 16)).add (ht.const_mul 16)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  simp only [Real.log_mul hC.ne' hv.ne']
  ring

open Filter in
/-- Summing the intermediate low zeros costs at most `1/4` once the height and block cutoffs
are large, assuming the uniform log-free amplitude bound and the single-zero coefficient bound. -/
theorem intermediate_zero_coefficients_small {ι : Type*} (C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ V₀ H₀ : ℝ, ∀ (H : ℝ), H₀ ≤ H → ∀ (s : Finset ι) (p V : ι → ℝ) (z : ι → ℂ),
      (∀ i ∈ s, 0 ≤ p i) → (∑ i ∈ s, p i) ≤ M → (∀ i ∈ s, V₀ ≤ V i) →
      (∀ i ∈ s, ‖z i‖ ≤ 2 * p i *
        ((1 + 16 * Real.log (C * V i)) / Real.sqrt (V i) + 16 / (C * V i) ^ 2 + 1 / H)) →
      ‖∑ i ∈ s, z i‖ ≤ 1 / 4 := by
  let ε := 1 / (16 * (M + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.1
    ((low_zero_shape_tendsto C hC).eventually (eventually_le_nhds he))
  have hi : Tendsto (fun H : ℝ => 1 / H) atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (hi.eventually (eventually_le_nhds he))
  refine ⟨V₀, H₀, ?_⟩
  intro H hH s p V z hp hbudget hV hz
  have hterm (i : ι) (hi : i ∈ s) : ‖z i‖ ≤ (4 * ε) * p i := by
    have hbound := add_le_add (hV₀ _ (hV i hi)) (hH₀ _ hH)
    have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * p i by positivity [hp i hi])
    exact (hz i hi).trans (hh.trans_eq (by ring))
  calc
    ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (4 * ε) * p i := sum_le_sum hterm
    _ ≤ (4 * ε) * M := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ ≤ 1 / 4 := by
      dsimp [ε]
      have hd : 0 < 16 * (M + 1) := by positivity
      rw [show 4 * (1 / (16 * (M + 1))) * M = (4 * M) / (16 * (M + 1)) by ring]
      apply (div_le_iff₀ hd).2
      linarith

open Filter in
/-- The bounded-height part costs at most `1/4` for sufficiently large `Y` once a uniform
positive zero-free gap, finite zero count, and a coefficient bound are supplied. -/
theorem bounded_zero_coefficients_small {ι : Type*} (δ B : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (s : Finset ι) (z : ι → ℂ),
      s.card ≤ N → (∀ i ∈ s, ‖z i‖ ≤ B * Y ^ (-δ)) → ‖∑ i ∈ s, z i‖ ≤ 1 / 4 := by
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul ((N : ℝ) * B)
  have h0 : Tendsto (fun Y : ℝ => ((N : ℝ) * B) * Y ^ (-δ)) atTop (nhds 0) := by simpa using ht
  filter_upwards [h0.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with Y hY
  intro s z hN hz
  by_cases h : s.Nonempty
  · obtain ⟨i, hi⟩ := h
    have hpos : 0 ≤ B * Y ^ (-δ) := (norm_nonneg (z i)).trans (hz i hi)
    calc
      ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, B * Y ^ (-δ) := sum_le_sum hz
      _ ≤ (N : ℝ) * (B * Y ^ (-δ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hpos
      _ ≤ 1 / 4 := by simpa only [mul_assoc] using hY
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end E8.ParityArc
