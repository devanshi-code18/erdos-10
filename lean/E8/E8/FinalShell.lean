import E8.CircleReduction
import E8.ShellScales

/-!
# Uniform local estimates imply the growing-budget exceptional count

The remaining analytic input is uniform in the shell scale and the budget. Neither the
ambient counting cutoff `X` nor the natural shell endpoint `N` appears in that input.
All floors, scale guards, the actual weighted circle function, and the passage to the
global count are fixed here. This is a conditional assembly, not a proof of Theorem 6.1
from its literature inputs alone.
-/

namespace E8.FinalShell

open E8.Assembly E8.Assembly.ShiftKernel
open MeasureTheory Filter

noncomputable section

/-- The exact major-arc denominator cutoff. -/
def paperP (Y : ℝ) : ℝ := Y ^ (3 / 50 : ℝ)

/-- The exact height cutoff in the explicit formula. -/
def paperT (Y : ℝ) : ℝ := Y ^ (79 / 500 : ℝ)

/-- Arithmetic guards used by the major/minor arcs, explicit formula, and high-set lemmas. -/
structure ArcGuards (Y : ℝ) : Prop where
  log_min : 4000 ≤ Real.log Y
  p_pos : 0 < paperP Y
  disjoint : 8 * paperP Y ^ 2 < Y
  beta_width : 8 * paperP Y ≤ Y
  height_min : 2 ≤ paperT Y
  height_max : paperT Y ≤ Y / 2
  p_le_t : paperP Y ≤ paperT Y
  density_height : (⌈2 * paperT Y⌉₊ : ℝ) ≤ Y ^ (4 / 25 : ℝ)

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]

/-- The stated logarithmic guard suffices for all arc sizes, including the rounded
log-free-density cutoff `⌈2T⌉`. -/
theorem arcGuards_of_log {Y : ℝ} (hY : 0 < Y) (hlog : 4000 ≤ Real.log Y) : ArcGuards Y := by
  have hp : 0 < paperP Y := by unfold paperP; positivity
  have ht : 0 < paperT Y := by unfold paperT; positivity
  have hpLog : Real.log (paperP Y) = (3 / 50 : ℝ) * Real.log Y := Real.log_rpow hY _
  have htLog : Real.log (paperT Y) = (79 / 500 : ℝ) * Real.log Y := Real.log_rpow hY _
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [log_two_le_one]
  have h3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ))]
  have hroot : 3 ≤ Y ^ (1 / 500 : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
    rw [Real.log_rpow hY]
    linarith
  refine ⟨hlog, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (by positivity) hY).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hpLog]
    linarith
  · apply (Real.log_le_log_iff (by positivity) hY).mp
    rw [Real.log_mul (by norm_num) hp.ne', hpLog]
    linarith
  · apply (Real.log_le_log_iff (by norm_num) ht).mp
    rw [htLog]
    linarith [log_two_le_one]
  · apply (Real.log_le_log_iff ht (by positivity)).mp
    rw [Real.log_div hY.ne' (by norm_num), htLog]
    linarith [log_two_le_one]
  · apply (Real.log_le_log_iff hp ht).mp
    rw [hpLog, htLog]
    linarith
  · have ht3 : 3 ≤ paperT Y := by
      apply (Real.log_le_log_iff (by norm_num) ht).mp
      rw [htLog]
      linarith
    calc
      _ ≤ 2 * paperT Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 3 * paperT Y := by linarith
      _ ≤ Y ^ (1 / 500 : ℝ) * paperT Y := mul_le_mul_of_nonneg_right hroot ht.le
      _ = _ := by
        unfold paperT
        rw [← Real.rpow_add hY]
        congr 1
        norm_num

/-- An explicit ambient cutoff: even the lowest retained shell meets the analytic
threshold `Y₀` and the arithmetic guard `log Y ≥ 4000`. -/
def globalCutoff (Y₀ : ℝ) : ℝ :=
  Real.exp ((100 / 99 : ℝ) * (max 4000 (Real.log (max 1 Y₀)) + Real.log 2))

lemma exp42_le_globalCutoff (Y₀ : ℝ) : Real.exp 42 ≤ globalCutoff Y₀ := by
  apply Real.exp_le_exp.mpr
  have hm := le_max_left (4000 : ℝ) (Real.log (max 1 Y₀))
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

lemma one_lt_globalCutoff (Y₀ : ℝ) : 1 < globalCutoff Y₀ := by
  have h : (1 : ℝ) < Real.exp 42 := by simp
  exact h.trans_le (exp42_le_globalCutoff Y₀)

/-- Guard all retained shells under one ambient threshold, independently of the budget. -/
theorem retainedScale_guards {X Y Y₀ : ℝ} (hX : globalCutoff Y₀ ≤ X)
    (hretained : X ^ (99 / 100 : ℝ) / 2 ≤ Y) : Y₀ ≤ Y ∧ ArcGuards Y := by
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one ((one_lt_globalCutoff Y₀).le.trans hX)
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hretained
  have hm : 0 < max 1 Y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht : (100 / 99 : ℝ) * (max 4000 (Real.log (max 1 Y₀)) + Real.log 2) ≤ Real.log X := by
    simpa [globalCutoff] using Real.log_le_log (Real.exp_pos _) hX
  have hlog : max 4000 (Real.log (max 1 Y₀)) ≤ Real.log Y := by
    linarith [dyadic_log_lower hXp hretained]
  have hmin : 4000 ≤ Real.log Y := (le_max_left _ _).trans hlog
  have hYge : max 1 Y₀ ≤ Y := (Real.log_le_log_iff hm hY).mp ((le_max_right _ _).trans hlog)
  exact ⟨(le_max_right _ _).trans hYge, arcGuards_of_log hY hmin⟩

/-- The exact `L` and `d` are built in; no freedom to select another kernel in the
analytic estimate. -/
def exactFull (w : ℝ → ℝ) (k : ℕ) (Y : ℝ) : CircleL2 :=
  weightedFull Y w (E8.Romanoff.paperLength Y (longBudget k)) (longBudget k)
    (blockBits k) (blockBits k) (E8.ShellScales.highExponent Y (blockBits k))

/-- The actual local estimate after combining the analytic pieces: all Fourier
coefficients of the removed function are bounded by `1/2`, and the corrected function
has the four-term energy bound. The energy constant is independent of `Y` and `k`. -/
def ShellEnergy (w : ℝ → ℝ) (C : ℝ) (k : ℕ) (Y : ℝ) : Prop :=
  ∃ low : CircleL2, (∀ n : ℤ, ‖fourierCoeff (⇑low) n‖ ≤ 1 / 2) ∧
    ‖exactFull w k Y - low‖ ^ 2 ≤ C * Y * loss k Y

/-- Alternate local input before summing the four squared norms. -/
def ShellPieces (w : ℝ → ℝ) (C : ℝ) (k : ℕ) (Y : ℝ) : Prop :=
  ∃ low : CircleL2, (∀ n : ℤ, ‖fourierCoeff (⇑low) n‖ ≤ 1 / 2) ∧
    Nonempty (WeightedPieces k Y C (exactFull w k Y - low))

lemma ShellPieces.toEnergy {w : ℝ → ℝ} {C Y : ℝ} {k : ℕ}
    (h : ShellPieces w C k Y) : ShellEnergy w (4 * C) k Y := by
  obtain ⟨low, hlo, ⟨pieces⟩⟩ := h
  exact ⟨low, hlo, pieces.norm_sq_le⟩

/-- A uniform shell estimate for all `Y ≥ Y₀`, all `k ≥ 3` with `blockBits k ≥ B₀`,
and the explicit size guards. `ShellScales.Bounds` includes `h ≤ 1.1 log Y` and
`blockBits k ≤ 0.4 log Y`. The guards are proved for retained shells by this module. -/
def UniformShellEnergy (w : ℝ → ℝ) (C Y₀ : ℝ) (B₀ : ℕ) : Prop :=
  ∀ (Y : ℝ) (k : ℕ), Y₀ ≤ Y → 3 ≤ k → B₀ ≤ blockBits k →
    E8.ShellScales.Bounds k Y → ArcGuards Y → ShellEnergy w C k Y

/-- Uniform input in the form of the four weighted pieces. -/
def UniformShellPieces (w : ℝ → ℝ) (C Y₀ : ℝ) (B₀ : ℕ) : Prop :=
  ∀ (Y : ℝ) (k : ℕ), Y₀ ≤ Y → 3 ≤ k → B₀ ≤ blockBits k →
    E8.ShellScales.Bounds k Y → ArcGuards Y → ShellPieces w C k Y

lemma UniformShellPieces.toEnergy {w : ℝ → ℝ} {C Y₀ : ℝ} {B₀ : ℕ}
    (h : UniformShellPieces w C Y₀ B₀) : UniformShellEnergy w (4 * C) Y₀ B₀ :=
  fun Y k hY hk hb hs ha => (h Y k hY hk hb hs ha).toEnergy

/-- The full coefficient and Parseval/Bessel facts are supplied by the checked concrete
kernel, not assumed in the uniform analytic estimate. -/
theorem ShellEnergy.toLocalVariance {w : ℝ → ℝ} {C Y : ℝ} {k N : ℕ}
    (hk : 3 ≤ k) (s : E8.ShellScales.Bounds k Y)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1) (e : ShellEnergy w C k Y) :
    LocalVariance k N Y C := by
  obtain ⟨low, hlow, hen⟩ := e
  have hY : 0 < Y := by linarith [s.shell_large]
  have hf := weightedFull_coeff_on_oddShell (N := N) hY (by omega : 1 ≤ k)
    s.length_pos s.high_exponent_pos s.long_span s.low_span s.high_span_upper hw
  exact localVariance_of_circleL2 (exactFull w k Y) low hf (fun n _ => hlow n) hen

/-- Number of positive integer exceptions up to the real cutoff `X`. -/
def exceptionalCount (k : ℕ) (X : ℝ) : ℕ := (bad k ⌊X⌋₊).card

/-- The explicit counting constant, including budgets below the analytic threshold. -/
def countingConstant (C : ℝ) (B₀ : ℕ) : ℝ :=
  2 * (4 * C * Real.exp (1 / 8) + 1) + Real.exp (((25 * B₀ + 1 : ℕ) : ℝ) / 200)

def GlobalExceptionalBound (K X₀ : ℝ) : Prop :=
  ∀ (X : ℝ) (k : ℕ), X₀ ≤ X → 3 ≤ k → (k : ℝ) ≤ Real.log X →
    (exceptionalCount k X : ℝ) ≤ K * X * Real.exp (-(k : ℝ) / 200)

/-- Conditional shell-to-global estimate with explicit constants. -/
theorem exceptional_count_explicit {w : ℝ → ℝ} {C Y₀ : ℝ} {B₀ : ℕ} (hC : 0 ≤ C)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1) (hShell : UniformShellEnergy w C Y₀ B₀) :
    GlobalExceptionalBound (countingConstant C B₀) (globalCutoff Y₀) := by
  have hLocal (X : ℝ) (k N : ℕ) (hX₀ : globalCutoff Y₀ ≤ X) (_hX : 0 < X)
      (hk : 3 ≤ k) (hK : 25 * B₀ + 1 ≤ k) (hkX : (k : ℝ) ≤ Real.log X)
      (hNX : (N : ℝ) ≤ X) (hcut : X ^ (99 / 100 : ℝ) ≤ (N : ℝ)) :
      LocalVariance k N ((N : ℝ) / 2) C := by
    have hb : B₀ ≤ blockBits k := by unfold blockBits; omega
    have h42 := (exp42_le_globalCutoff Y₀).trans hX₀
    obtain ⟨hret, _, hs⟩ := E8.ShellScales.dyadic_bounds_of_largeX h42 hk hkX hNX hcut
    obtain ⟨hy, ha⟩ := retainedScale_guards hX₀ hret
    exact (hShell _ k hy hk hb hs ha).toLocalVariance hk hs hw
  intro X k hX₀ hk hkX
  have hXp : 0 < X := lt_of_lt_of_le zero_lt_one ((one_lt_globalCutoff Y₀).le.trans hX₀)
  exact exceptional_bound_of_localVariance hC (25 * B₀ + 1) hLocal X k hX₀ hXp hk hkX

/-- Existence form of the uniform exceptional count, conditional on the local energy estimate. -/
theorem exceptional_count {w : ℝ → ℝ} {C Y₀ : ℝ} {B₀ : ℕ} (hC : 0 ≤ C)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1) (hShell : UniformShellEnergy w C Y₀ B₀) :
    ∃ K > 0, ∃ X₀ > 1, GlobalExceptionalBound K X₀ := by
  refine ⟨countingConstant C B₀, ?_, globalCutoff Y₀, one_lt_globalCutoff _,
    exceptional_count_explicit hC hw hShell⟩
  unfold countingConstant
  positivity

/-- Use the uniform four-piece analytic estimate without a separate norm-summing step. -/
theorem exceptional_count_of_pieces {w : ℝ → ℝ} {C Y₀ : ℝ} {B₀ : ℕ} (hC : 0 ≤ C)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1) (hShell : UniformShellPieces w C Y₀ B₀) :
    ∃ K > 0, ∃ X₀ > 1, GlobalExceptionalBound K X₀ :=
  exceptional_count (by positivity) hw hShell.toEnergy

/-- For a logarithmic-logarithmic budget, the uniform count has the stated polylogarithmic saving. -/
theorem GlobalExceptionalBound.polylog {K X₀ : ℝ} (H : GlobalExceptionalBound K X₀) (hK : 0 ≤ K)
    {X A : ℝ} {k : ℕ} (hX : 1 < X) (hX₀ : X₀ ≤ X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hBudget : 200 * A * Real.log (Real.log X) ≤ (k : ℝ)) :
    (exceptionalCount k X : ℝ) ≤ K * X / (Real.log X) ^ A := by
  calc
    _ ≤ K * X * Real.exp (-(k : ℝ) / 200) := H X k hX₀ hk hkX
    _ ≤ K * X * (Real.log X) ^ (-A) :=
      mul_le_mul_of_nonneg_left (decay_le_log_rpow hX hBudget) (by positivity)
    _ = _ := by rw [Real.rpow_neg (Real.log_pos hX).le, div_eq_mul_inv]

/-- A proportional logarithmic budget gives the paper's power saving. -/
theorem GlobalExceptionalBound.power {K X₀ : ℝ} (H : GlobalExceptionalBound K X₀) (hK : 0 ≤ K)
    {X a : ℝ} {k : ℕ} (hX : 0 < X) (hX₀ : X₀ ≤ X) (hk : 3 ≤ k)
    (hkX : (k : ℝ) ≤ Real.log X) (hBudget : a * Real.log X ≤ (k : ℝ)) :
    (exceptionalCount k X : ℝ) ≤ K * X ^ (1 - a / 200 : ℝ) := by
  calc
    _ ≤ K * X * Real.exp (-(k : ℝ) / 200) := H X k hX₀ hk hkX
    _ = K * (X * Real.exp (-(k : ℝ) / 200)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (X_mul_decay_le_power hX hBudget) hK

/-- For a fixed budget the count divided by `X` is eventually bounded at the same rate. -/
theorem GlobalExceptionalBound.eventual_ratio {K X₀ : ℝ} (H : GlobalExceptionalBound K X₀)
    {k : ℕ} (hk : 3 ≤ k) : ∀ᶠ X : ℝ in atTop,
    (exceptionalCount k X : ℝ) / X ≤ K * Real.exp (-(k : ℝ) / 200) := by
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (k : ℝ)] with X hX₀ hX hkX
  apply (div_le_iff₀ (by linarith)).mpr
  calc
    _ ≤ K * X * Real.exp (-(k : ℝ) / 200) := H X k hX₀ hk hkX
    _ = _ := by ring

/-- The fixed-budget limsup bound. -/
theorem GlobalExceptionalBound.limsup_ratio {K X₀ : ℝ} (H : GlobalExceptionalBound K X₀)
    {k : ℕ} (hk : 3 ≤ k) :
    limsup (fun X : ℝ => (exceptionalCount k X : ℝ) / X) atTop ≤ K * Real.exp (-(k : ℝ) / 200) := by
  refine limsup_le_of_le ?_ (H.eventual_ratio hk)
  apply IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  positivity

end

end E8.FinalShell
