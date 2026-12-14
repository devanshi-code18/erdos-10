import E5.Fixed.Conseq
import E6.FixedGRHConsequences

/-!
# Proposition 8.17 (the `λ ≥ 0.73` consequence) with GRH from grh-lean

At `X = 2^L`, a reduced rational `a/q` with `q ≤ √X` and `|α − a/q| ≤ 1/(q√X)` (Dirichlet,
`Erdos10.GRH.dirichlet_sqrt`) gives the residual `T_L(α) = S(α) − (μ(q)/φ(q)) v(α − a/q)` on the range
`[3X/4, 2X]`. Proposition 8.7(i) on the public pin (`Erdos10.GRH.prop_fixed_grh_i_grhLean`) gives
`E5.GRHsup T` (with `log X = L log 2`), and `E5.prop_8_10_consequently` the level-set integral bound.

* `grhSup_of_selection`: the same for any valid selection of `(q, a)`.
* `fixedResidual`, `grhSup_fixedResidual`: one concrete selection (`Classical.choose`), `T_0 = 0`.
* `prop_8_10_consequently_grhLean`: the exported consequence, with no hypothesis.
-/

namespace E5

open Real MeasureTheory

noncomputable section

/-- the residual for a selection `(q, a)`; `0` at `L = 0` -/
def residualOf (q : ℕ → ℝ → ℕ) (a : ℕ → ℝ → ℤ) (L : ℕ) (α : ℝ) : ℂ :=
  if L = 0 then 0 else
    Erdos10.GRH.S ((2 : ℝ) ^ L) α -
      ((ArithmeticFunction.moebius (q L α) : ℝ) / (Nat.totient (q L α) : ℝ) : ℂ) *
        Erdos10.GRH.v ((2 : ℝ) ^ L) (α - (a L α : ℝ) / (q L α : ℝ))

/-- a valid Dirichlet selection at `X = 2^L` -/
def ValidSelection (q : ℕ → ℝ → ℕ) (a : ℕ → ℝ → ℤ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ α : ℝ, 1 ≤ q L α ∧ (q L α : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ L) ∧
    Int.gcd (a L α) (q L α) = 1 ∧
    |α - (a L α : ℝ) / (q L α : ℝ)| ≤ 1 / ((q L α : ℝ) * Real.sqrt ((2 : ℝ) ^ L))

lemma rpow_two_pow (L : ℕ) : ((2 : ℝ) ^ L) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((3 / 4 : ℝ) * L) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

lemma log_two_pow_sq_le (L : ℕ) : Real.log ((2 : ℝ) ^ L) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
  rw [Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (0 : ℝ) ≤ L := by positivity
  have h1 : 0 ≤ (L : ℝ) * Real.log 2 := by positivity
  have h3 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) + 1 := by nlinarith
  exact pow_le_pow_left₀ h1 h3 2

/-- **`GRHsup` for any valid selection.** -/
theorem grhSup_of_selection (q : ℕ → ℝ → ℕ) (a : ℕ → ℝ → ℤ) (hsel : ValidSelection q a) :
    GRHsup (residualOf q a) := by
  obtain ⟨C, hC, h⟩ := Erdos10.GRH.prop_fixed_grh_i_grhLean
  refine ⟨C, fun L α => ?_⟩
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    rw [show residualOf q a 0 α = 0 by simp [residualOf], norm_zero]
    positivity
  · have hX : (2 : ℝ) ≤ (2 : ℝ) ^ L := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL
    obtain ⟨hq1, hqX, hgcd, hd⟩ := hsel L hL α
    have hb := h ((2 : ℝ) ^ L) hX α (q L α) hq1 hqX (a L α) hgcd hd
    simp only [residualOf, if_neg (Nat.pos_iff_ne_zero.1 hL)]
    refine hb.trans ?_
    rw [rpow_two_pow]
    have := log_two_pow_sq_le L
    have h0 : 0 ≤ C * (2 : ℝ) ^ ((3 / 4 : ℝ) * L) := by positivity
    exact mul_le_mul_of_nonneg_left this h0

lemma one_le_two_pow' (L : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)

/-- the chosen denominator -/
def dirQ (L : ℕ) (α : ℝ) : ℕ :=
  Classical.choose (Erdos10.GRH.dirichlet_sqrt α ((2 : ℝ) ^ L) (one_le_two_pow' L))

/-- the chosen numerator -/
def dirA (L : ℕ) (α : ℝ) : ℤ :=
  Classical.choose (Classical.choose_spec (Erdos10.GRH.dirichlet_sqrt α ((2 : ℝ) ^ L) (one_le_two_pow' L)))

lemma dir_spec (L : ℕ) (α : ℝ) :
    1 ≤ dirQ L α ∧ (dirQ L α : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ L) ∧ Int.gcd (dirA L α) (dirQ L α) = 1 ∧
      |α - (dirA L α : ℝ) / (dirQ L α : ℝ)| ≤ 1 / ((dirQ L α : ℝ) * Real.sqrt ((2 : ℝ) ^ L)) :=
  Classical.choose_spec (Classical.choose_spec (Erdos10.GRH.dirichlet_sqrt α ((2 : ℝ) ^ L) (one_le_two_pow' L)))

/-- **The concrete residual** `T_L(α) = S(α) − (μ(q)/φ(q)) v(α − a/q)` at `X = 2^L`, `T_0 = 0`. -/
def fixedResidual (L : ℕ) (α : ℝ) : ℂ := residualOf dirQ dirA L α

theorem validSelection_dir : ValidSelection dirQ dirA := fun L _ α => dir_spec L α

theorem grhSup_fixedResidual : GRHsup fixedResidual :=
  grhSup_of_selection dirQ dirA validSelection_dir

/-- **Proposition 8.17 consequence for any valid selection.** -/
theorem prop_8_10_consequently_of_selection (q : ℕ → ℝ → ℕ) (a : ℕ → ℝ → ℤ) (hsel : ValidSelection q a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ lam : ℝ, 73 / 100 ≤ lam →
      ∫⁻ α in levelSet L lam, ENNReal.ofReal (‖residualOf q a L α‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - 1 / 100 : ℝ) * L)) :=
  prop_8_10_consequently (residualOf q a) (grhSup_of_selection q a hsel)

/-- **Proposition 8.17 consequence, hypothesis-free (GRH from grh-lean).** -/
theorem prop_8_10_consequently_grhLean :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ lam : ℝ, 73 / 100 ≤ lam →
      ∫⁻ α in levelSet L lam, ENNReal.ofReal (‖fixedResidual L α‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((1 - 1 / 100 : ℝ) * L)) :=
  prop_8_10_consequently fixedResidual grhSup_fixedResidual

end

end E5
