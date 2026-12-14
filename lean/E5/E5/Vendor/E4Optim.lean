import E5.Vendor.E4Entropy

/-!
# The constant `c_RH = 1/2 - 1/(2 log₂(2+√3))`

* `H2 u = binEntropy u / log 2` is the binary entropy in bits.
* `cRH_le_cost`: for every `u ∈ (0, 1/2)`, `c_RH ≤ 1/2 - (1/2 - u)/(2 - H2 u)`, with equality iff
  `u = u* = (2 - √3)/4` (`cost_eq_cRH_iff`); so `c_RH` is the minimum and `u*` the unique
  minimizer.
* `Admissible ϑ c`: the condition `(1-ϑ) H2 c > 1 - 2ϑ` of the block argument (with `0<ϑ<1/2`,
  `0<c≤1/2`). Every admissible pair has cost `ϑ/2 + (1-ϑ)c > c_RH`
  (`cRH_lt_cost_of_admissible`) and costs arbitrarily close to `c_RH` are admissible
  (`exists_admissible_cost_lt`): `c_RH` is exactly the infimum of the method.
* Numerics: `6040/3179 < log₂(2+√3) < 6059/3189`, hence `0.2368 < c_RH < 0.2369` and
  `1 - c_RH > 0.76316`.
-/

namespace E4

open Real

/-- binary entropy in bits -/
noncomputable def H2 (u : ℝ) : ℝ := binEntropy u / log 2

/-- `log₂(2+√3)` -/
noncomputable def lg3 : ℝ := logb 2 (2 + √3)

/-- the RH constant `c_RH = 1/2 - 1/(2 log₂(2+√3))` -/
noncomputable def cRH : ℝ := 1 / 2 - 1 / (2 * logb 2 (2 + √3))

/-- the minimizer `u* = (2 - √3)/4` -/
noncomputable def uStar : ℝ := (2 - √3) / 4

/-- the optimal window exponent `ϑ* = 1 - 1/(2 - H2 u*)` -/
noncomputable def thetaStar : ℝ := 1 - 1 / (2 - H2 uStar)

lemma sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma sqrt3_pos : 0 < √3 := by positivity
lemma sqrt3_lt_two : √3 < 2 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma one_lt_sqrt3 : 1 < √3 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma log2_pos : 0 < log 2 := log_pos (by norm_num)

lemma A_pos : 0 < 2 + √3 := by positivity

lemma lg3_eq : lg3 = log (2 + √3) / log 2 := rfl

lemma uStar_pos : 0 < uStar := by unfold uStar; linarith [sqrt3_lt_two]
lemma uStar_lt_half : uStar < 1 / 2 := by unfold uStar; linarith [one_lt_sqrt3]
lemma one_sub_uStar : 1 - uStar = (2 + √3) / 4 := by unfold uStar; ring
lemma half_sub_uStar : 1 / 2 - uStar = √3 / 4 := by unfold uStar; ring

lemma uStar_eq_inv : uStar = 1 / (4 * (2 + √3)) := by
  unfold uStar
  have h := sqrt3_sq
  have hA := A_pos
  field_simp
  nlinarith

lemma log_uStar : log uStar = -(2 * log 2 + log (2 + √3)) := by
  rw [uStar_eq_inv, one_div, log_inv, log_mul (by norm_num) A_pos.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring

lemma log_one_sub_uStar : log (1 - uStar) = log (2 + √3) - 2 * log 2 := by
  rw [one_sub_uStar, log_div A_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast; ring

/-- `h(u*) = 2 log 2 - (√3/2) log(2+√3)` -/
lemma binEntropy_uStar : binEntropy uStar = 2 * log 2 - √3 / 2 * log (2 + √3) := by
  rw [binEntropy, log_inv, log_inv, log_uStar, log_one_sub_uStar]
  have : uStar = (2 - √3) / 4 := rfl
  rw [this]; ring

/-- `2 - H2 u* = (√3/2) log₂(2+√3)` -/
lemma two_sub_H2_uStar : 2 - H2 uStar = √3 / 2 * lg3 := by
  rw [H2, binEntropy_uStar, lg3_eq]
  have := log2_pos
  field_simp
  ring

lemma lg3_pos : 0 < lg3 := by
  rw [lg3_eq]; exact div_pos (log_pos (by linarith [sqrt3_pos])) log2_pos

/-- **Gibbs' inequality** for two-point distributions: for `u ∈ (0,1)`, `a ∈ (0,1)`,
`h(u) ≤ -u log a - (1-u) log(1-a)`, with equality iff `u = a`. -/
lemma binEntropy_le_cross (u a : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    binEntropy u ≤ -u * log a - (1 - u) * log (1 - a) ∧
    (binEntropy u = -u * log a - (1 - u) * log (1 - a) → u = a) := by
  have hv : 0 < 1 - u := by linarith
  have hb : 0 < 1 - a := by linarith
  -- `D = u log(u/a) + (1-u) log((1-u)/(1-a))`
  have e : -u * log a - (1 - u) * log (1 - a) - binEntropy u =
      u * (-log (a / u)) + (1 - u) * (-log ((1 - a) / (1 - u))) := by
    rw [binEntropy, log_inv, log_inv, log_div ha0.ne' hu0.ne', log_div hb.ne' hv.ne']; ring
  have l1 : log (a / u) ≤ a / u - 1 := log_le_sub_one_of_pos (div_pos ha0 hu0)
  have l2 : log ((1 - a) / (1 - u)) ≤ (1 - a) / (1 - u) - 1 := log_le_sub_one_of_pos (div_pos hb hv)
  have t1 : u * (a / u - 1) = a - u := by field_simp
  have t2 : (1 - u) * ((1 - a) / (1 - u) - 1) = u - a := by field_simp; ring
  constructor
  · have : 0 ≤ u * (-log (a / u)) + (1 - u) * (-log ((1 - a) / (1 - u))) := by nlinarith
    linarith
  · intro heq
    by_contra hne
    have hne' : a / u ≠ 1 := by
      intro h; apply hne; field_simp at h; linarith
    have l1' : log (a / u) < a / u - 1 := log_lt_sub_one_of_pos (div_pos ha0 hu0) hne'
    have : 0 < u * (-log (a / u)) + (1 - u) * (-log ((1 - a) / (1 - u))) := by nlinarith
    linarith

/-- `2 - H2 u ≥ 2 (1/2 - u) log₂(2+√3)` for `u ∈ (0,1)`, with equality iff `u = u*` -/
lemma two_sub_H2_ge (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    2 * (1 / 2 - u) * lg3 ≤ 2 - H2 u ∧ (2 - H2 u = 2 * (1 / 2 - u) * lg3 → u = uStar) := by
  have hs1 := uStar_lt_half
  obtain ⟨h1, h2⟩ := binEntropy_le_cross u uStar hu0 hu1 uStar_pos (by linarith)
  rw [log_uStar, log_one_sub_uStar] at h1 h2
  have l2 := log2_pos
  have e : -u * -(2 * log 2 + log (2 + √3)) - (1 - u) * (log (2 + √3) - 2 * log 2) =
      2 * log 2 - 2 * (1 / 2 - u) * log (2 + √3) := by ring
  rw [e] at h1 h2
  have key : 2 - H2 u - 2 * (1 / 2 - u) * lg3 =
      (2 * log 2 - 2 * (1 / 2 - u) * log (2 + √3) - binEntropy u) / log 2 := by
    rw [H2, lg3_eq]; field_simp; ring
  constructor
  · have : 0 ≤ 2 - H2 u - 2 * (1 / 2 - u) * lg3 := by
      rw [key]; exact div_nonneg (by linarith) l2.le
    linarith
  · intro heq
    apply h2
    have : (2 * log 2 - 2 * (1 / 2 - u) * log (2 + √3) - binEntropy u) / log 2 = 0 := by
      rw [← key]; linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · linarith

lemma H2_le_one (u : ℝ) : H2 u ≤ 1 := by
  rw [H2, div_le_one log2_pos]; exact binEntropy_le_log_two

lemma H2_lt_two (u : ℝ) : H2 u < 2 := by linarith [H2_le_one u]

/-- **The optimization (Theorem 6.6, closed form).** For every `u ∈ (0, 1/2)`,
`c_RH ≤ 1/2 - (1/2 - u)/(2 - H2 u)`. -/
theorem cRH_le_cost (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    cRH ≤ 1 / 2 - (1 / 2 - u) / (2 - H2 u) := by
  obtain ⟨h1, -⟩ := two_sub_H2_ge u hu0 (by linarith)
  have hl := lg3_pos
  have hpos : 0 < 2 - H2 u := by linarith [H2_lt_two u]
  have : (1 / 2 - u) / (2 - H2 u) ≤ 1 / (2 * lg3) := by
    rw [div_le_div_iff₀ hpos (by positivity)]; nlinarith
  unfold cRH; rw [← lg3]; linarith

/-- the minimizer is unique -/
theorem cost_eq_cRH_iff (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    1 / 2 - (1 / 2 - u) / (2 - H2 u) = cRH ↔ u = uStar := by
  have hl := lg3_pos
  constructor
  · intro h
    obtain ⟨-, h2⟩ := two_sub_H2_ge u hu0 (by linarith)
    apply h2
    have hpos : 0 < 2 - H2 u := by linarith [H2_lt_two u]
    unfold cRH at h; rw [← lg3] at h
    have : (1 / 2 - u) / (2 - H2 u) = 1 / (2 * lg3) := by linarith
    rw [div_eq_div_iff hpos.ne' (by positivity)] at this
    have hu : 0 < 1 / 2 - u := by linarith
    nlinarith
  · rintro rfl
    rw [two_sub_H2_uStar, half_sub_uStar]
    unfold cRH; rw [← lg3]
    have := sqrt3_pos
    field_simp <;> ring

/-- `c_RH` is attained at `u*` -/
theorem cRH_eq_cost_uStar : cRH = 1 / 2 - (1 / 2 - uStar) / (2 - H2 uStar) :=
  ((cost_eq_cRH_iff uStar uStar_pos uStar_lt_half).2 rfl).symm

/-- `ϑ* = 1 - 2/(√3 log₂(2+√3))` -/
theorem thetaStar_eq : thetaStar = 1 - 2 / (√3 * lg3) := by
  unfold thetaStar; rw [two_sub_H2_uStar]
  have := sqrt3_pos; have := lg3_pos
  field_simp <;> ring

/-! ### admissible parameters -/

/-- the parameter condition of the block argument -/
def Admissible (ϑ c : ℝ) : Prop :=
  0 < ϑ ∧ ϑ < 1 / 2 ∧ 0 < c ∧ c ≤ 1 / 2 ∧ 1 - 2 * ϑ < (1 - ϑ) * H2 c

lemma cRH_lt_half : cRH < 1 / 2 := by
  unfold cRH; have := lg3_pos; rw [← lg3]
  have : 0 < 1 / (2 * lg3) := by positivity
  linarith

/-- every admissible pair costs more than `c_RH` -/
theorem cRH_lt_cost_of_admissible (ϑ c : ℝ) (h : Admissible ϑ c) :
    cRH < ϑ / 2 + (1 - ϑ) * c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases eq_or_lt_of_le h4 with rfl | h4
  · have := cRH_lt_half; linarith
  · have hpos : 0 < 2 - H2 c := by linarith [H2_lt_two c]
    have hm : (1 - ϑ) * (2 - H2 c) < 1 := by nlinarith
    have hm' : 1 - ϑ < 1 / (2 - H2 c) := by rw [lt_div_iff₀ hpos]; exact hm
    have hc := cRH_le_cost c h3 h4
    have : (1 - ϑ) * (1 / 2 - c) < (1 / 2 - c) / (2 - H2 c) := by
      calc (1 - ϑ) * (1 / 2 - c) < 1 / (2 - H2 c) * (1 / 2 - c) :=
            mul_lt_mul_of_pos_right hm' (by linarith)
        _ = (1 / 2 - c) / (2 - H2 c) := by ring
    nlinarith

/-! ### numerics -/

/-- `(2+√3)^k = P_k + Q_k √3` -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => (2 * (pell k).1 + 3 * (pell k).2, (pell k).1 + 2 * (pell k).2)

lemma pell_spec (k : ℕ) : ((pell k).1 : ℝ) + (pell k).2 * √3 = (2 + √3) ^ k := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    rw [pow_succ, ← ih]
    simp only [pell]; push_cast
    have := sqrt3_sq
    ring_nf; rw [show √3 ^ 2 = 3 by nlinarith]; ring

set_option maxRecDepth 100000 in
lemma pell_upper : (pell 3189).1 < 2 ^ 6059 ∧
    3 * (pell 3189).2 ^ 2 < (2 ^ 6059 - (pell 3189).1) ^ 2 := by decide +kernel

set_option maxRecDepth 100000 in
lemma pell_lower : (pell 3179).1 < 2 ^ 6040 ∧
    (2 ^ 6040 - (pell 3179).1) ^ 2 < 3 * (pell 3179).2 ^ 2 := by decide +kernel

lemma sqrt_mul_lt {Q D : ℕ} (h : 3 * Q ^ 2 < D ^ 2) : (Q : ℝ) * √3 < D := by
  have h' : ((3 * Q ^ 2 : ℕ) : ℝ) < ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hQ : (0 : ℝ) ≤ Q * √3 := by positivity
  nlinarith [sqrt3_sq, sqrt3_pos]

lemma lt_sqrt_mul {Q D : ℕ} (h : D ^ 2 < 3 * Q ^ 2) : (D : ℝ) < Q * √3 := by
  have h' : ((D ^ 2 : ℕ) : ℝ) < ((3 * Q ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hQ : (0 : ℝ) ≤ Q * √3 := by positivity
  nlinarith [sqrt3_sq, sqrt3_pos]

lemma pow_lt_of_pell {k a : ℕ} (h1 : (pell k).1 < 2 ^ a)
    (h2 : 3 * (pell k).2 ^ 2 < (2 ^ a - (pell k).1) ^ 2) : (2 + √3) ^ k < (2 : ℝ) ^ a := by
  rw [← pell_spec]
  generalize (pell k).1 = P at *
  generalize (pell k).2 = Q at *
  have := sqrt_mul_lt h2
  rw [Nat.cast_sub h1.le] at this
  push_cast at this ⊢
  linarith

lemma lt_pow_of_pell {k a : ℕ} (h1 : (pell k).1 < 2 ^ a)
    (h2 : (2 ^ a - (pell k).1) ^ 2 < 3 * (pell k).2 ^ 2) : (2 : ℝ) ^ a < (2 + √3) ^ k := by
  rw [← pell_spec]
  generalize (pell k).1 = P at *
  generalize (pell k).2 = Q at *
  have := lt_sqrt_mul h2
  rw [Nat.cast_sub h1.le] at this
  push_cast at this ⊢
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lg3_lt : lg3 < 6059 / 3189 := by
  have hA : (2 + √3) ^ 3189 < (2 : ℝ) ^ 6059 := by
    have h := pell_upper
    exact pow_lt_of_pell (k := 3189) (a := 6059) h.1 h.2
  have h : logb 2 ((2 + √3) ^ 3189) < 6059 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    rw [show ((6059 : ℝ)) = ((6059 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hA
  rw [Real.logb_pow] at h
  unfold lg3
  push_cast at h
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lt_lg3 : 6040 / 3179 < lg3 := by
  have hA : (2 : ℝ) ^ 6040 < (2 + √3) ^ 3179 := by
    have h := pell_lower
    exact lt_pow_of_pell (k := 3179) (a := 6040) h.1 h.2
  have h : 6040 < logb 2 ((2 + √3) ^ 3179) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    rw [show ((6040 : ℝ)) = ((6040 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hA
  rw [Real.logb_pow] at h
  unfold lg3
  push_cast at h
  linarith

/-- `0.2368 < c_RH < 0.2369` -/
theorem cRH_bounds : 0.2368 < cRH ∧ cRH < 0.2369 := by
  have h1 := lg3_lt; have h2 := lt_lg3
  unfold cRH; rw [← lg3]
  have hl := lg3_pos
  constructor
  · rw [show (1 : ℝ) / 2 - 1 / (2 * lg3) = (lg3 - 1) / (2 * lg3) by field_simp <;> ring,
      lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [show (1 : ℝ) / 2 - 1 / (2 * lg3) = (lg3 - 1) / (2 * lg3) by field_simp <;> ring,
      div_lt_iff₀ (by positivity)]
    nlinarith

/-- the proportion of ones: `1 - c_RH = 1/2 + 1/(2 log₂(2+√3)) > 0.76316` -/
theorem one_sub_cRH : 1 - cRH = 1 / 2 + 1 / (2 * lg3) ∧ 0.76316 < 1 / 2 + 1 / (2 * lg3) := by
  refine ⟨by unfold cRH; rw [← lg3]; ring, ?_⟩
  have h1 := lg3_lt
  have hl := lg3_pos
  rw [show (1 : ℝ) / 2 + 1 / (2 * lg3) = (lg3 + 1) / (2 * lg3) by field_simp <;> ring,
    lt_div_iff₀ (by positivity)]
  nlinarith

lemma thetaStar_bounds : 0.38 < thetaStar ∧ thetaStar < 0.4 := by
  rw [thetaStar_eq]
  have h1 := lg3_lt; have h2 := lt_lg3
  have s1 : (1.732 : ℝ) < √3 := by
    rw [show (1.732 : ℝ) = √(1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : √3 < (1.7321 : ℝ) := by
    rw [show (1.7321 : ℝ) = √(1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < √3 * lg3 := by positivity
  constructor
  · rw [show (1 : ℝ) - 2 / (√3 * lg3) = (√3 * lg3 - 2) / (√3 * lg3) by field_simp,
      lt_div_iff₀ hp]; nlinarith
  · rw [show (1 : ℝ) - 2 / (√3 * lg3) = (√3 * lg3 - 2) / (√3 * lg3) by field_simp,
      div_lt_iff₀ hp]; nlinarith

/-- `(1 - ϑ*) (2 - H2 u*) = 1` -/
lemma one_sub_thetaStar_mul : (1 - thetaStar) * (2 - H2 uStar) = 1 := by
  unfold thetaStar
  have : 0 < 2 - H2 uStar := by linarith [H2_lt_two uStar]
  field_simp; ring

/-- the cost at `(ϑ* + δ, u*)` is `c_RH + δ (1/2 - u*)` -/
lemma cost_at (δ : ℝ) :
    (thetaStar + δ) / 2 + (1 - (thetaStar + δ)) * uStar = cRH + δ * (1 / 2 - uStar) := by
  rw [cRH_eq_cost_uStar]
  have : 0 < 2 - H2 uStar := by linarith [H2_lt_two uStar]
  have h := one_sub_thetaStar_mul
  have e : 1 - thetaStar = 1 / (2 - H2 uStar) := by field_simp; linarith
  rw [div_eq_mul_one_div (1 / 2 - uStar), ← e]
  ring

/-- `(ϑ* + δ, u*)` is admissible for small `δ > 0` -/
lemma admissible_at (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 0.1) : Admissible (thetaStar + δ) uStar := by
  obtain ⟨t1, t2⟩ := thetaStar_bounds
  refine ⟨by linarith, by linarith, uStar_pos, uStar_lt_half.le, ?_⟩
  have h := one_sub_thetaStar_mul
  have : 0 < 2 - H2 uStar := by linarith [H2_lt_two uStar]
  nlinarith

/-- costs arbitrarily close to `c_RH` are admissible: `c_RH` is the infimum of the method -/
theorem exists_admissible_cost_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ ϑ c, Admissible ϑ c ∧ ϑ / 2 + (1 - ϑ) * c < cRH + ε := by
  refine ⟨thetaStar + min ε 0.05, uStar, admissible_at _ (lt_min hε (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)), ?_⟩
  rw [cost_at]
  have h1 : min ε 0.05 ≤ ε := min_le_left _ _
  have h2 : 0 < min ε 0.05 := lt_min hε (by norm_num)
  have h3 : 1 / 2 - uStar < 1 := by linarith [uStar_pos]
  have h4 : 0 < 1 / 2 - uStar := by linarith [uStar_lt_half]
  nlinarith

end E4
