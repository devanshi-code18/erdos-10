import E2.WR8

/-!
# Proposition 6.16(i): the Cauchy–Schwarz point gives exactly `c_RH`

`c_RH = 1/2 − 1/(2 log₂(2+√3))` (paper v87, Theorem `thm:growing-rh`). For `0 < β < 1/2`,
`c(β, 1 − H2(β)/2) = 1/2 − (1/2 − β)/(2 − H2(β)) ≥ c_RH` (`cs_cost_ge`), with equality at
`u* = (2 − √3)/4` (`cs_cost_ustar`): the line `2 − (1 − 2β) log₂(2+√3)` is the tangent of the concave
function `H2` at `u*`. Hence `min_{0<β<1/2} c(β, 1 − H2(β)/2) = c_RH` (`cs_min_eq_cRH`), and
`cs_budget` at `u*` is the budget `c_RH` (`cs_budget_cRH`). Kernel proofs.
-/

open Real

namespace Erdos10.E2.WG

/-- `c_RH = 1/2 − 1/(2 log₂(2+√3))`. -/
noncomputable def cRH : ℝ := 1 / 2 - 1 / (2 * Real.logb 2 (2 + Real.sqrt 3))

/-- `u* = (2 − √3)/4`. -/
noncomputable def ustar : ℝ := (2 - Real.sqrt 3) / 4

theorem sqrt3_facts : Real.sqrt 3 ^ 2 = 3 ∧ 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem ustar_pos : 0 < ustar ∧ ustar < 1 / 2 := by
  obtain ⟨_, h1, h2⟩ := sqrt3_facts
  unfold ustar; constructor <;> linarith

theorem logL_pos : 0 < Real.logb 2 (2 + Real.sqrt 3) := by
  obtain ⟨_, h1, _⟩ := sqrt3_facts
  apply Real.logb_pos (by norm_num); linarith

/-- The slope of `H2` at `u*`: `log₂((1−u*)/u*) = 2 log₂(2+√3)`. -/
theorem slope_ustar : Real.log ((1 - ustar) / ustar) / Real.log 2 = 2 * Real.logb 2 (2 + Real.sqrt 3) := by
  obtain ⟨hs, h1, h2⟩ := sqrt3_facts
  have e : (1 - ustar) / ustar = (2 + Real.sqrt 3) ^ 2 := by
    unfold ustar
    have hne : (2 - Real.sqrt 3) ≠ 0 := by linarith
    field_simp
    nlinarith [hs]
  rw [e, Real.log_pow, Real.logb]; push_cast; ring

/-- The value of `H2` at `u*`: `2 − (1 − 2u*) log₂(2+√3)`. -/
theorem H2_ustar : H2 ustar = 2 - (1 - 2 * ustar) * Real.logb 2 (2 + Real.sqrt 3) := by
  obtain ⟨hs, h1, h2⟩ := sqrt3_facts
  have hl := log2_pos
  have hu : ustar = (2 + Real.sqrt 3)⁻¹ / 4 := by
    unfold ustar
    have hne : (2 + Real.sqrt 3) ≠ 0 := by linarith
    field_simp; nlinarith [hs]
  have h1u : 1 - ustar = (2 + Real.sqrt 3) / 4 := by unfold ustar; ring
  have hpos : 0 < 2 + Real.sqrt 3 := by linarith
  have hlogu : Real.log ustar = -Real.log (2 + Real.sqrt 3) - 2 * Real.log 2 := by
    rw [hu, Real.log_div (by positivity) (by norm_num), Real.log_inv,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog1u : Real.log (1 - ustar) = Real.log (2 + Real.sqrt 3) - 2 * Real.log 2 := by
    rw [h1u, Real.log_div hpos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  unfold H2
  rw [hlogu, hlog1u, Real.logb]
  field_simp
  ring

theorem cost_cs (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    cost β (1 - H2 β / 2) = 1 / 2 - (1 / 2 - β) / (2 - H2 β) := by
  have h1 := H2_le_one β hβ0 (by linarith)
  have hmax : max (1 - H2 β / 2) (1 / 2) = 1 - H2 β / 2 := max_eq_left (by linarith)
  unfold cost; rw [hmax]; congr 2; ring

/-- **The Cauchy–Schwarz budget is at least `c_RH`.** -/
theorem cs_cost_ge (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1 / 2) : cRH ≤ cost β (1 - H2 β / 2) := by
  obtain ⟨hu0, hu1⟩ := ustar_pos
  have hL := logL_pos
  set L := Real.logb 2 (2 + Real.sqrt 3)
  have ht := H2_tangent_up ustar β hu0 (by linarith) hβ0 (by linarith)
  rw [slope_ustar, H2_ustar] at ht
  -- `H2 β ≤ 2 − (1 − 2β) L`
  have hH : H2 β ≤ 2 - (1 - 2 * β) * L := by nlinarith
  have h1 := H2_le_one β hβ0 (by linarith)
  rw [cost_cs β hβ0 hβ, cRH]
  have hden : 0 < 2 - H2 β := by linarith
  have : (1 / 2 - β) / (2 - H2 β) ≤ 1 / (2 * L) := by
    rw [div_le_div_iff₀ hden (by positivity)]; nlinarith
  linarith

/-- **Equality at `u*`.** -/
theorem cs_cost_ustar : cost ustar (1 - H2 ustar / 2) = cRH := by
  obtain ⟨hu0, hu1⟩ := ustar_pos
  have hL := logL_pos
  rw [cost_cs ustar hu0 hu1, H2_ustar, cRH]
  set L := Real.logb 2 (2 + Real.sqrt 3)
  have e : (2 : ℝ) - (2 - (1 - 2 * ustar) * L) = (1 - 2 * ustar) * L := by ring
  rw [e]
  have h12 : 0 < 1 - 2 * ustar := by linarith
  field_simp <;> ring

/-- `c_RH` is the least budget of the Cauchy–Schwarz point. -/
theorem cs_min_eq_cRH : IsLeast ((fun β => cost β (1 - H2 β / 2)) '' Set.Ioo 0 (1 / 2)) cRH := by
  obtain ⟨hu0, hu1⟩ := ustar_pos
  refine ⟨⟨ustar, ⟨hu0, hu1⟩, cs_cost_ustar⟩, ?_⟩
  rintro c ⟨β, ⟨hβ0, hβ⟩, rfl⟩
  exact cs_cost_ge β hβ0 hβ

/-- **The `c_RH` budget from the Cauchy–Schwarz point** (under `GRHchar2`). -/
theorem cs_budget_cRH (hG : GRHchar2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (Erdos10.E2.Weight.wt (n - p) : ℝ) ≤ (cRH + ε) * Real.logb 2 n := by
  obtain ⟨hu0, hu1⟩ := ustar_pos
  have := cs_budget hG ustar hu0 hu1 ε hε
  rwa [cs_cost_ustar] at this

end Erdos10.E2.WG
