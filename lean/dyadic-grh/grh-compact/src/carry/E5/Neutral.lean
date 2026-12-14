import E5.Vendor.E4Optim

/-!
# Proposition 6.12 (forcing low bits by congruences is neutral): the optimization

The refined window method has parameters `(ϑ, κ, u, γ, η)`: window exponent `ϑ`, modulus `q = 2^j = X^κ`
(`0 < κ < ϑ < 1/2`), density `u ∈ (0, 1/2]` of ones in the window index, density `γ ∈ [0, 1/2]` of ones in
the low class `t ∈ T_γ`, slack `η > 0`. It succeeds when `(1−ϑ)H₂(u) + κH₂(γ) > 1 − 2ϑ + 2κ`, at cost
`u(1−ϑ) + (1/2+η)(ϑ−κ) + γκ`. The unrefined method of Theorem 6.6 (E4's `Admissible ϑ c`, plus the
slack) has cost `(1−ϑ)c + (1/2+η)ϑ`.

`neutral_costs`: the two methods reach exactly the same set of costs. Hence (with E4's
`cRH_lt_cost_of_admissible` and `exists_admissible_cost_lt`) the infimum of the refined cost is exactly
`c_RH` (`refined_isGLB`). The optimum is degenerate: every `κ` with `γ = u` reproduces any unrefined
tuple (`refine_any_kappa`), and `γ ≠ u` strictly loses room in the constraint (`mix_lt`).
-/

namespace E5

open Real

/-- feasibility of the refined method -/
def RefFeasible (ϑ κ u γ η : ℝ) : Prop :=
  0 < κ ∧ κ < ϑ ∧ ϑ < 1 / 2 ∧ 0 < u ∧ u ≤ 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ 1 / 2 ∧ 0 < η ∧
    1 - 2 * ϑ + 2 * κ < (1 - ϑ) * E4.H2 u + κ * E4.H2 γ

/-- the cost (exponent of `log₂ n`) of the refined method -/
noncomputable def refCost (ϑ κ u γ η : ℝ) : ℝ := u * (1 - ϑ) + (1 / 2 + η) * (ϑ - κ) + γ * κ

/-- feasibility of the unrefined method of Theorem 6.6 with slack `η` -/
def UnrFeasible (ϑ c η : ℝ) : Prop := E4.Admissible ϑ c ∧ 0 < η

/-- its cost -/
noncomputable def unrCost (ϑ c η : ℝ) : ℝ := (1 - ϑ) * c + (1 / 2 + η) * ϑ

/-- concavity of `H₂` in mixture form -/
lemma mix_le (A B u γ : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    A * E4.H2 u + B * E4.H2 γ ≤ (A + B) * E4.H2 ((A * u + B * γ) / (A + B)) := by
  have hAB : 0 < A + B := by linarith
  have ha : (0 : ℝ) ≤ A / (A + B) := by positivity
  have hb : (0 : ℝ) ≤ B / (A + B) := by positivity
  have hab : A / (A + B) + B / (A + B) = 1 := by field_simp
  have hc := strictConcave_binEntropy.concaveOn.2 (show u ∈ Set.Icc (0 : ℝ) 1 from ⟨hu0, hu1⟩)
    (show γ ∈ Set.Icc (0 : ℝ) 1 from ⟨hγ0, hγ1⟩) ha hb hab
  simp only [smul_eq_mul] at hc
  have e : A / (A + B) * u + B / (A + B) * γ = (A * u + B * γ) / (A + B) := by field_simp
  rw [e] at hc
  unfold E4.H2
  have hl := E4.log2_pos
  have : A * binEntropy u + B * binEntropy γ ≤ (A + B) * binEntropy ((A * u + B * γ) / (A + B)) := by
    have h2 : A / (A + B) * binEntropy u + B / (A + B) * binEntropy γ =
        (A * binEntropy u + B * binEntropy γ) / (A + B) := by field_simp
    rw [h2, div_le_iff₀ hAB] at hc; linarith
  rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right this hl.le

/-- strict concavity: `γ ≠ u` strictly loses -/
lemma mix_lt (A B u γ : ℝ) (hA : 0 < A) (hB : 0 < B) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hne : u ≠ γ) :
    A * E4.H2 u + B * E4.H2 γ < (A + B) * E4.H2 ((A * u + B * γ) / (A + B)) := by
  have hAB : 0 < A + B := by linarith
  have ha : (0 : ℝ) < A / (A + B) := by positivity
  have hb : (0 : ℝ) < B / (A + B) := by positivity
  have hab : A / (A + B) + B / (A + B) = 1 := by field_simp
  have hc := strictConcave_binEntropy.2 (show u ∈ Set.Icc (0 : ℝ) 1 from ⟨hu0, hu1⟩)
    (show γ ∈ Set.Icc (0 : ℝ) 1 from ⟨hγ0, hγ1⟩) hne ha hb hab
  simp only [smul_eq_mul] at hc
  have e : A / (A + B) * u + B / (A + B) * γ = (A * u + B * γ) / (A + B) := by field_simp
  rw [e] at hc
  unfold E4.H2
  have hl := E4.log2_pos
  have : A * binEntropy u + B * binEntropy γ < (A + B) * binEntropy ((A * u + B * γ) / (A + B)) := by
    have h2 : A / (A + B) * binEntropy u + B / (A + B) * binEntropy γ =
        (A * binEntropy u + B * binEntropy γ) / (A + B) := by field_simp
    rw [h2, div_lt_iff₀ hAB] at hc; linarith
  rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_div_assoc']
  exact div_lt_div_of_pos_right this hl

/-- **Neutrality, forward:** a feasible refined tuple gives the feasible unrefined tuple
`(ϑ − κ, β/M, η)`, `M = 1 − ϑ + κ`, `β = u(1−ϑ) + γκ`, with the same cost. -/
theorem refined_to_unrefined (ϑ κ u γ η : ℝ) (h : RefFeasible ϑ κ u γ η) :
    UnrFeasible (ϑ - κ) ((u * (1 - ϑ) + γ * κ) / (1 - ϑ + κ)) η ∧
      unrCost (ϑ - κ) ((u * (1 - ϑ) + γ * κ) / (1 - ϑ + κ)) η = refCost ϑ κ u γ η := by
  obtain ⟨hκ, hκϑ, hϑ, hu0, hu1, hγ0, hγ1, hη, hfeas⟩ := h
  have hA : 0 < 1 - ϑ := by linarith
  have hM : 0 < 1 - ϑ + κ := by linarith
  have hmix := mix_le (1 - ϑ) κ u γ hA hκ.le hu0.le (by linarith) hγ0 (by linarith)
  have e1 : ((1 - ϑ) * u + κ * γ) = u * (1 - ϑ) + γ * κ := by ring
  rw [e1] at hmix
  refine ⟨⟨⟨by linarith, by linarith, ?_, ?_, ?_⟩, hη⟩, ?_⟩
  · apply div_pos _ hM; positivity
  · rw [div_le_iff₀ hM]; nlinarith
  · rw [show 1 - (ϑ - κ) = 1 - ϑ + κ by ring]; linarith
  · unfold unrCost refCost
    rw [show 1 - (ϑ - κ) = 1 - ϑ + κ by ring]
    field_simp
    ring

/-- **Neutrality, backward (the degenerate optimum):** any feasible unrefined tuple and every
`κ ∈ (0, 1/2 − ϑ)` give the feasible refined tuple `(ϑ + κ, κ, c, c, η)` with the same cost. -/
theorem refine_any_kappa (ϑ c η κ : ℝ) (h : UnrFeasible ϑ c η) (hκ : 0 < κ) (hκ' : κ < 1 / 2 - ϑ) :
    RefFeasible (ϑ + κ) κ c c η ∧ refCost (ϑ + κ) κ c c η = unrCost ϑ c η := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hη⟩ := h
  refine ⟨⟨hκ, by linarith, by linarith, h3, h4, h3.le, h4, hη, ?_⟩, ?_⟩
  · nlinarith
  · unfold refCost unrCost; ring

/-- **The two methods reach exactly the same costs.** -/
theorem neutral_costs :
    {x : ℝ | ∃ ϑ κ u γ η, RefFeasible ϑ κ u γ η ∧ refCost ϑ κ u γ η = x} =
      {x : ℝ | ∃ ϑ c η, UnrFeasible ϑ c η ∧ unrCost ϑ c η = x} := by
  ext x
  constructor
  · rintro ⟨ϑ, κ, u, γ, η, h, rfl⟩
    obtain ⟨h1, h2⟩ := refined_to_unrefined ϑ κ u γ η h
    exact ⟨_, _, _, h1, h2⟩
  · rintro ⟨ϑ, c, η, h, rfl⟩
    have hϑ := h.1.2.1
    obtain ⟨h1, h2⟩ := refine_any_kappa ϑ c η ((1 / 2 - ϑ) / 2) h (by linarith) (by linarith)
    exact ⟨_, _, _, _, _, h1, h2⟩

/-- the unrefined method (with slack) has infimum `c_RH`, not attained -/
theorem unrefined_isGLB :
    (∀ ϑ c η, UnrFeasible ϑ c η → E4.cRH < unrCost ϑ c η) ∧
      ∀ ε > 0, ∃ ϑ c η, UnrFeasible ϑ c η ∧ unrCost ϑ c η < E4.cRH + ε := by
  refine ⟨fun ϑ c η h => ?_, fun ε hε => ?_⟩
  · have := E4.cRH_lt_cost_of_admissible ϑ c h.1
    have hϑ := h.1.1
    unfold unrCost
    nlinarith [h.2]
  · obtain ⟨ϑ, c, hadm, hcost⟩ := E4.exists_admissible_cost_lt (ε / 2) (by linarith)
    refine ⟨ϑ, c, ε / 2, ⟨hadm, by linarith⟩, ?_⟩
    unfold unrCost
    have := hadm.2.1
    have := hadm.1
    nlinarith

/-- **Proposition 6.12 (optimization):** the infimum of the refined cost over all feasible
`(ϑ, κ, u, γ, η)` is exactly `c_RH = 1/2 − 1/(2 log₂(2+√3))`. -/
theorem refined_isGLB :
    IsGLB {x : ℝ | ∃ ϑ κ u γ η, RefFeasible ϑ κ u γ η ∧ refCost ϑ κ u γ η = x} E4.cRH := by
  rw [neutral_costs]
  obtain ⟨h1, h2⟩ := unrefined_isGLB
  refine ⟨fun x ⟨ϑ, c, η, h, hx⟩ => hx ▸ (h1 ϑ c η h).le, fun b hb => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨ϑ, c, η, h, hc⟩ := h2 (b - E4.cRH) (by linarith)
  have := hb ⟨ϑ, c, η, h, rfl⟩
  linarith

/-- the infimum is not attained -/
theorem refined_cost_gt (ϑ κ u γ η : ℝ) (h : RefFeasible ϑ κ u γ η) : E4.cRH < refCost ϑ κ u γ η := by
  obtain ⟨h1, h2⟩ := refined_to_unrefined ϑ κ u γ η h
  rw [← h2]; exact unrefined_isGLB.1 _ _ _ h1

end E5
