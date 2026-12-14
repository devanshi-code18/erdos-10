import E3.HeadNPE2

/-!
# `NewPrimeExclusion` from the atom lemma (Rankin on `Y`-smooth parts)

`newPrimeExclusion : AtomLemma → NewPrimeExclusion` (Mertens' upper bound is used through the
kernel-proved `E3.HU.mertensUpper_proof`).
-/

namespace E3

open Finset Real

/-- The asymptotic inequality behind `NewPrimeExclusion`, in the variable `u = log log z`. -/
lemma npe_asymp (B D CA B' : ℝ) (hB : 0 < B) (hD : 0 < D) (hCA : 0 ≤ CA) :
    ∃ U : ℝ, 2 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      10 ≤ B * u ∧
      (1 + CA) * (2 * Real.exp (-Real.exp (u / 2)) +
        4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
          Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B'))) ≤ Real.exp (-(D * u)) := by
  set a := Real.log (8 * (1 + CA)) with ha
  set b := 2 + D + 5 / 2 * Real.exp 1 with hb
  set c := |a| + b + 5 / 2 * Real.exp 1 * (|Real.log B| + |B'|) with hc
  set c' := D + |Real.log (4 * (1 + CA))| + 1 with hc'
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  refine ⟨max (max 2 (10 / B)) (max (768 * B * c + 1) (384 * c' + 1)), le_trans (le_max_left _ _) (le_max_left _ _),
    fun u hu => ?_⟩
  have hu2 : 2 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huB : 10 / B ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have huc : 768 * B * c + 1 ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have huc' : 384 * c' + 1 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu0 : 0 < u := by linarith
  refine ⟨by rw [div_le_iff₀ hB] at huB; linarith, ?_⟩
  -- exp(u/2) ≥ u⁴/384
  have hE : u ^ 4 / 384 ≤ Real.exp (u / 2) := by
    have h := Real.pow_div_factorial_le_exp (u / 2) (by linarith) 4
    have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at h
    calc u ^ 4 / 384 = (u / 2) ^ 4 / 24 := by ring
      _ ≤ _ := h
  have hu1 : 1 ≤ u := by linarith
  have hu_sq : u ≤ u ^ 2 := by nlinarith
  -- (A) exp(u/2) ≥ 2 B c u²
  have hA : 2 * B * c * u ^ 2 ≤ Real.exp (u / 2) := by
    have h1 : 768 * B * c ≤ u ^ 2 := by linarith
    have h2 : u ^ 2 * (768 * B * c) ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    have e1 : u ^ 4 / 384 = u ^ 2 * u ^ 2 / 384 := by ring
    have e2 : 2 * B * c * u ^ 2 = u ^ 2 * (768 * B * c) / 384 := by ring
    linarith
  -- (B) exp(u/2) ≥ c' u
  have hB2 : c' * u ≤ Real.exp (u / 2) := by
    have hu3 : u ≤ u ^ 3 := by
      have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hu0.le
      have e : u ^ 3 = u * u ^ 2 := by ring
      linarith
    have h1 : 384 * c' ≤ u ^ 3 := by linarith
    have h2 : 384 * c' * u ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right h1 hu0.le
    have e : u ^ 4 = u ^ 3 * u := by ring
    linarith
  -- term 2
  have hT2 : (1 + CA) * (4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
      Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B'))) ≤ Real.exp (-(D * u)) / 2 := by
    have hlog8 : (1 + CA) * 4 = Real.exp (a - Real.log 2) := by
      rw [Real.exp_sub, ha, Real.exp_log (by positivity), Real.exp_log (by norm_num)]; ring
    have e : (1 + CA) * (4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
        Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B')))
        = Real.exp (a - Real.log 2 + 2 * u - Real.exp (u / 2) / (2 * (B * u)) +
            5 / 2 * Real.exp 1 * (|Real.log B| + u + B')) := by
      rw [show a - Real.log 2 + 2 * u - Real.exp (u / 2) / (2 * (B * u)) +
            5 / 2 * Real.exp 1 * (|Real.log B| + u + B') =
          (a - Real.log 2) + 2 * u + (-(Real.exp (u / 2) / (2 * (B * u)))) +
            5 / 2 * Real.exp 1 * (|Real.log B| + u + B') by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, ← hlog8]; ring
    have e2 : Real.exp (-(D * u)) / 2 = Real.exp (-(D * u) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    rw [e, e2]
    apply Real.exp_le_exp.2
    have hBu : 0 < 2 * (B * u) := by positivity
    have h1 : c * u ≤ Real.exp (u / 2) / (2 * (B * u)) := by
      rw [le_div_iff₀ hBu]; nlinarith
    set Kc := 5 / 2 * Real.exp 1 with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    set M := Kc * (|Real.log B| + |B'|) with hM
    have hM0 : 0 ≤ M := by positivity
    have h3 : |a| ≤ |a| * u := le_mul_of_one_le_right (abs_nonneg a) hu1
    have h4 : M ≤ M * u := le_mul_of_one_le_right hM0 hu1
    have h5 : Kc * (|Real.log B| + B') ≤ M :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self B']) hKc0
    have h6 : a ≤ |a| := le_abs_self a
    have ec : c * u = |a| * u + b * u + M * u := by rw [hc]; ring
    have eb : b * u = 2 * u + D * u + Kc * u := by rw [hb]; ring
    have e3 : Kc * (|Real.log B| + u + B') = Kc * (|Real.log B| + B') + Kc * u := by ring
    linarith
  -- term 1
  have hT1 : (1 + CA) * (2 * Real.exp (-Real.exp (u / 2))) ≤ Real.exp (-(D * u)) / 2 := by
    have hlog4 : (1 + CA) * 2 * 2 = Real.exp (Real.log (4 * (1 + CA))) := by
      rw [Real.exp_log (by positivity)]; ring
    have h1 : (1 + CA) * (2 * Real.exp (-Real.exp (u / 2))) * 2
        = Real.exp (Real.log (4 * (1 + CA)) - Real.exp (u / 2)) := by
      rw [Real.exp_sub, ← hlog4, Real.exp_neg]; field_simp
    have h2 : Real.exp (Real.log (4 * (1 + CA)) - Real.exp (u / 2)) ≤ Real.exp (-(D * u)) := by
      apply Real.exp_le_exp.2
      have h4 : Real.log (4 * (1 + CA)) ≤ |Real.log (4 * (1 + CA))| := le_abs_self _
      have h3 : (D + |Real.log (4 * (1 + CA))| + 1) * u ≤ Real.exp (u / 2) := hB2
      have h5 : |Real.log (4 * (1 + CA))| ≤ |Real.log (4 * (1 + CA))| * u :=
        le_mul_of_one_le_right (abs_nonneg _) hu1
      have e : (D + |Real.log (4 * (1 + CA))| + 1) * u = D * u + |Real.log (4 * (1 + CA))| * u + u := by ring
      linarith
    linarith
  have e : (1 + CA) * (2 * Real.exp (-Real.exp (u / 2)) +
        4 * Real.exp (2 * u) * Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) *
          Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B')))
      = (1 + CA) * (2 * Real.exp (-Real.exp (u / 2))) + (1 + CA) * (4 * Real.exp (2 * u) *
          Real.exp (-(Real.exp (u / 2) / (2 * (B * u)))) * Real.exp (5 / 2 * Real.exp 1 * (|Real.log B| + u + B'))) := by
    ring
  rw [e]; linarith

end E3
