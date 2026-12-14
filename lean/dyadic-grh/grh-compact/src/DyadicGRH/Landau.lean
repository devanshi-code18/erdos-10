import DyadicGRH.ZeroCount
import PrimeNumberTheoremAnd.StrongPNT

/-!
# Landau's lemma for `L'/L(s, χ)` (nonprincipal `χ`)

PNT+'s `FinalBound` (Borel–Carathéodory for a function divided by its zeros on the unit disk)
applied to `g(z) = L(z + s₀, χ)/L(s₀, χ)`, `s₀ = 21/20 + iT`, radii `19/20 < 24/25 < 97/100 < 49/50`.
The disk of radius `49/50` stays in `Re s ≥ 7/100`, where `‖L(s)‖ ≤ N‖s‖/Re s`; at the center
`‖L(s₀)‖ ≥ 1/21`. So `B = 300 N (|T|+3)`.
-/

namespace DyadicGRH

open Complex Finset Metric Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N]

/-- the Landau constant -/
def KLd : ℝ := 16 * (24 / 25 : ℝ) ^ 2 / ((24 / 25 : ℝ) - 19 / 20) ^ 3 +
  1 / (((49 / 50 : ℝ) ^ 2 / (97 / 100) - 97 / 100) * Real.log ((49 / 50) / (97 / 100)))

lemma KLd_pos : 0 < KLd := by
  unfold KLd
  have h1 : 0 < Real.log ((49 / 50 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
  have h2 : (0 : ℝ) < (49 / 50 : ℝ) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
  positivity

/-- the zeros of `L` in a closed ball form a finite set -/
lemma zeros_finite (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c : ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall c |r| ∧ χ.LFunction z = 0}.Finite := by
  set D := MeromorphicOn.divisor χ.LFunction (closedBall c |r|)
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  refine hfin.subset ?_
  intro ρ ⟨hρB, hρ⟩
  rw [Function.mem_support, divisor_eq_mult χ hχ _ ρ hρB]
  have hord : analyticOrderAt χ.LFunction ρ ≠ 0 := by
    rw [Ne, (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ |>.analyticOrderAt_eq_zero]
    exact not_not.2 hρ
  have : zeroMult χ ρ ≠ 0 := by
    unfold zeroMult analyticOrderNatAt
    intro h0
    rw [ENat.toNat_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hord h0
    · exact analyticOrderAt_ne_top χ hχ ρ h0
  exact_mod_cast this

/-- **Landau's lemma** at `s₀ = 21/20 + iT`. -/
theorem landau_L (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) (s : ℂ)
    (hs : ‖s - cen T‖ ≤ 19 / 20) (hLs : χ.LFunction s ≠ 0) :
    ∃ F : Finset ℂ, (∀ ρ ∈ F, ‖ρ - cen T‖ ≤ 24 / 25 ∧ χ.LFunction ρ = 0) ∧
      ‖dLogL χ s - ∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ ≤ KLd * Real.log (300 * N * (|T| + 3)) := by
  set s₀ := cen T with hs₀
  have hc := L_ne_zero_cen χ T
  have hdiff := DirichletCharacter.differentiable_LFunction hχ
  set g : ℂ → ℂ := fun z => χ.LFunction (z + s₀) / χ.LFunction s₀ with hg
  have gAn : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := by
    intro w _
    have hadd : AnalyticAt ℂ (fun z : ℂ => z + s₀) w := analyticAt_id.add analyticAt_const
    exact (AnalyticAt.comp (g := χ.LFunction) (f := fun z : ℂ => z + s₀)
      (hdiff.analyticAt _) hadd).div_const
  have g0 : g 0 = 1 := by simp only [hg, zero_add]; exact div_self hc
  have gFin : (SetOfZeros 1 g).Finite := by
    have hfin := zeros_finite χ hχ s₀ 1
    refine (hfin.image (fun w => w - s₀)).subset ?_
    intro ρ hρ
    simp only [SetOfZeros, Set.mem_setOf_eq, hg, div_eq_zero_iff] at hρ
    refine ⟨ρ + s₀, ⟨?_, hρ.2.resolve_right hc⟩, by ring⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, abs_one]; exact hρ.1
  set B : ℝ := 300 * N * (|T| + 3) with hBdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hB : 1 < B := by rw [hBdef]; nlinarith [abs_nonneg T]
  have hs₀re : s₀.re = 21 / 20 := cen_re T
  have hs₀n : ‖s₀‖ ≤ 21 / 20 + |T| := by
    rw [hs₀, cen]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : ‖(21 / 20 : ℂ)‖ = 21 / 20 := by norm_num
    linarith
  have gBound : ∀ w : ℂ, ‖w‖ ≤ 49 / 50 → ‖g w‖ ≤ B := by
    intro w hw
    have hre : 7 / 100 ≤ (w + s₀).re := by
      have := Complex.abs_re_le_norm w
      simp only [add_re, hs₀re]; linarith [neg_abs_le w.re]
    have hn : ‖w + s₀‖ ≤ |T| + 3 := by
      have := norm_add_le w s₀; linarith
    have h1 := norm_LFunction_le χ hχ (w + s₀) (by linarith)
    have h1' : ‖χ.LFunction (w + s₀)‖ ≤ N * (|T| + 3) / (7 / 100) :=
      h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by positivity))
        (by norm_num) hre)
    have h2 := norm_L_cen_ge χ T
    have hpos : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.2 hc
    simp only [hg, norm_div]
    rw [div_le_iff₀ hpos, hBdef]
    calc ‖χ.LFunction (w + s₀)‖ ≤ N * (|T| + 3) / (7 / 100) := h1'
      _ = 300 * N * (|T| + 3) * (1 / 21) := by ring
      _ ≤ 300 * N * (|T| + 3) * ‖χ.LFunction s₀‖ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  set z := s - s₀ with hz
  have hzs : z + s₀ = s := by rw [hz]; ring
  have hzmem : z ∈ closedBall (0 : ℂ) (19 / 20) \ SetOfZeros (97 / 100) g := by
    refine ⟨by rw [mem_closedBall, dist_zero_right]; exact hs, ?_⟩
    simp only [SetOfZeros, Set.mem_setOf_eq, hg, div_eq_zero_iff, not_and, hzs]
    intro _ h; exact h.elim hLs hc
  have hFB := FinalBound (r' := 19 / 20) (r := 24 / 25) (R' := 97 / 100) (R := 49 / 50) hB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) gAn g0 gFin gBound hzmem
  set Fz := (finiteSetOfZeros_mono (by norm_num : (24 / 25 : ℝ) < 1) gFin).toFinset with hFz
  have hinj : Set.InjOn (fun w : ℂ => w + s₀) (Fz : Set ℂ) := fun a _ b _ h => by simpa using h
  refine ⟨Fz.image (fun w => w + s₀), ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hρ
    simp only [hFz, Set.Finite.mem_toFinset, SetOfZeros, Set.mem_setOf_eq, hg, div_eq_zero_iff] at hw
    exact ⟨by rw [add_sub_cancel_right]; exact hw.1, hw.2.resolve_right hc⟩
  · rw [Finset.sum_image hinj]
    have hderiv : deriv g z / g z = dLogL χ s := by
      have h1 : deriv g z = deriv χ.LFunction (z + s₀) / χ.LFunction s₀ := by
        simp only [hg, deriv_div_const, deriv_comp_add_const]
      rw [h1, dLogL, hzs]
      simp only [hg, hzs]
      rw [div_div_div_cancel_right₀ hc]
    have hterm : ∀ w ∈ Fz, (analyticOrderNatAt g w : ℂ) / (z - w) =
        (zeroMult χ (w + s₀) : ℂ) / (s - (w + s₀)) := by
      intro w hw
      have hadd : AnalyticAt ℂ (fun z : ℂ => z + s₀) w := analyticAt_id.add analyticAt_const
      have han : AnalyticAt ℂ (fun z : ℂ => χ.LFunction (z + s₀)) w :=
        AnalyticAt.comp (g := χ.LFunction) (f := fun z : ℂ => z + s₀) (hdiff.analyticAt _) hadd
      have h1 : analyticOrderNatAt (fun z => χ.LFunction (z + s₀) / χ.LFunction s₀) w =
          analyticOrderNatAt (fun z => χ.LFunction (z + s₀)) w :=
        analyticOrderNatAt_fun_div_const (f := fun z => χ.LFunction (z + s₀)) hc han
      rw [hg, h1, analyticOrderNatAt_fun_comp_add_right, zeroMult]
      congr 1
      rw [hz]; ring
    rw [← Finset.sum_congr rfl hterm, ← hderiv]
    refine hFB.trans (le_of_eq ?_)
    rw [KLd]

/-- Under GRH (zeros in the strip on the line, no zeros right of `1/2`): a zero with positive real
part is on the line. -/
lemma zero_on_line (hZ : DirichletLZerosOnLine) (hNV : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) (hρ : χ.LFunction ρ = 0) (hre : 0 < ρ.re) :
    ρ.re = 1 / 2 := by
  by_cases h1 : ρ.re < 1
  · exact hZ N χ ρ hre h1 hρ
  · exact absurd hρ (hNV N χ ρ (by linarith) (Or.inl hχ))

end

end DyadicGRH
