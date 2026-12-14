import E2.WGC2

/-!
# Proposition 6.16(ii): the class, `γ`, and the floor `c ≥ 0.111295`

The class of Prop. 6.16(i) (paper v87, §6, `prop:growing-charlimits`): `q = 2^K`, a probability
measure `w` on the residues modulo `q` with mass `≥ m₀ > 0` on the residues `a` with
`wt((n − a) mod q) ≤ βK`, and the cost `Σ_χ |ŵ(χ)|` over the Dirichlet characters modulo `q`.
Only unit residues are counted in the ball mass (`ballZ`): a measure on even residues has `ŵ = 0`,
so without this reading the least cost is `0` and the class is degenerate.

* `Admissible K n β m₀ μ`; `Achievable β m₀ γ`: for every `η > 0`, arbitrarily large `K` carry an
  admissible `μ` (any `n`) with `A(μ) ≤ 2^{K(γ+η)}` (so `γ` can be any exponent with
  `min A = q^{γ+o(1)}` along a sequence of `K`).
* `gamma_floor` (6.16(ii)): `Achievable β m₀ γ → γ ≥ 1 − H2(β) + ε_δ(β)` for `0 < δ < β < 1/2`.
* `class_floor`: `Achievable β m₀ γ → c(β, γ) ≥ 0.111295`, `c(β,γ) = 1/2 − (1/2 − β)/(2 max(γ, 1/2))`,
  for every real `β`.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

/-- An admissible measure. -/
def Admissible (K n : ℕ) (β m₀ : ℝ) (μ : ZMod (2 ^ K) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧ m₀ ≤ ∑ x ∈ ballZ n β, μ x

/-- `γ` is achievable by the class at `(β, m₀)`. -/
def Achievable (β m₀ γ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ (n : ℕ) (μ : ZMod (2 ^ K) → ℝ),
    Admissible K n β m₀ μ ∧ Amass μ ≤ (2 : ℝ) ^ ((K : ℝ) * (γ + η))

/-- The budget coefficient of Prop. 6.16(i). -/
noncomputable def cost (β γ : ℝ) : ℝ := 1 / 2 - (1 / 2 - β) / (2 * max γ (1 / 2))

/-- **Prop. 6.16(ii).** -/
theorem gamma_floor (β δ m₀ γ : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) (hm₀ : 0 < m₀)
    (hA : Achievable β m₀ γ) : 1 - H2 β + epsD δ β ≤ γ := by
  by_contra hlt; push Not at hlt
  set L := 1 - H2 β + epsD δ β
  set η := (L - γ) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨K₀, hK₀⟩ := floor_main β δ hδ hδβ hβ m₀ hm₀ η hη0
  obtain ⟨K, hK, n, μ, ⟨h0, h1, hm⟩, hle⟩ := hA η hη0 (max K₀ 1)
  have hge := hK₀ K (le_trans (le_max_left _ _) hK) n μ h0 h1 hm
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (le_max_right _ _) hK
  have : (2 : ℝ) ^ ((K : ℝ) * (γ + η)) < (2 : ℝ) ^ ((K : ℝ) * (L - η)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    apply mul_lt_mul_of_pos_left _ (by linarith)
    rw [hη]; linarith
  linarith

theorem epsD_nonneg (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) : 0 ≤ epsD δ β :=
  mul_nonneg (by linarith) (bexp_nonneg δ β hδ hδβ hβ)

/-- The six boxes cover `(0, c₀]`. -/
theorem box_cover (β : ℝ) (h0 : 0 < β) (h1 : β ≤ c0) :
    ∃ δ, 0 < δ ∧ δ < β ∧ (1 / 2 - β) / (1 - 2 * c0) ≤ 1 - H2 β + epsD δ β := by
  have hc : 0 < 1 - 2 * c0 := by unfold c0; norm_num
  have hc2 : 1 / (1 - 2 * c0) ≤ 2 := by unfold c0; norm_num
  unfold c0 at h1
  by_cases b1 : β ≤ 109 / 1000
  · refine ⟨β / 2, by linarith, by linarith, ?_⟩
    have hF := F_anti c0 β (109 / 1000) hc hc2 h0 b1 (by norm_num)
    have := box1_num
    have := epsD_nonneg (β / 2) β (by linarith) (by linarith) (by linarith)
    norm_num at *; linarith
  by_cases b2 : β ≤ 1108 / 10000
  · refine ⟨7509 / 100000, by norm_num, by linarith, ?_⟩
    have hF := F_anti c0 β (1108 / 10000) hc hc2 h0 b2 (by norm_num)
    have hE := eps_box (7509 / 100000) (109 / 1000) β (1108 / 10000) (by norm_num) (by norm_num) (by linarith) b2 (by norm_num)
    have := box2_num
    norm_num at *; linarith
  by_cases b3 : β ≤ 11125 / 100000
  · refine ⟨7618 / 100000, by norm_num, by linarith, ?_⟩
    have hF := F_anti c0 β (11125 / 100000) hc hc2 h0 b3 (by norm_num)
    have hE := eps_box (7618 / 100000) (1108 / 10000) β (11125 / 100000) (by norm_num) (by norm_num) (by linarith) b3 (by norm_num)
    have := box3_num
    norm_num at *; linarith
  by_cases b4 : β ≤ 111286 / 1000000
  · refine ⟨7645 / 100000, by norm_num, by linarith, ?_⟩
    have hF := F_anti c0 β (111286 / 1000000) hc hc2 h0 b4 (by norm_num)
    have hE := eps_box (7645 / 100000) (11125 / 100000) β (111286 / 1000000) (by norm_num) (by norm_num) (by linarith) b4 (by norm_num)
    have := box4_num
    norm_num at *; linarith
  by_cases b5 : β ≤ 111294 / 1000000
  · refine ⟨76478 / 1000000, by norm_num, by linarith, ?_⟩
    have hF := F_anti c0 β (111294 / 1000000) hc hc2 h0 b5 (by norm_num)
    have hE := eps_box (76478 / 1000000) (111286 / 1000000) β (111294 / 1000000) (by norm_num) (by norm_num) (by linarith) b5 (by norm_num)
    have := box5_num
    norm_num at *; linarith
  · refine ⟨764834 / 10000000, by norm_num, by linarith, ?_⟩
    have hF := F_anti c0 β (111295 / 1000000) hc hc2 h0 h1 (by norm_num)
    have hE := eps_box (764834 / 10000000) (111294 / 1000000) β (111295 / 1000000) (by norm_num) (by norm_num) (by linarith) h1 (by norm_num)
    have := box6_num
    norm_num at *; linarith

/-- The `ℓ^∞` floor: `A(μ) ≥ φ(2^K) μ(a)` at a unit `a`. -/
theorem linf_floor {K : ℕ} (μ : ZMod (2 ^ K) → ℝ) (a : ZMod (2 ^ K)) (ha : IsUnit a) :
    ((2 ^ K).totient : ℝ) * μ a ≤ Amass μ := by
  have h := inversion (fun x => (μ x : ℂ)) a
  rw [if_pos ha] at h
  have h2 := congrArg norm h
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h2
  calc ((2 ^ K).totient : ℝ) * μ a ≤ ((2 ^ K).totient : ℝ) * |μ a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ = ‖∑ χ : DirichletCharacter ℂ (2 ^ K), fhat (fun x => (μ x : ℂ)) χ * χ a‖ := h2.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ (2 ^ K), ‖fhat (fun x => (μ x : ℂ)) χ * χ a‖ := norm_sum_le _ _
    _ ≤ Amass μ := by
        unfold Amass fhat
        apply Finset.sum_le_sum; intro χ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_chi_le χ a)

theorem wt_eq_zero (v : ℕ) (h : wt v = 0) : v = 0 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · exact h0
    · rw [wt_eq] at h
      have h1 : v / 2 = 0 := ih (v / 2) (by omega) (by omega)
      omega

theorem ball_zero {K : ℕ} (n : ℕ) (x : ZMod (2 ^ K)) (hx : x ∈ ballZ n 0) : x = n ∧ IsUnit x := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  simp only [ballZ, mem_filter, mem_univ, true_and, zero_mul] at hx
  refine ⟨?_, hx.1⟩
  have h1 : wt ((n : ZMod (2 ^ K)) - x).val = 0 := by exact_mod_cast le_antisymm hx.2 (by positivity)
  have h2 := wt_eq_zero _ h1
  rw [ZMod.val_eq_zero, sub_eq_zero] at h2; exact h2.symm

theorem gamma_ge_one_at_zero (m₀ γ : ℝ) (hm₀ : 0 < m₀) (hA : Achievable 0 m₀ γ) : 1 ≤ γ := by
  by_contra hlt; push Not at hlt
  set η := (1 - γ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨K₁, hK₁⟩ := small_eventually η (m₀ / 4) hη0 (by positivity)
  obtain ⟨K, hK, n, μ, ⟨h0, h1, hm⟩, hle⟩ := hA η hη0 (max K₁ 1)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  -- the ball is `{n}`, and `n` is a unit
  obtain ⟨x, hx⟩ : (ballZ (K := K) n 0).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he, Finset.sum_empty] at hm; linarith
  obtain ⟨rfl, hu⟩ := ball_zero n x hx
  have hsub : ballZ (K := K) n 0 ⊆ {(n : ZMod (2 ^ K))} := by
    intro y hy; rw [Finset.mem_singleton]; exact (ball_zero n y hy).1
  have hmn : m₀ ≤ μ n := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => h0 y)
    rw [Finset.sum_singleton] at this; linarith
  have hfl := linf_floor μ (n : ZMod (2 ^ K)) hu
  rw [totient_two_pow' K hK1] at hfl
  have hsm := hK₁ K (le_trans (le_max_left _ _) hK)
  have e : (2 : ℝ) ^ ((K : ℝ) * (γ + η)) = (2 : ℝ) ^ K * (2 : ℝ) ^ (-(η * K)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; rw [hη]; ring
  rw [e] at hle
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have : (2 : ℝ) ^ K / 2 * m₀ ≤ (2 : ℝ) ^ K * (m₀ / 4) := by
    calc (2 : ℝ) ^ K / 2 * m₀ ≤ (2 : ℝ) ^ K / 2 * μ n := mul_le_mul_of_nonneg_left hmn (by positivity)
      _ ≤ Amass μ := hfl
      _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (-(η * K)) := hle
      _ ≤ (2 : ℝ) ^ K * (m₀ / 4) := mul_le_mul_of_nonneg_left hsm h2K.le
  nlinarith

/-- **The class floor: every method in the class has `c ≥ 0.111295`.** -/
theorem class_floor (β m₀ γ : ℝ) (hm₀ : 0 < m₀) (hA : Achievable β m₀ γ) : c0 ≤ cost β γ := by
  unfold cost
  have hM : (1 / 2 : ℝ) ≤ max γ (1 / 2) := le_max_right _ _
  have hc0 : c0 = 111295 / 1000000 := rfl
  rcases lt_trichotomy β 0 with hneg | hzero | hpos
  · -- the ball is empty
    exfalso
    obtain ⟨K, hK, n, μ, ⟨h0, h1, hm⟩, _⟩ := hA 1 one_pos 1
    have he : ballZ (K := K) n β = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro x hx
      simp only [ballZ, mem_filter, mem_univ, true_and] at hx
      have : β * K < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast (show 0 < K by omega))
      have : (0 : ℝ) ≤ wt ((n : ZMod (2 ^ K)) - x).val := by positivity
      linarith [hx.2]
    rw [he, Finset.sum_empty] at hm; linarith
  · subst hzero
    have hγ := gamma_ge_one_at_zero m₀ γ hm₀ hA
    have : (1 : ℝ) ≤ max γ (1 / 2) := le_trans hγ (le_max_left _ _)
    have h : (1 / 2 - 0) / (2 * max γ (1 / 2)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hc0]; linarith
  · by_cases hβc : c0 ≤ β
    · by_cases hβh : β ≤ 1 / 2
      · have : (1 / 2 - β) / (2 * max γ (1 / 2)) ≤ 1 / 2 - β := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      · push Not at hβh
        have : (1 / 2 - β) / (2 * max γ (1 / 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [hc0] at hβc ⊢; linarith
    · push Not at hβc
      obtain ⟨δ, hδ, hδβ, hbox⟩ := box_cover β hpos hβc.le
      have hβ2 : β < 1 / 2 := by rw [hc0] at hβc; linarith
      have hγ := gamma_floor β δ m₀ γ hδ hδβ hβ2 hm₀ hA
      have hc : 0 < 1 - 2 * c0 := by rw [hc0]; norm_num
      have hg : (1 / 2 - β) / (1 - 2 * c0) ≤ max γ (1 / 2) := le_trans (le_trans hbox hγ) (le_max_left _ _)
      have hgpos : 0 < (1 / 2 - β) / (1 - 2 * c0) := div_pos (by linarith) hc
      have : (1 / 2 - β) / (2 * max γ (1 / 2)) ≤ (1 - 2 * c0) / 2 := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ hc] at hg
        nlinarith
      linarith

end Erdos10.E2.WG
