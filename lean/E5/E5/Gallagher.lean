import E5.Arith3

/-!
# Gallagher's Sobolev inequality (the form used in Theorem 6.14, step (iii))

* `gallagher_pt`: `g(x) ≤ (b−a)^{−1} ∫_a^b g + ∫_a^b |g'|` for `x ∈ [a, b]`.
* `gallagher_grid`: summed over grid points `s₀ + hδ`, `h ∈ H ⊂ [h₁, h₁+M)`:
  `Σ_{h∈H} g(s₀+hδ) ≤ δ^{−1} ∫ g + ∫ |g'|` over `[s₀ + h₁δ, s₀ + (h₁+M)δ]` (for `g ≥ 0`).
* trigonometric polynomials `f(β) = Σ_n α_n e(nβ)`: derivative and the bound `|(|f|²)'| ≤ 2|f||f'|`.
-/

namespace E5

open Real Finset MeasureTheory intervalIntegral

/-- **Gallagher's inequality at one point.** -/
theorem gallagher_pt (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg'c : Continuous g')
    (a b x : ℝ) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    g x ≤ (1 / (b - a)) * (∫ t in a..b, g t) + ∫ t in a..b, |g' t| := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hint : ∀ c d : ℝ, IntervalIntegrable g' volume c d := fun c d => hg'c.intervalIntegrable c d
  have habs : ∀ c d : ℝ, IntervalIntegrable (fun t => |g' t|) volume c d :=
    fun c d => (continuous_abs.comp hg'c).intervalIntegrable c d
  set K := ∫ t in a..b, |g' t|
  have hpt : ∀ t ∈ Set.Icc a b, g x ≤ g t + K := by
    intro t ht
    have hftc := integral_eq_sub_of_hasDerivAt (a := t) (b := x) (fun s _ => hg s) (hint t x)
    have hb : |∫ s in t..x, g' s| ≤ K := by
      rcases le_total t x with h | h
      · calc |∫ s in t..x, g' s| ≤ ∫ s in t..x, |g' s| := abs_integral_le_integral_abs h
          _ ≤ K := integral_mono_interval ht.1 h hx.2 (Filter.Eventually.of_forall fun _ => abs_nonneg _) (habs a b)
      · rw [integral_symm, abs_neg]
        calc |∫ s in x..t, g' s| ≤ ∫ s in x..t, |g' s| := abs_integral_le_integral_abs h
          _ ≤ K := integral_mono_interval hx.1 h ht.2 (Filter.Eventually.of_forall fun _ => abs_nonneg _) (habs a b)
    have := le_abs_self (∫ s in t..x, g' s)
    linarith
  have hmono := integral_mono_on (f := fun _ => g x) (g := fun t => g t + K) hab.le
    (continuous_const.intervalIntegrable (μ := volume) a b)
    ((hgc.add continuous_const).intervalIntegrable a b) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hgc.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul] at hmono
  have hba : 0 < b - a := by linarith
  rw [div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add, le_div_iff₀ hba]
  nlinarith

/-- **Gallagher's inequality summed over grid points.** -/
theorem gallagher_grid (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg'c : Continuous g')
    (hg0 : ∀ t, 0 ≤ g t) (s₀ δ : ℝ) (hδ : 0 < δ) (H : Finset ℕ) (h₁ M : ℕ)
    (hH : ∀ h ∈ H, h₁ ≤ h ∧ h < h₁ + M) :
    ∑ h ∈ H, g (s₀ + h * δ) ≤ (1 / δ) * (∫ t in (s₀ + h₁ * δ)..(s₀ + (h₁ + M) * δ), g t) +
      ∫ t in (s₀ + h₁ * δ)..(s₀ + (h₁ + M) * δ), |g' t| := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  set pt : ℕ → ℝ := fun k => s₀ + (h₁ + k) * δ
  have hpt : ∀ h ∈ H, g (s₀ + h * δ) ≤ (1 / δ) * (∫ t in pt (h - h₁)..pt (h - h₁ + 1), g t) +
      ∫ t in pt (h - h₁)..pt (h - h₁ + 1), |g' t| := by
    intro h hh
    have hh1 := (hH h hh).1
    have e1 : pt (h - h₁) = s₀ + h * δ := by simp only [pt]; push_cast [hh1]; ring
    have e2 : pt (h - h₁ + 1) - pt (h - h₁) = δ := by simp only [pt]; push_cast; ring
    have := gallagher_pt g g' hg hg'c (pt (h - h₁)) (pt (h - h₁ + 1)) (s₀ + h * δ) (by linarith)
      ⟨by rw [e1], by linarith⟩
    rwa [e2] at this
  set F : ℕ → ℝ := fun k => (1 / δ) * (∫ t in pt k..pt (k + 1), g t) + ∫ t in pt k..pt (k + 1), |g' t|
  have hF0 : ∀ k, 0 ≤ F k := by
    intro k
    simp only [F]
    have hle : pt k ≤ pt (k + 1) := by simp only [pt]; push_cast; nlinarith
    apply add_nonneg
    · exact mul_nonneg (by positivity) (integral_nonneg hle fun t _ => hg0 t)
    · exact integral_nonneg hle fun t _ => abs_nonneg _
  have hsub : H.image (fun h => h - h₁) ⊆ range M := by
    intro k hk; obtain ⟨h, hh, rfl⟩ := mem_image.1 hk
    have := hH h hh; rw [mem_range]; omega
  have hinj : Set.InjOn (fun h => h - h₁) H := by
    intro x hx y hy hxy; have := (hH x hx).1; have := (hH y hy).1; simp only at hxy; omega
  calc ∑ h ∈ H, g (s₀ + h * δ) ≤ ∑ h ∈ H, F (h - h₁) := sum_le_sum hpt
    _ = ∑ k ∈ H.image (fun h => h - h₁), F k := (sum_image hinj).symm
    _ ≤ ∑ k ∈ range M, F k := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hF0 k)
    _ = (1 / δ) * (∑ k ∈ range M, ∫ t in pt k..pt (k + 1), g t) + ∑ k ∈ range M, ∫ t in pt k..pt (k + 1), |g' t| := by
        simp only [F]; rw [sum_add_distrib, mul_sum]
    _ = _ := by
        have s1 := sum_integral_adjacent_intervals (μ := volume) (f := g) (a := pt) (n := M)
          (fun k _ => hgc.intervalIntegrable _ _)
        have s2 := sum_integral_adjacent_intervals (μ := volume) (f := fun t => |g' t|) (a := pt) (n := M)
          (fun k _ => (continuous_abs.comp hg'c).intervalIntegrable _ _)
        rw [s1, s2]
        have e0 : pt 0 = s₀ + h₁ * δ := by simp only [pt]; push_cast; ring
        have eM : pt M = s₀ + (h₁ + M) * δ := by simp only [pt]
        rw [e0, eM]

/-! ## Trigonometric polynomials -/

/-- `f(β) = Σ_{n∈S} α_n e(nβ)` -/
noncomputable def trig (S : Finset ℕ) (α : ℕ → ℂ) (β : ℝ) : ℂ := ∑ n ∈ S, α n * ee (n * β)

/-- its derivative `Σ α_n (2πin) e(nβ)` -/
noncomputable def trigD (S : Finset ℕ) (α : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑ n ∈ S, α n * (2 * π * Complex.I * n) * ee (n * β)

lemma hasDerivAt_ee_mul (n : ℕ) (β : ℝ) :
    HasDerivAt (fun β : ℝ => ee (n * β)) ((2 * π * Complex.I * n) * ee (n * β)) β := by
  unfold ee
  have h1 : HasDerivAt (fun β : ℝ => (2 * π * Complex.I * ((n * β : ℝ) : ℂ))) (2 * π * Complex.I * n) β := by
    have : HasDerivAt (fun β : ℝ => ((β : ℝ) : ℂ)) 1 β := Complex.ofRealCLM.hasDerivAt
    have h2 := this.const_mul (2 * π * Complex.I * n)
    simp only [mul_one] at h2
    convert h2 using 1
    funext β; push_cast; ring
  have := h1.cexp
  convert this using 1; ring

lemma hasDerivAt_trig (S : Finset ℕ) (α : ℕ → ℂ) (β : ℝ) :
    HasDerivAt (trig S α) (trigD S α β) β := by
  unfold trig trigD
  have := HasDerivAt.sum (u := S) (fun n _ => (hasDerivAt_ee_mul n β).const_mul (α n))
  convert this using 1
  · funext β; simp
  · apply sum_congr rfl; intro n _; ring

lemma continuous_trig (S : Finset ℕ) (α : ℕ → ℂ) : Continuous (trig S α) := by
  unfold trig ee
  apply continuous_finsetSum; intro n _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  apply Continuous.mul continuous_const
  exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

lemma continuous_trigD (S : Finset ℕ) (α : ℕ → ℂ) : Continuous (trigD S α) := by
  unfold trigD ee
  apply continuous_finsetSum; intro n _
  apply Continuous.mul continuous_const
  apply Complex.continuous_exp.comp
  apply Continuous.mul continuous_const
  exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

/-- `|f|²` has derivative `2⟪f, f'⟫` -/
lemma hasDerivAt_normSq_trig (S : Finset ℕ) (α : ℕ → ℂ) (β : ℝ) :
    HasDerivAt (fun β => ‖trig S α β‖ ^ 2) (2 * inner ℝ (trig S α β) (trigD S α β)) β :=
  (hasDerivAt_trig S α β).norm_sq

lemma abs_deriv_normSq_le (S : Finset ℕ) (α : ℕ → ℂ) (β : ℝ) :
    |2 * inner ℝ (trig S α β) (trigD S α β)| ≤ 2 * (‖trig S α β‖ * ‖trigD S α β‖) := by
  rw [abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

lemma continuous_deriv_normSq (S : Finset ℕ) (α : ℕ → ℂ) :
    Continuous (fun β => 2 * inner ℝ (trig S α β) (trigD S α β)) :=
  continuous_const.mul ((continuous_trig S α).inner (continuous_trigD S α))

end E5
