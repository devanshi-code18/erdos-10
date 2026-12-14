import Mathlib

/-!
# Uniform polynomial growth of `L(s, χ)` in `Re s > 0` for nonprincipal `χ`

`norm_LFunction_le`: for `χ ≠ 1` modulo `N` and `Re s = σ > 0`, `‖L(s, χ)‖ ≤ N ‖s‖ / σ`.

Proof: the partial sums `A(n) = Σ_{m ≤ n} χ(m)` are `N`-periodic, so `|A(n)| ≤ N`. Abel summation
writes `L(s, χ) = Σ_{n ≥ 1} A(n) (n^{-s} − (n+1)^{-s})` for `Re s > 1`; the right side converges
locally uniformly on `Re s > 0` (each difference is `s ∫_n^{n+1} x^{-s-1} dx`), hence is analytic
there, and the identity theorem extends the equality to `Re s > 0`.
-/

namespace DyadicGRH

open Complex Finset Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N]

/-- `A(n) = Σ_{m ≤ n} χ(m)`. -/
def psum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := ∑ m ∈ range (n + 1), χ (m : ZMod N)

lemma chi_zero_eq_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : χ (0 : ZMod N) = 0 := by
  have hN : N ≠ 1 := by
    rintro rfl
    exact hχ (Subsingleton.elim _ _)
  haveI : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 hN
  exact MulChar.map_nonunit χ not_isUnit_zero

lemma sum_Ico_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (c : ℕ) :
    ∑ m ∈ Ico c (c + N), χ (m : ZMod N) = 0 := by
  have hinj : Set.InjOn (fun m : ℕ => (m : ZMod N)) (Ico c (c + N) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    have h1 : a ≡ b [MOD N] := (ZMod.natCast_eq_natCast_iff a b N).1 hab
    have h2 : a - c ≡ b - c [MOD N] := by
      have e1 : a = (a - c) + c := by omega
      have e2 : b = (b - c) + c := by omega
      rw [e1, e2] at h1
      exact Nat.ModEq.add_right_cancel' c h1
    have := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
    omega
  have himg : (Ico c (c + N)).image (fun m : ℕ => (m : ZMod N)) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, ZMod.card]; omega
  rw [← Finset.sum_image (f := fun a : ZMod N => χ a) hinj, himg]
  exact MulChar.sum_eq_zero_of_ne_one hχ

lemma psum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    psum χ (n + N) = psum χ n := by
  unfold psum
  rw [← Finset.sum_range_add_sum_Ico _ (show n + 1 ≤ n + N + 1 by omega),
    show n + N + 1 = (n + 1) + N by omega, sum_Ico_period χ hχ, add_zero]

lemma psum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : psum χ n = psum χ (n % N) := by
  conv_lhs => rw [← Nat.mod_add_div n N]
  generalize n / N = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, psum_add_period χ hχ, ih]

lemma norm_psum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) : ‖psum χ n‖ ≤ N := by
  rw [psum_mod χ hχ]
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hr : n % N < N := Nat.mod_lt n hN
  unfold psum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ range (n % N + 1), ‖χ (m : ZMod N)‖ ≤ ∑ m ∈ range (n % N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => DirichletCharacter.norm_le_one χ _
    _ = (n % N + 1 : ℕ) := by simp
    _ ≤ N := by exact_mod_cast hr

lemma psum_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : psum χ 0 = 0 := by
  unfold psum; simp [chi_zero_eq_zero χ hχ]

/-- The Abel-summation terms `A(n) (n^{-s} − (n+1)^{-s})`. -/
def abelTerm (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ) : ℂ :=
  psum χ n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Abel summation, finite form. -/
lemma abel_partial (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (K : ℕ) :
    ∑ n ∈ range (K + 1), LSeries.term (fun n => χ (n : ZMod N)) s n =
      psum χ K * (K : ℂ) ^ (-s) + ∑ n ∈ range K, abelTerm χ s n := by
  induction K with
  | zero => simp [LSeries.term, psum_zero χ hχ]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hp : psum χ (K + 1) = psum χ K + χ ((K + 1 : ℕ) : ZMod N) := by
      unfold psum; rw [Finset.sum_range_succ (n := K + 1)]
    have ht : LSeries.term (fun n => χ (n : ZMod N)) s (K + 1) =
        χ ((K + 1 : ℕ) : ZMod N) * ((K + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
    rw [ht, hp]
    unfold abelTerm
    push_cast
    ring

/-- `‖a^{-s} − b^{-s}‖ ≤ ‖s‖ ∫_a^b x^{-σ-1}` for `1 ≤ a ≤ b`, `Re s > 0`. -/
lemma norm_cpow_sub_le (s : ℂ) (hs : 0 < s.re) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * ∫ x in a..b, x ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  have hr : (-s - 1 : ℂ) ≠ -1 := by
    intro h; apply hs0; linear_combination -h
  have hI := integral_cpow (a := a) (b := b) (r := -s - 1) (Or.inr ⟨hr, h0⟩)
  have e : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = s * ∫ x : ℝ in a..b, (x : ℂ) ^ (-s - 1) := by
    rw [hI, show (-s - 1 + 1 : ℂ) = -s by ring]
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hab] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  congr 1

lemma integral_rpow_nonneg (σ : ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ x in a..b, x ^ (-σ - 1) :=
  intervalIntegral.integral_nonneg hab fun x hx => Real.rpow_nonneg (by linarith [hx.1]) _

/-- `Σ_{n < M} ∫_{n+1}^{n+2} x^{-σ-1} ≤ 1/σ`. -/
lemma sum_integral_le (σ : ℝ) (hσ : 0 < σ) (M : ℕ) :
    ∑ n ∈ range M, ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 1 + 1 : ℕ) : ℝ), x ^ (-σ - 1) ≤ 1 / σ := by
  have hint : ∀ k < M, IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) MeasureTheory.volume
      ((k + 1 : ℕ) : ℝ) ((k + 1 + 1 : ℕ) : ℝ) := by
    intro k _
    apply intervalIntegral.intervalIntegrable_rpow
    right
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro h; have := h.1; push_cast at this; linarith
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ))
    (f := fun x : ℝ => x ^ (-σ - 1)) (n := M) hint
  rw [h]
  have h0 : (0 : ℝ) ∉ Set.uIcc ((0 + 1 : ℕ) : ℝ) ((M + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro h; have := h.1; push_cast at this; linarith
  rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
  have e : (-σ - 1 + 1) = -σ := by ring
  rw [e]
  push_cast
  rw [Real.one_rpow]
  have hM : 0 ≤ ((M : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have : (((M : ℝ) + 1) ^ (-σ) - 1) / -σ = (1 - ((M : ℝ) + 1) ^ (-σ)) / σ := by
    field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

/-- `J_σ(n) = ∫_{n+1}^{n+2} x^{-σ-1}`. -/
def Jint (σ : ℝ) (n : ℕ) : ℝ := ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 1 + 1 : ℕ) : ℝ), x ^ (-σ - 1)

lemma Jint_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ Jint σ n :=
  integral_rpow_nonneg σ _ _ (by positivity) (by push_cast; linarith)

lemma summable_Jint (σ : ℝ) (hσ : 0 < σ) : Summable (Jint σ) :=
  summable_of_sum_range_le (Jint_nonneg σ) (sum_integral_le σ hσ)

lemma tsum_Jint_le (σ : ℝ) (hσ : 0 < σ) : ∑' n, Jint σ n ≤ 1 / σ :=
  Real.tsum_le_of_sum_range_le (Jint_nonneg σ) (sum_integral_le σ hσ)

lemma Jint_mono {δ σ : ℝ} (h : δ ≤ σ) (n : ℕ) : Jint σ n ≤ Jint δ n := by
  unfold Jint
  apply intervalIntegral.integral_mono_on (by push_cast; linarith)
  · apply intervalIntegral.intervalIntegrable_rpow; right
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro h; have := h.1; push_cast at this; linarith
  · apply intervalIntegral.intervalIntegrable_rpow; right
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    intro h; have := h.1; push_cast at this; linarith
  · intro x hx
    have hx1 : 1 ≤ x := by have := hx.1; push_cast at this; linarith
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

lemma norm_abelTerm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖abelTerm χ s (n + 1)‖ ≤ N * ‖s‖ * Jint s.re n := by
  unfold abelTerm Jint
  rw [norm_mul]
  have h1 := norm_psum_le χ hχ (n + 1)
  have h2 := norm_cpow_sub_le s hs ((n + 1 : ℕ) : ℝ) ((n + 1 + 1 : ℕ) : ℝ) (by push_cast; linarith)
    (by push_cast; linarith)
  have e1 : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := (Complex.ofReal_natCast _).symm
  have e2 : ((n + 1 + 1 : ℕ) : ℂ) = (((n + 1 + 1 : ℕ) : ℝ) : ℂ) := (Complex.ofReal_natCast _).symm
  rw [e1, e2]
  calc ‖psum χ (n + 1)‖ * ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((n + 1 + 1 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ N * (‖s‖ * ∫ x in ((n + 1 : ℕ) : ℝ)..((n + 1 + 1 : ℕ) : ℝ), x ^ (-s.re - 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The continuation `G(s) = Σ_{n ≥ 1} A(n) (n^{-s} − (n+1)^{-s})`. -/
def Gfun (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := ∑' n, abelTerm χ s (n + 1)

lemma summable_abel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n => abelTerm χ s (n + 1)) :=
  Summable.of_norm_bounded ((summable_Jint s.re hs).mul_left _) (norm_abelTerm_le χ hχ s hs)

lemma norm_Gfun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖Gfun χ s‖ ≤ N * ‖s‖ / s.re := by
  unfold Gfun
  have hsum := summable_abel χ hχ s hs
  have hb : Summable (fun n => (N : ℝ) * ‖s‖ * Jint s.re n) := (summable_Jint s.re hs).mul_left _
  calc ‖∑' n, abelTerm χ s (n + 1)‖ ≤ ∑' n, ‖abelTerm χ s (n + 1)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_norm_bounded hb (fun n => by
          rw [norm_norm]; exact norm_abelTerm_le χ hχ s hs n))
    _ ≤ ∑' n, (N : ℝ) * ‖s‖ * Jint s.re n :=
        Summable.tsum_le_tsum (fun n => norm_abelTerm_le χ hχ s hs n)
          (Summable.of_norm_bounded hb (fun n => by rw [norm_norm]; exact norm_abelTerm_le χ hχ s hs n)) hb
    _ = (N : ℝ) * ‖s‖ * ∑' n, Jint s.re n := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 / s.re) :=
        mul_le_mul_of_nonneg_left (tsum_Jint_le s.re hs) (by positivity)
    _ = N * ‖s‖ / s.re := by ring

lemma differentiableOn_Gfun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Gfun χ) {s | 0 < s.re} := by
  intro s hs
  simp only [Set.mem_setOf_eq] at hs
  set δ := s.re / 2 with hδ
  set R := ‖s‖ + 1 with hR
  set U := {w : ℂ | δ < w.re} ∩ {w : ℂ | ‖w‖ < R} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by simp only [Set.mem_setOf_eq]; linarith, by simp only [Set.mem_setOf_eq]; linarith⟩
  have hδ0 : 0 < δ := by linarith
  have hD : DifferentiableOn ℂ (Gfun χ) U := by
    unfold Gfun
    refine differentiableOn_tsum_of_summable_norm (u := fun n => (N : ℝ) * R * Jint δ n)
      ((summable_Jint δ hδ0).mul_left _) (fun n => ?_) hUo (fun n w hw => ?_)
    · intro w _
      apply DifferentiableAt.differentiableWithinAt
      unfold abelTerm
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.sub
      · exact (differentiableAt_neg_iff.2 differentiableAt_id).const_cpow (Or.inl (by
          exact_mod_cast (show n + 1 ≠ 0 by omega)))
      · exact (differentiableAt_neg_iff.2 differentiableAt_id).const_cpow (Or.inl (by
          exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)))
    · obtain ⟨hw1, hw2⟩ := hw
      simp only [Set.mem_setOf_eq] at hw1 hw2
      refine (norm_abelTerm_le χ hχ w (by linarith) n).trans ?_
      have := Jint_mono hw1.le n
      have hJ := Jint_nonneg w.re n
      have hJ' := Jint_nonneg δ n
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc (N : ℝ) * ‖w‖ * Jint w.re n ≤ N * R * Jint δ n := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hw2.le hN0) this hJ (by positivity)
        _ = _ := rfl
  exact (hD.differentiableAt (hUo.mem_nhds hsU)).differentiableWithinAt

lemma hasSum_abel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    HasSum (abelTerm χ s) (Gfun χ s) := by
  have h := (summable_abel χ hχ s hs).hasSum
  have h0 : abelTerm χ s 0 = 0 := by unfold abelTerm; rw [psum_zero χ hχ, zero_mul]
  rw [← hasSum_nat_add_iff' 1]
  simpa [h0, Gfun] using h

lemma LFunction_eq_Gfun_of_one_lt (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s = Gfun χ s := by
  have hs0 : 0 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hL := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).hasSum
  have h1 : Tendsto (fun K => ∑ n ∈ range (K + 1), LSeries.term (fun n => χ (n : ZMod N)) s n) atTop
      (𝓝 (LSeries (fun n => χ (n : ZMod N)) s)) :=
    hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun K : ℕ => psum χ K * (K : ℂ) ^ (-s)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun K : ℕ => (N : ℝ) * (K : ℝ) ^ (-s.re))
    · filter_upwards [eventually_gt_atTop 0] with K hK
      rw [norm_mul]
      refine mul_le_mul (norm_psum_le χ hχ K) (le_of_eq ?_) (norm_nonneg _) (Nat.cast_nonneg _)
      rw [Complex.norm_natCast_cpow_of_pos hK]; simp
    · have := (tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul (N : ℝ)
  have h3 := (hasSum_abel χ hχ s hs0).tendsto_sum_nat
  have h4 := h2.add h3
  rw [zero_add] at h4
  have h5 : (fun K => ∑ n ∈ range (K + 1), LSeries.term (fun n => χ (n : ZMod N)) s n) =
      (fun K => psum χ K * (K : ℂ) ^ (-s) + ∑ n ∈ range K, abelTerm χ s n) :=
    funext fun K => abel_partial χ hχ s K
  rw [h5] at h1
  exact tendsto_nhds_unique h1 h4

lemma LFunction_eq_Gfun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = Gfun χ s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ (Gfun χ) {s : ℂ | 0 < s.re} := (differentiableOn_Gfun χ hχ).analyticOnNhd hU
  have hpre : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] Gfun χ := by
    have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with w hw
    exact LFunction_eq_Gfun_of_one_lt χ hχ w hw
  exact hL.eqOn_of_preconnected_of_eventuallyEq hG hpre h2 hev hs

/-- **Uniform growth**: `‖L(s, χ)‖ ≤ N ‖s‖ / Re s` for nonprincipal `χ` modulo `N` and `Re s > 0`. -/
theorem norm_LFunction_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ N * ‖s‖ / s.re := by
  rw [LFunction_eq_Gfun χ hχ s hs]; exact norm_Gfun_le χ hχ s hs

end

end DyadicGRH
