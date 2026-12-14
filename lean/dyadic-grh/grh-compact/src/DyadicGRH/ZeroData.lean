import DyadicGRH.Horizontal

/-!
# `PrimitiveZeroData` from GRH

`primitiveZeroData_of_grh : DirichletLZerosOnLine → DirichletLNonvanishingRightOfHalf → PrimitiveZeroData`.
The three fields hold for every nonprincipal character modulo `N = 2^k` (`k ≥ 1`), primitive or not;
the local count needs no hypothesis on the zeros.
-/

namespace DyadicGRH

open Complex Finset Metric Filter Topology

noncomputable section

lemma two_le_dyadic (k : ℕ) (hk : 0 < k) : (2 : ℝ) ≤ ((dyadic k : ℕ) : ℝ) := by
  unfold dyadic
  have : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  exact_mod_cast this

lemma log_le_scale (k : ℕ) (hk : 0 < k) (t a A : ℝ) (ha : 1 ≤ a) (hA : 0 ≤ A) (hA2 : A ≤ 2)
    (c : ℝ) (hc : 1 ≤ c) :
    Real.log (c * ((dyadic k : ℕ) : ℝ) * (|t| + 2 * a)) ≤
      (1 + Real.log (c * a) / Real.log 4) * zeroScale (dyadic k) t := by
  have hN := two_le_dyadic k hk
  set X := ((dyadic k : ℕ) : ℝ) * (|t| + 2)
  have hX : 4 ≤ X := by
    have : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
    nlinarith
  have h1 : c * ((dyadic k : ℕ) : ℝ) * (|t| + 2 * a) ≤ (c * a) * X := by
    have : |t| + 2 * a ≤ a * (|t| + 2) := by nlinarith [abs_nonneg t]
    have hc0 : 0 ≤ c * ((dyadic k : ℕ) : ℝ) := by positivity
    calc c * ((dyadic k : ℕ) : ℝ) * (|t| + 2 * a) ≤ c * ((dyadic k : ℕ) : ℝ) * (a * (|t| + 2)) :=
          mul_le_mul_of_nonneg_left this hc0
      _ = (c * a) * X := by ring
  have hpos : 0 < c * ((dyadic k : ℕ) : ℝ) * (|t| + 2 * a) := by
    have : 0 < |t| + 2 * a := by linarith [abs_nonneg t]
    positivity
  calc Real.log (c * ((dyadic k : ℕ) : ℝ) * (|t| + 2 * a)) ≤ Real.log ((c * a) * X) :=
        Real.log_le_log hpos h1
    _ ≤ (1 + Real.log (c * a) / Real.log 4) * Real.log X :=
        log_mul_le (c * a) X (by nlinarith) hX
    _ = _ := by rfl

lemma zeroScale_ge (k : ℕ) (hk : 0 < k) (t : ℝ) : Real.log 4 ≤ zeroScale (dyadic k) t := by
  unfold zeroScale
  have hN := two_le_dyadic k hk
  apply Real.log_le_log (by norm_num)
  have : 2 ≤ |t| + 2 := by linarith [abs_nonneg t]
  nlinarith

/-- the local count field -/
theorem primitiveLocalCount : PrimitiveLocalCount := by
  refine ⟨(1 + Real.log (420 * (3 / 2)) / Real.log 4) / Real.log (4 / 3), ?_, ?_⟩
  · have h1 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have h2 : 0 ≤ Real.log (420 * (3 / 2) : ℝ) := Real.log_nonneg (by norm_num)
    have h3 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    positivity
  intro k hk χ _ hχ t
  obtain ⟨S, hS, hc⟩ := line_zero_count χ hχ t
  refine ⟨S, hS, hc.trans ?_⟩
  have h1 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have h := log_le_scale k hk t (3 / 2) 0 (by norm_num) le_rfl (by norm_num) 420 (by norm_num)
  rw [show |t| + 2 * (3 / 2 : ℝ) = |t| + 3 by ring] at h
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h h1.le

/-- the left edge field -/
theorem primitiveLeftEdge (hZ : DirichletLZerosOnLine) (hNV : DirichletLNonvanishingRightOfHalf) :
    PrimitiveLeftEdge := by
  set c1 := 1 + Real.log (420 * 2) / Real.log 4
  set c2 := 1 + Real.log (300 * (3 / 2)) / Real.log 4
  have h43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hc1 : 0 ≤ c1 := by
    have : 0 ≤ Real.log (420 * 2 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ Real.log (300 * (3 / 2) : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨5 * c1 / Real.log (4 / 3) + KLd * c2, by have := KLd_pos; positivity, ?_⟩
  intro k hk χ _ hχ t
  have hb := left_edge_bound hZ hNV χ hχ t
  have e1 := log_le_scale k hk t 2 0 (by norm_num) le_rfl (by norm_num) 420 (by norm_num)
  rw [show |t| + 2 * (2 : ℝ) = |t| + 4 by ring] at e1
  have e2 := log_le_scale k hk t (3 / 2) 0 (by norm_num) le_rfl (by norm_num) 300 (by norm_num)
  rw [show |t| + 2 * (3 / 2 : ℝ) = |t| + 3 by ring] at e2
  refine hb.trans ?_
  have hK := KLd_pos
  have t1 : 5 * (Real.log (420 * ((dyadic k : ℕ) : ℝ) * (|t| + 4)) / Real.log (4 / 3)) ≤
      5 * c1 / Real.log (4 / 3) * zeroScale (dyadic k) t := by
    have := div_le_div_of_nonneg_right e1 h43.le
    calc 5 * (Real.log (420 * ((dyadic k : ℕ) : ℝ) * (|t| + 4)) / Real.log (4 / 3))
        ≤ 5 * (c1 * zeroScale (dyadic k) t / Real.log (4 / 3)) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = 5 * c1 / Real.log (4 / 3) * zeroScale (dyadic k) t := by ring
  have t2 : KLd * Real.log (300 * ((dyadic k : ℕ) : ℝ) * (|t| + 3)) ≤ KLd * c2 * zeroScale (dyadic k) t := by
    have := mul_le_mul_of_nonneg_left e2 hK.le
    calc KLd * Real.log (300 * ((dyadic k : ℕ) : ℝ) * (|t| + 3)) ≤ KLd * (c2 * zeroScale (dyadic k) t) := this
      _ = KLd * c2 * zeroScale (dyadic k) t := by ring
  calc _ ≤ 5 * c1 / Real.log (4 / 3) * zeroScale (dyadic k) t + KLd * c2 * zeroScale (dyadic k) t :=
        add_le_add t1 t2
    _ = _ := by ring

/-- the horizontal field -/
theorem primitiveHorizontal (hZ : DirichletLZerosOnLine) (hNV : DirichletLNonvanishingRightOfHalf) :
    PrimitiveHorizontal := by
  set c1 := 6 * ((1 + Real.log (420 * (5 / 2)) / Real.log 4) / Real.log (4 / 3)) with hc1def
  set c2 := 1 + Real.log (300 * (3 / 2)) / Real.log 4 with hc2def
  have h43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hc1 : 0 ≤ c1 := by
    have : 0 ≤ Real.log (420 * (5 / 2) : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ Real.log (300 * (3 / 2) : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hK := KLd_pos
  refine ⟨2 * c1 ^ 2 + 2 * c1 / Real.log 4 + KLd * c2 / Real.log 4, by positivity, ?_⟩
  intro k hk χ _ hχ U hU
  obtain ⟨T, hT1, hT2, hno, hb⟩ := horizontal_bound hZ hNV χ hχ U hU
  refine ⟨T, hT1, hT2, hno, fun σ hσ1 hσ2 => ?_⟩
  have hT0 : 0 < T := by linarith
  set Lz := zeroScale (dyadic k) T with hLz
  have hL4 : Real.log 4 ≤ Lz := zeroScale_ge k hk T
  have hLz0 : 0 < Lz := lt_of_lt_of_le hl4 hL4
  -- `M ≤ c1 Lz`
  set M := 6 * (Real.log (420 * ((dyadic k : ℕ) : ℝ) * (U + 5)) / Real.log (4 / 3)) with hM
  have hN := two_le_dyadic k hk
  have hMle : M ≤ c1 * Lz := by
    have e := log_le_scale k hk T (5 / 2) 0 (by norm_num) le_rfl (by norm_num) 420 (by norm_num)
    rw [abs_of_pos hT0, show T + 2 * (5 / 2 : ℝ) = T + 5 by ring] at e
    have hmono : Real.log (420 * ((dyadic k : ℕ) : ℝ) * (U + 5)) ≤
        Real.log (420 * ((dyadic k : ℕ) : ℝ) * (T + 5)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [hM, hc1def]
    have : Real.log (420 * ((dyadic k : ℕ) : ℝ) * (U + 5)) / Real.log (4 / 3) ≤
        (1 + Real.log (420 * (5 / 2)) / Real.log 4) / Real.log (4 / 3) * Lz := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hmono.trans (by rw [hLz, zeroScale, abs_of_pos hT0] at *; exact e)) h43.le
    linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ Real.log (420 * ((dyadic k : ℕ) : ℝ) * (U + 5)) :=
      Real.log_nonneg (by nlinarith)
    positivity
  have hlog300 : Real.log (300 * ((dyadic k : ℕ) : ℝ) * (T + 3)) ≤ c2 * Lz := by
    have e := log_le_scale k hk T (3 / 2) 0 (by norm_num) le_rfl (by norm_num) 300 (by norm_num)
    rw [abs_of_pos hT0, show T + 2 * (3 / 2 : ℝ) = T + 3 by ring] at e
    exact e
  have hfinal : 2 * M * (M + 1) + KLd * Real.log (300 * ((dyadic k : ℕ) : ℝ) * (T + 3)) ≤
      (2 * c1 ^ 2 + 2 * c1 / Real.log 4 + KLd * c2 / Real.log 4) * Lz ^ 2 := by
    have hA : 2 * M * (M + 1) ≤ 2 * (c1 * Lz) * (c1 * Lz + 1) := by
      have := mul_le_mul hMle (by linarith : M + 1 ≤ c1 * Lz + 1) (by linarith) (by positivity)
      nlinarith
    have hLL : Lz ≤ Lz ^ 2 / Real.log 4 := by
      rw [le_div_iff₀ hl4]; nlinarith
    have hB : 2 * (c1 * Lz) * (c1 * Lz + 1) ≤ (2 * c1 ^ 2 + 2 * c1 / Real.log 4) * Lz ^ 2 := by
      have : 2 * c1 * Lz ≤ 2 * c1 * (Lz ^ 2 / Real.log 4) := mul_le_mul_of_nonneg_left hLL (by positivity)
      have e : 2 * c1 * (Lz ^ 2 / Real.log 4) = 2 * c1 / Real.log 4 * Lz ^ 2 := by ring
      nlinarith
    have hC : KLd * Real.log (300 * ((dyadic k : ℕ) : ℝ) * (T + 3)) ≤ KLd * c2 / Real.log 4 * Lz ^ 2 := by
      have h1 : KLd * Real.log (300 * ((dyadic k : ℕ) : ℝ) * (T + 3)) ≤ KLd * (c2 * Lz) :=
        mul_le_mul_of_nonneg_left hlog300 hK.le
      have h2 : KLd * (c2 * Lz) ≤ KLd * (c2 * (Lz ^ 2 / Real.log 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL hc2) hK.le
      have e : KLd * (c2 * (Lz ^ 2 / Real.log 4)) = KLd * c2 / Real.log 4 * Lz ^ 2 := by ring
      linarith
    nlinarith
  obtain ⟨b1, b2⟩ := hb σ hσ1 hσ2
  exact ⟨b1.trans hfinal, b2.trans hfinal⟩

/-- **Entry point.** -/
theorem primitiveZeroData_of_grh (hZ : DirichletLZerosOnLine)
    (hNV : DirichletLNonvanishingRightOfHalf) : PrimitiveZeroData :=
  ⟨primitiveLocalCount, primitiveLeftEdge hZ hNV, primitiveHorizontal hZ hNV⟩

end

end DyadicGRH
