import E6.SignedArcGeometry

/-!
# `MajorErrorBound` from `PrimeAdditiveEstimate`

See `E6.SignedArcGeometry` for the route.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

lemma arcBeta_subset {X : ℝ} {u : ℕ × ℕ} :
    arcBeta X u ⊆ Set.Icc (-(cutoff X / ((u.1 : ℝ) * X))) (cutoff X / ((u.1 : ℝ) * X)) := by
  intro β hβ
  simp only [arcBeta, arcCell, arc, center, Set.mem_setOf_eq, Set.mem_inter_iff,
    Set.mem_Icc] at hβ
  obtain ⟨-, h1, h2⟩ := hβ
  constructor <;> linarith

lemma cutoff_le_sqrt {X : ℝ} (hX : 3 ≤ X) : cutoff X ≤ Real.sqrt X := by
  refine (cutoff_le_cbrt hX).trans ?_
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- The model error on one arc cell. -/
lemma cell_bound (w : Layout) {C X : ℝ} (hC : 0 < C) (hX : 9 ≤ X)
    (hest : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt X → ∀ a : ℤ, Int.gcd a q = 1 →
      ∀ β : ℝ, |β| ≤ 1 / ((q : ℝ) * Real.sqrt X) →
        ‖S w X ((a : ℝ) / q + β) - arcCoeff q * V w X β‖ ≤
          C * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2)
    (u : ℕ × ℕ) (hu : u ∈ arcCenters X) :
    ∫ β in arcBeta X u, ‖S w X (center u + β) - arcCoeff u.1 * V w X β‖ ^ 2 ≤
      4 * C ^ 2 * cutoff X ^ 2 * Real.log X ^ 4 / u.1 := by
  obtain ⟨hq1, hq2, -, hc⟩ := mem_arcCenters.1 hu
  have hX0 : 0 < X := by linarith
  have hP0 := cutoff_nonneg (by linarith : 1 ≤ X)
  have hPs := cutoff_le_sqrt (by linarith : 3 ≤ X)
  set P := cutoff X with hP
  set q := u.1 with hqdef
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hqP : (q : ℝ) ≤ P := (Nat.cast_le.2 hq2).trans (Nat.floor_le hP0)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  set r := P / ((q : ℝ) * X) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrX : r * X = P / q := by rw [hr]; field_simp
  have hrs : r ≤ 1 / ((q : ℝ) * Real.sqrt X) := by
    rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
    have : P * ((q : ℝ) * Real.sqrt X) ≤ Real.sqrt X * ((q : ℝ) * Real.sqrt X) :=
      mul_le_mul_of_nonneg_right hPs (by positivity)
    nlinarith
  set L := Real.log X with hL
  set K := 2 * C ^ 2 * X * P * L ^ 4 with hK
  have hgcd : Int.gcd (u.2 : ℤ) q = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hc
  have hpt : ∀ β ∈ arcBeta X u,
      ‖‖S w X (center u + β) - arcCoeff q * V w X β‖ ^ 2‖ ≤ K := by
    intro β hβ
    have hb := arcBeta_subset hβ
    have hβr : |β| ≤ r := abs_le.2 ⟨by linarith [hb.1], hb.2⟩
    have h1 := hest q hq1 (hqP.trans hPs) (u.2 : ℤ) hgcd β (hβr.trans hrs)
    simp only [Int.cast_natCast] at h1
    have hcen : center u = (u.2 : ℝ) / q := rfl
    rw [hcen, Real.norm_of_nonneg (sq_nonneg _)]
    have hn0 : 0 ≤ ‖S w X ((u.2 : ℝ) / q + β) - arcCoeff q * V w X β‖ := norm_nonneg _
    have hsq : (C * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * L ^ 2) ^ 2 =
        C ^ 2 * ((q : ℝ) * X) * (1 + |β| * X) * L ^ 4 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring
    have h2 : ‖S w X ((u.2 : ℝ) / q + β) - arcCoeff q * V w X β‖ ^ 2 ≤
        C ^ 2 * ((q : ℝ) * X) * (1 + |β| * X) * L ^ 4 := by
      rw [← hsq]; exact pow_le_pow_left₀ hn0 h1 2
    have h3 : (q : ℝ) * X * (1 + |β| * X) ≤ 2 * X * P := by
      have : |β| * X ≤ P / q := by rw [← hrX]; exact mul_le_mul_of_nonneg_right hβr hX0.le
      have e : (q : ℝ) * X * (1 + P / q) = X * (q + P) := by field_simp
      have : (q : ℝ) * X * (1 + |β| * X) ≤ (q : ℝ) * X * (1 + P / q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hL4 : 0 ≤ L ^ 4 := by positivity
    calc ‖S w X ((u.2 : ℝ) / q + β) - arcCoeff q * V w X β‖ ^ 2
        ≤ C ^ 2 * ((q : ℝ) * X) * (1 + |β| * X) * L ^ 4 := h2
      _ = C ^ 2 * ((q : ℝ) * X * (1 + |β| * X)) * L ^ 4 := by ring
      _ ≤ C ^ 2 * (2 * X * P) * L ^ 4 := by gcongr
      _ = K := by rw [hK]; ring
  have hfin : volume (arcBeta X u) < ⊤ :=
    (measure_mono arcBeta_subset).trans_lt measure_Icc_lt_top
  have hint := norm_setIntegral_le_of_norm_le_const hfin hpt
  have hvol : volume.real (arcBeta X u) ≤ 2 * r := by
    refine (measureReal_mono arcBeta_subset measure_Icc_lt_top.ne).trans (le_of_eq ?_)
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hK0 : 0 ≤ K := by positivity
  calc ∫ β in arcBeta X u, ‖S w X (center u + β) - arcCoeff q * V w X β‖ ^ 2
      ≤ ‖∫ β in arcBeta X u, ‖S w X (center u + β) - arcCoeff q * V w X β‖ ^ 2‖ :=
        Real.le_norm_self _
    _ ≤ K * volume.real (arcBeta X u) := hint
    _ ≤ K * (2 * r) := mul_le_mul_of_nonneg_left hvol hK0
    _ = 4 * C ^ 2 * P ^ 2 * L ^ 4 / q := by rw [hK, hr]; field_simp; ring

/-- `Σ_{u ∈ arcCenters X} c/u.1 ≤ 2c P₀`. -/
lemma centers_sum_le (X c : ℝ) (hX : 1 ≤ X) (hc : 0 ≤ c) :
    ∑ u ∈ arcCenters X, c / (u.1 : ℝ) ≤ 2 * c * cutoff X := by
  have hP0 := cutoff_nonneg hX
  unfold arcCenters
  rw [sum_filter, sum_product]
  set N := ⌊cutoff X⌋₊ with hN
  have hinner : ∀ q ∈ Icc 1 N, ∑ b ∈ range (N + 1),
      (if b ≤ q ∧ Nat.Coprime b q then c / (q : ℝ) else 0) ≤ 2 * c := by
    intro q hq
    rw [mem_Icc] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
    calc ∑ b ∈ range (N + 1), (if b ≤ q ∧ Nat.Coprime b q then c / (q : ℝ) else 0)
        ≤ ∑ b ∈ range (N + 1), (if b ≤ q then c / (q : ℝ) else 0) := by
          apply sum_le_sum; intro b _
          by_cases h1 : b ≤ q
          · rw [if_pos h1]
            by_cases h2 : Nat.Coprime b q
            · rw [if_pos ⟨h1, h2⟩]
            · rw [if_neg (fun h => h2 h.2)]; positivity
          · rw [if_neg (fun h => h1 h.1), if_neg h1]
      _ = ((range (N + 1)).filter (fun b => b ≤ q)).card * (c / q) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ((q : ℝ) + 1) * (c / q) := by
          gcongr
          have : (range (N + 1)).filter (fun b => b ≤ q) ⊆ range (q + 1) := by
            intro b hb; simp only [mem_filter, mem_range] at hb ⊢; omega
          have := card_le_card this
          rw [card_range] at this
          exact_mod_cast this
      _ ≤ 2 * c := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  refine (sum_le_sum (fun q hq => (hinner q hq))).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  calc (N : ℝ) * (2 * c) ≤ cutoff X * (2 * c) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hP0) (by positivity)
    _ = 2 * c * cutoff X := by ring

lemma cutoff_cube {X : ℝ} (hX : 1 < X) : cutoff X ^ 3 = X / Real.log X ^ 12 := by
  unfold cutoff
  have hX0 : 0 < X := by linarith
  rw [div_pow, ← Real.rpow_natCast (X ^ (1 / 3 : ℝ)), ← Real.rpow_mul hX0.le]
  norm_num
  ring

/-- **The major-arc model error is `o(X)`.** -/
theorem majorError_of_primeAdditive (w : Layout) (h : PrimeAdditiveEstimate w) :
    MajorErrorBound w := by
  obtain ⟨C, hC, hev⟩ := h
  intro ε hε
  have hlog : ∀ᶠ X : ℝ in atTop, max 1 (8 * C ^ 2 / ε) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop (9 : ℝ), hlog] with X hX h9 hL
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : 8 * C ^ 2 / ε ≤ L := (le_max_right _ _).trans hL
  set P := cutoff X with hP
  have hP0 := cutoff_nonneg (by linarith : 1 ≤ X)
  set c := 4 * C ^ 2 * P ^ 2 * L ^ 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : modelError w X ≤ ∑ u ∈ arcCenters X, c / (u.1 : ℝ) := by
    unfold modelError
    exact sum_le_sum fun u hu => cell_bound w hC h9 hX u hu
  have h2 := centers_sum_le X c (by linarith) hc0
  have h3 : 2 * c * P = 8 * C ^ 2 * X / L ^ 8 := by
    have hcube := cutoff_cube (by linarith : 1 < X)
    rw [← hP, ← hLdef] at hcube
    have hL0 : 0 < L := by linarith
    rw [hc, show 2 * (4 * C ^ 2 * P ^ 2 * L ^ 4) * P = 8 * C ^ 2 * P ^ 3 * L ^ 4 by ring, hcube]
    field_simp
  have h4 : 8 * C ^ 2 * X / L ^ 8 ≤ ε * X := by
    have hL8 : L ≤ L ^ 8 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
    have h8 : 8 * C ^ 2 ≤ ε * L ^ 8 := by
      have := (div_le_iff₀ hε).1 hLe
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end
end Erdos10.Explicit.Signed
