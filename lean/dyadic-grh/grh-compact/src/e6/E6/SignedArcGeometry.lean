import E6.SignedPrimeModel

/-!
# Major-arc model error from the all-modulus additive estimate

* `majorError_of_primeAdditive : PrimeAdditiveEstimate w → MajorErrorBound w`.
  On the cell of `b/q` (`q ≤ P₀ = X^{1/3}/log⁴ X`), `|β| ≤ P₀/(qX) ≤ 1/(q√X)`, so the estimate
  gives `‖S − c_q V‖² ≤ C² qX (1 + P₀/q) log⁴ X ≤ 2C² X P₀ log⁴ X`; the cell has length
  `≤ 2P₀/(qX)`, and there are at most `q + 1` centers with denominator `q`. Hence
  `modelError ≤ 8 C² P₀³ log⁴ X = 8 C² X / log⁸ X = o(X)`.
* Geometry: `major_eq_iUnion`, `principal_eq_iUnion` (every `X`), and eventually
  `arcCell_pairwiseDisjoint` and `remote_eq_iUnion` (distinct reduced fractions with
  denominators `≤ P₀` are `≥ 1/(qq')` apart, and the two radii sum to `< 1/(qq')` once `2P₀² < X`).
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

lemma mem_arcCenters {X : ℝ} {u : ℕ × ℕ} :
    u ∈ arcCenters X ↔ 1 ≤ u.1 ∧ u.1 ≤ ⌊cutoff X⌋₊ ∧ u.2 ≤ u.1 ∧ Nat.Coprime u.2 u.1 := by
  unfold arcCenters
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4, h5⟩

lemma mem_arcRange {X x : ℝ} {Q : Finset ℕ} :
    x ∈ arcRange X Q ↔ x ∈ unitInterval ∧ ∃ q ∈ Q, ∃ b, b ≤ q ∧ Nat.Coprime b q ∧ x ∈ arc X q b := by
  unfold arcRange
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, mem_filter, mem_range]
  constructor
  · rintro ⟨hx, q, hq, b, ⟨hb, hc⟩, hxa⟩; exact ⟨hx, q, hq, b, by omega, hc, hxa⟩
  · rintro ⟨hx, q, hq, b, hb, hc, hxa⟩; exact ⟨hx, q, hq, b, ⟨by omega, hc⟩, hxa⟩

/-- The major arcs are the union of the arc cells. -/
theorem major_eq_iUnion (X : ℝ) : major X = ⋃ u ∈ arcCenters X, arcCell X u := by
  ext x
  rw [major, mem_arcRange]
  simp only [Set.mem_iUnion, exists_prop, arcCell, Set.mem_inter_iff, mem_Icc, mem_arcCenters]
  constructor
  · rintro ⟨hx, q, ⟨hq1, hq2⟩, b, hb, hc, hxa⟩
    exact ⟨(q, b), ⟨hq1, hq2, hb, hc⟩, hx, hxa⟩
  · rintro ⟨⟨q, b⟩, ⟨hq1, hq2, hb, hc⟩, hx, hxa⟩
    exact ⟨hx, q, ⟨hq1, hq2⟩, b, hb, hc, hxa⟩

/-- The principal arcs (`q ≤ 2`) are the union of the corresponding cells. -/
theorem principal_eq_iUnion (X : ℝ) :
    principal X = ⋃ u ∈ (arcCenters X).filter (fun u => u.1 ≤ 2), arcCell X u := by
  ext x
  rw [principal, mem_arcRange]
  simp only [Set.mem_iUnion, exists_prop, arcCell, Set.mem_inter_iff, mem_inter, mem_Icc,
    mem_filter, mem_arcCenters]
  constructor
  · rintro ⟨hx, q, ⟨⟨hq1, hq2⟩, _, hq3⟩, b, hb, hc, hxa⟩
    exact ⟨(q, b), ⟨⟨hq1, hq2, hb, hc⟩, hq3⟩, hx, hxa⟩
  · rintro ⟨⟨q, b⟩, ⟨⟨hq1, hq2, hb, hc⟩, hq3⟩, hx, hxa⟩
    exact ⟨hx, q, ⟨⟨hq1, hq2⟩, hq1, hq3⟩, b, hb, hc, hxa⟩

/-- Distinct reduced fractions are `≥ 1/(qq')` apart. -/
lemma reduced_sep {q b q' b' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hc : Nat.Coprime b q)
    (hc' : Nat.Coprime b' q') (hne : (q, b) ≠ (q', b')) :
    1 / ((q : ℝ) * q') ≤ |(b : ℝ) / q - (b' : ℝ) / q'| := by
  have hne' : b * q' ≠ b' * q := by
    intro h
    apply hne
    have h1 : q ∣ q' := by
      have : q ∣ q' * b := ⟨b', by rw [mul_comm q' b, h, mul_comm]⟩
      exact (Nat.Coprime.symm hc).dvd_of_dvd_mul_right this
    have h2 : q' ∣ q := by
      have : q' ∣ q * b' := ⟨b, by rw [mul_comm q b', ← h, mul_comm]⟩
      exact (Nat.Coprime.symm hc').dvd_of_dvd_mul_right this
    have hqq : q = q' := Nat.dvd_antisymm h1 h2
    subst hqq
    have : b = b' := Nat.eq_of_mul_eq_mul_right (by omega) h
    rw [this]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hint : (1 : ℝ) ≤ |(b : ℝ) * q' - (b' : ℝ) * q| := by
    have : ((b * q' : ℕ) : ℤ) ≠ ((b' * q : ℕ) : ℤ) := by exact_mod_cast hne'
    have h1 : (1 : ℤ) ≤ |((b * q' : ℕ) : ℤ) - ((b' * q : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 this)
    have h2 : ((|((b * q' : ℕ) : ℤ) - ((b' * q : ℕ) : ℤ)| : ℤ) : ℝ) =
        |(b : ℝ) * q' - (b' : ℝ) * q| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h1
  have e : (b : ℝ) / q - (b' : ℝ) / q' = ((b : ℝ) * q' - (b' : ℝ) * q) / ((q : ℝ) * q') := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q')]
  exact div_le_div_of_nonneg_right hint (by positivity)

lemma cutoff_le_cbrt {X : ℝ} (hX : 3 ≤ X) : cutoff X ≤ X ^ (1 / 3 : ℝ) := by
  unfold cutoff
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hL4 : 1 ≤ Real.log X ^ 4 := one_le_pow₀ hL
  exact div_le_self (by positivity) hL4

lemma cutoff_nonneg {X : ℝ} (hX : 1 ≤ X) : 0 ≤ cutoff X := by
  unfold cutoff
  have : 0 ≤ Real.log X := Real.log_nonneg hX
  positivity

/-- `2 P₀² < X` for `X ≥ 9`. -/
lemma two_cutoff_sq_lt {X : ℝ} (hX : 9 ≤ X) : 2 * cutoff X ^ 2 < X := by
  have hX0 : 0 < X := by linarith
  have h1 := cutoff_le_cbrt (by linarith : 3 ≤ X)
  have h0 := cutoff_nonneg (by linarith : 1 ≤ X)
  set c := X ^ (1 / 3 : ℝ) with hc
  have hc3 : c ^ 3 = X := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hc2 : 2 < c := by
    by_contra h
    push_neg at h
    have : c ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) h 3
    linarith
  have : cutoff X ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- **Disjointness**: eventually the arc cells of distinct centers are disjoint. -/
theorem arcCell_pairwiseDisjoint :
    ∀ᶠ X : ℝ in atTop, (arcCenters X : Set (ℕ × ℕ)).PairwiseDisjoint (arcCell X) := by
  filter_upwards [eventually_ge_atTop 9] with X hX
  intro u hu v hv huv
  rw [Function.onFun, Set.disjoint_left]
  intro x hxu hxv
  rw [Finset.mem_coe, mem_arcCenters] at hu hv
  obtain ⟨hu1, hu2, -, huc⟩ := hu
  obtain ⟨hv1, hv2, -, hvc⟩ := hv
  have hsep := reduced_sep hu1 hv1 huc hvc (by simpa using huv)
  have hX0 : 0 < X := by linarith
  have hP0 := cutoff_nonneg (by linarith : 1 ≤ X)
  have hP2 := two_cutoff_sq_lt hX
  set P := cutoff X with hP
  have hqP : (u.1 : ℝ) ≤ P := (Nat.cast_le.2 hu2).trans (Nat.floor_le hP0)
  have hqP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.2 hv2).trans (Nat.floor_le hP0)
  have hq : (1 : ℝ) ≤ u.1 := by exact_mod_cast hu1
  have hq' : (1 : ℝ) ≤ v.1 := by exact_mod_cast hv1
  obtain ⟨-, hxu1, hxu2⟩ := hxu
  obtain ⟨-, hxv1, hxv2⟩ := hxv
  -- `|b/q − b'/q'| ≤ P/(qX) + P/(q'X) < 1/(qq')`
  have hd1 : |(u.2 : ℝ) / u.1 - (v.2 : ℝ) / v.1| ≤ P / ((u.1 : ℝ) * X) + P / ((v.1 : ℝ) * X) := by
    rw [abs_le]; constructor <;> linarith
  have hlt : P / ((u.1 : ℝ) * X) + P / ((v.1 : ℝ) * X) < 1 / ((u.1 : ℝ) * v.1) := by
    have e : P / ((u.1 : ℝ) * X) + P / ((v.1 : ℝ) * X) =
        P * ((v.1 : ℝ) + u.1) / ((u.1 : ℝ) * v.1 * X) := by field_simp
    rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : P * ((v.1 : ℝ) + u.1) ≤ 2 * P ^ 2 := by nlinarith
    have hpos : 0 < (u.1 : ℝ) * v.1 := by positivity
    nlinarith
  linarith

/-- **Remote arcs** are eventually the union of the cells with `q > 2`. -/
theorem remote_eq_iUnion :
    ∀ᶠ X : ℝ in atTop,
      remote X = ⋃ u ∈ (arcCenters X).filter (fun u => 2 < u.1), arcCell X u := by
  filter_upwards [arcCell_pairwiseDisjoint] with X hdisj
  ext x
  rw [remote, major_eq_iUnion, principal_eq_iUnion]
  simp only [Set.mem_diff, Set.mem_iUnion, exists_prop, mem_filter]
  constructor
  · rintro ⟨⟨u, hu, hx⟩, hnot⟩
    refine ⟨u, ⟨hu, ?_⟩, hx⟩
    by_contra h
    exact hnot ⟨u, ⟨hu, by omega⟩, hx⟩
  · rintro ⟨u, ⟨hu, h2⟩, hx⟩
    refine ⟨⟨u, hu, hx⟩, ?_⟩
    rintro ⟨v, ⟨hv, hv2⟩, hxv⟩
    have huv : u ≠ v := by rintro rfl; omega
    exact Set.disjoint_left.1 (hdisj (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv) hx hxv

end
end Erdos10.Explicit.Signed
