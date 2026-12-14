import E6.SignedInterface
import E6.SignedWitnessCoefficients
import E6.SignedBernstein

/-!
# Pointwise region caps: reduction to two boundary curves

`RegionCap λ R m P`: `‖P z‖² ≤ m ‖z‖²` on Li–Liu's `region λ` intersected with the Pintz–Ruzsa disk
`‖z‖ ≤ R`.

* `normSq_ratPoly`: `|Q(z)|² = Σ_{i,j} q_i q_j |z|^{2 min(i,j)} T_{|i−j|}(Re z, |z|²)/2`, where
  `zⁿ + z̄ⁿ = T_n` (`pow_add_conj_pow`).
* `regionCap_of_boundary`: maximum modulus on `{‖z‖ ≤ R, |z|²(1+d−Re z) ≤ d}` reduces the cap to the
  circle arc `x ∈ [1+d−d/R², R]` and the curve `x = 1+d−d/w`, `w ∈ [s₀², R²]`, where `s₀ > 0` is any
  rational with `s₀³ + (1+d)s₀² ≤ d`.
The witness caps themselves are in `E6.SignedWitnessRegion`.
-/

namespace Erdos10.Explicit.Signed

open Complex Finset

noncomputable section

/-- `‖P z‖² ≤ m ‖z‖²` on `region λ ∩ {‖z‖ ≤ R}` -/
def RegionCap (lam R m : ℝ) (P : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, region lam z → ‖z‖ ≤ R → ‖P z‖ ^ 2 ≤ m * ‖z‖ ^ 2

/-- `zⁿ + z̄ⁿ` as a polynomial in `x = Re z`, `w = |z|²` -/
def chebT : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 2
  | 1, x, _ => 2 * x
  | (n + 2), x, w => 2 * x * chebT (n + 1) x w - w * chebT n x w

@[simp] lemma chebT_zero (x w : ℝ) : chebT 0 x w = 2 := rfl
@[simp] lemma chebT_one (x w : ℝ) : chebT 1 x w = 2 * x := rfl
lemma chebT_add_two (n : ℕ) (x w : ℝ) :
    chebT (n + 2) x w = 2 * x * chebT (n + 1) x w - w * chebT n x w := rfl

theorem pow_add_conj_pow (z : ℂ) : ∀ n : ℕ,
    z ^ n + (starRingEnd ℂ z) ^ n = ((chebT n z.re (Complex.normSq z) : ℝ) : ℂ)
  | 0 => by norm_num [chebT]
  | 1 => by rw [pow_one, pow_one, Complex.add_conj]; simp [chebT]
  | (n + 2) => by
    have h1 := pow_add_conj_pow z (n + 1)
    have h0 := pow_add_conj_pow z n
    have hzz : z * (starRingEnd ℂ z) = (Complex.normSq z : ℂ) := Complex.mul_conj z
    have hsum : z + (starRingEnd ℂ z) = ((2 * z.re : ℝ) : ℂ) := by
      rw [Complex.add_conj] <;> push_cast <;> ring
    have e : z ^ (n + 2) + (starRingEnd ℂ z) ^ (n + 2) =
        (z + starRingEnd ℂ z) * (z ^ (n + 1) + (starRingEnd ℂ z) ^ (n + 1)) -
          (z * starRingEnd ℂ z) * (z ^ n + (starRingEnd ℂ z) ^ n) := by ring
    rw [e, h1, h0, hzz, hsum, chebT]; push_cast <;> ring

lemma re_pow_eq (z : ℂ) (n : ℕ) : (z ^ n).re = chebT n z.re (Complex.normSq z) / 2 := by
  have h2 : ((2 * (z ^ n).re : ℝ) : ℂ) = ((chebT n z.re (Complex.normSq z) : ℝ) : ℂ) := by
    rw [← pow_add_conj_pow, ← map_pow, Complex.add_conj] <;> push_cast <;> ring
  have := Complex.ofReal_injective h2
  linarith

/-- `Re(z^i z̄^j)` -/
def cross (x w : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then w ^ i * chebT (j - i) x w / 2 else w ^ j * chebT (i - j) x w / 2

lemma re_pow_mul_conj_pow (z : ℂ) (i j : ℕ) :
    (z ^ i * (starRingEnd ℂ z) ^ j).re = cross z.re (Complex.normSq z) i j := by
  have hzz : z * (starRingEnd ℂ z) = (Complex.normSq z : ℂ) := Complex.mul_conj z
  unfold cross
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : z ^ i * (starRingEnd ℂ z) ^ (i + k) = ((Complex.normSq z ^ i : ℝ) : ℂ) * (starRingEnd ℂ z) ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hzz]; push_cast; ring
    rw [e, Complex.re_ofReal_mul, show (starRingEnd ℂ z) ^ k = starRingEnd ℂ (z ^ k) from (map_pow _ _ _).symm,
      Complex.conj_re, re_pow_eq, Nat.add_sub_cancel_left]
    ring
  · push_neg at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have e : z ^ (j + k) * (starRingEnd ℂ z) ^ j = ((Complex.normSq z ^ j : ℝ) : ℂ) * z ^ k := by
      rw [pow_add, mul_comm (z ^ j), mul_assoc, ← mul_pow, hzz]; push_cast; ring
    rw [e, Complex.re_ofReal_mul, re_pow_eq, Nat.add_sub_cancel_left]
    ring

/-- `|Q|²` as a double sum, `x = Re z`, `w = |z|²` -/
def gramForm (c : List ℚ) (x w : ℝ) : ℝ :=
  ∑ i ∈ range c.length, ∑ j ∈ range c.length, ((c.getD i 0 : ℚ) : ℝ) * ((c.getD j 0 : ℚ) : ℝ) * cross x w i j

theorem normSq_ratPoly (c : List ℚ) (z : ℂ) :
    Complex.normSq (ratPoly c z) = gramForm c z.re (Complex.normSq z) := by
  have h : Complex.normSq (ratPoly c z) = (ratPoly c z * starRingEnd ℂ (ratPoly c z)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [h]
  unfold ratPoly gramForm
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_ratCast]
  have e : ((c.getD i 0 : ℚ) : ℂ) * z ^ i * (((c.getD j 0 : ℚ) : ℂ) * (starRingEnd ℂ z) ^ j) =
      ((((c.getD i 0 : ℚ) : ℝ) * ((c.getD j 0 : ℚ) : ℝ) : ℝ) : ℂ) * (z ^ i * (starRingEnd ℂ z) ^ j) := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, re_pow_mul_conj_pow]

lemma ratPoly_cons_zero (c : List ℚ) (z : ℂ) : ratPoly (0 :: c) z = z * ratPoly c z := by
  unfold ratPoly
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Rat.cast_zero, zero_mul, add_zero, pow_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma differentiable_ratPoly (c : List ℚ) : Differentiable ℂ (ratPoly c) := by
  unfold ratPoly
  intro z
  apply DifferentiableAt.fun_sum
  intro j _
  exact (differentiableAt_const _).mul (differentiableAt_id.pow j)

set_option maxHeartbeats 1600000 in
/-- **Reduction to the boundary curves.** -/
theorem regionCap_of_boundary (c : List ℚ) (lam R m s₀ : ℝ) (hd : 0 < lam ^ 2 / 2) (hR : 0 < R)
    (hR1 : R < 1) (hs₀ : 0 < s₀) (hs₀d : s₀ ^ 3 + (1 + lam ^ 2 / 2) * s₀ ^ 2 ≤ lam ^ 2 / 2)
    (hm : 0 ≤ m)
    (hcircle : ∀ x : ℝ, 1 + lam ^ 2 / 2 - lam ^ 2 / 2 / R ^ 2 ≤ x → x ≤ R → gramForm c x (R ^ 2) ≤ m)
    (hcurve : ∀ w : ℝ, s₀ ^ 2 ≤ w → w ≤ R ^ 2 →
      gramForm c (1 + lam ^ 2 / 2 - lam ^ 2 / 2 / w) w ≤ m) :
    RegionCap lam R m (ratPoly (0 :: c)) := by
  set d := lam ^ 2 / 2 with hd_def
  intro z hz hzR
  have hz2 : Complex.normSq z ≤ d / (1 + d - z.re) := hz.2
  set U : Set ℂ := {z | ‖z‖ ≤ R} ∩ {z | Complex.normSq z * (1 + d - z.re) ≤ d} with hU
  have hpos : ∀ y : ℂ, ‖y‖ ≤ R → 0 < 1 + d - y.re := by
    intro y hy
    have := Complex.re_le_norm y
    linarith
  have hzU : z ∈ U := by
    refine ⟨hzR, ?_⟩
    have h1 := hpos z hzR
    have := (le_div_iff₀ h1).1 hz2
    simpa using this
  have hcont2 : Continuous fun y : ℂ => Complex.normSq y * (1 + d - y.re) :=
    Complex.continuous_normSq.mul (continuous_const.sub Complex.continuous_re)
  have hclosed : IsClosed U :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le hcont2 continuous_const)
  have hbdd : Bornology.IsBounded U :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset (fun y hy => by
      simpa [Metric.mem_closedBall] using hy.1)
  -- the bound on the frontier
  have hfront : ∀ y ∈ frontier U, ‖ratPoly c y‖ ≤ Real.sqrt m := by
    intro y hy
    have hy' := frontier_inter_subset _ _ hy
    have hsq : ‖ratPoly c y‖ ^ 2 ≤ m := by
      rw [Complex.sq_norm, normSq_ratPoly]
      rcases hy' with ⟨hf, hc⟩ | ⟨hc, hf⟩
      · -- circle
        have hn : ‖y‖ = R := frontier_le_subset_eq continuous_norm continuous_const hf
        rw [(isClosed_le hcont2 continuous_const).closure_eq] at hc
        have hw : Complex.normSq y = R ^ 2 := by rw [← Complex.sq_norm, hn]
        simp only [Set.mem_setOf_eq, hw] at hc
        rw [hw]
        apply hcircle
        · have h3 : 1 + d - y.re ≤ d / R ^ 2 := by
            rw [le_div_iff₀ (by positivity)]; linarith [hc]
          linarith
        · rw [← hn]; exact Complex.re_le_norm y
      · -- curve
        rw [(isClosed_le continuous_norm continuous_const).closure_eq] at hc
        have hcur : Complex.normSq y * (1 + d - y.re) = d :=
          frontier_le_subset_eq hcont2 continuous_const hf
        simp only [Set.mem_setOf_eq] at hc
        set w := Complex.normSq y with hw
        have h1 := hpos y hc
        have hw0 : 0 < w := by
          by_contra hle; push_neg at hle
          have : w * (1 + d - y.re) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h1.le
          linarith
        have hx : y.re = 1 + d - d / w := by
          field_simp; linarith
        have hwR : w ≤ R ^ 2 := by
          rw [hw, ← Complex.sq_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hc 2
        have hws : s₀ ^ 2 ≤ w := by
          set s := ‖y‖ with hs
          have hs0 : 0 < s := by
            rw [hs]; apply norm_pos_iff.2; intro h; rw [hw, h, map_zero] at hw0; exact lt_irrefl 0 hw0
          have hws : w = s ^ 2 := by rw [hw, hs, Complex.sq_norm]
          have hxs : -s ≤ y.re := by
            have := Complex.abs_re_le_norm y; rw [← hs] at this; linarith [neg_abs_le y.re]
          rw [hx, hws] at hxs
          have hp : 0 ≤ s ^ 3 + (1 + d) * s ^ 2 - d := by
            have h3 : -s * s ^ 2 ≤ (1 + d - d / s ^ 2) * s ^ 2 :=
              mul_le_mul_of_nonneg_right hxs (by positivity)
            have e : (1 + d - d / s ^ 2) * s ^ 2 = (1 + d) * s ^ 2 - d := by field_simp
            nlinarith
          rw [hws]
          by_contra hlt; push_neg at hlt
          have hslt : s < s₀ := by
            by_contra h; push_neg at h; nlinarith
          nlinarith [mul_pos hs0 hs0, mul_pos hs₀ hs0]
        rw [hx]; exact hcurve w hws hwR
    calc ‖ratPoly c y‖ = Real.sqrt (‖ratPoly c y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hsq
  have hQ := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd
    (differentiable_ratPoly c).diffContOnCl hfront (subset_closure hzU)
  rw [ratPoly_cons_zero, norm_mul, mul_pow]
  have hQ2 : ‖ratPoly c z‖ ^ 2 ≤ m := by
    calc ‖ratPoly c z‖ ^ 2 ≤ Real.sqrt m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
      _ = m := Real.sq_sqrt hm
  nlinarith [sq_nonneg ‖z‖]

end

end Erdos10.Explicit.Signed
