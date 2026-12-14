import E6.SignedRegionBoundary

/-!
# Region caps for the repeat block `z⁹(2z − 1)`

`repeatUncondWitness_region`, `repeatGRHWitness_region`: `RegionCap λ R m (ratPoly P)`
for `P = z⁹(2z − 1)` with the caps `0.007930` and `0.000996`. Each is reduced to the circle arc and the
curve by `regionCap_of_boundary`; the two univariate polynomials there carry integer Bernstein certificates
checked by `decide +kernel`. The identities `*_circle_eq`, `*_curve_eq` are proved by `ring`.
-/

namespace Erdos10.Explicit.Signed

noncomputable section

/-! ### The repeat block `P(z) = z⁹(2z − 1)` -/

/-- `z⁹(2z − 1)`, index = degree -/
def repeatBlock : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-! ### rep_uncond -/

/-- `P(z)/z` for the rep_uncond witness -/
def repeatUncondQ : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

theorem repeatUncondWitness_eq : repeatBlock = 0 :: repeatUncondQ := rfl

/-- `gD · (m − |Q|²)` on the circle `|z| = R`, as a polynomial in `x` -/
def repeatUncondCircleP : List ℤ := [-17871753968510991626738725642271116867110727009041437892322331713567010881290808591117524686956843269289201, 22738549396884714685709943140653226271594153613603150064274472197459365579962438148641335830401000000000000]

/-- `fD · w⁸ (m − |Q|²)` on the curve, as a polynomial in `w` -/
def repeatUncondCurveP : List ℤ := [0, 396500, 0, 0, 0, 0, 0, 0, -70778569, 220778569, -200000000]

theorem repeatUncondCircle_cert : Bern.coverOK repeatUncondCircleP 124630787760200000000 [97958162815248355769, 98383668488689640200] = true := by decide +kernel

theorem repeatUncondCurve_cert : Bern.coverOK repeatUncondCurveP 40000000000000000000000000000 [7874813327061961970423993281, 24926157552040000000000000000] = true := by decide +kernel

theorem repeatUncond_circle_eq (x : ℝ) : gramForm repeatUncondQ x ((789401/1000000 : ℝ) ^ 2) =
    7930/10^6 - Bern.evalZ repeatUncondCircleP x / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  simp only [gramForm, repeatUncondQ, repeatUncondCircleP, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, cross, chebT, Bern.evalZ]
  norm_num
  ring

theorem repeatUncond_curve_eq (w : ℝ) (hw : w ≠ 0) :
    gramForm repeatUncondQ (1 + (8413/10000 : ℝ) ^ 2 / 2 - (8413/10000 : ℝ) ^ 2 / 2 / w) w =
      7930/10^6 - Bern.evalZ repeatUncondCurveP w / (50000000 * w ^ 1) := by
  simp only [gramForm, repeatUncondQ, repeatUncondCurveP, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, cross, chebT, Bern.evalZ]
  norm_num
  field_simp
  ring

/-- **Region cap for the rep_uncond witness.** -/
theorem repeatUncondWitness_region :
    RegionCap (8413/10000) (789401/1000000) (7930/10^6) (ratPoly repeatBlock) := by
  rw [repeatUncondWitness_eq]
  refine regionCap_of_boundary repeatUncondQ _ _ _ (88740144957409/200000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro x hx1 hx2
    rw [repeatUncond_circle_eq]
    have h := Bern.nonneg_of_cover repeatUncondCircleP 124630787760200000000 (by norm_num) _ _ _ repeatUncondCircle_cert x
      (le_trans (le_of_eq (by norm_num)) hx1)
      (hx2.trans (le_of_eq (by simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num)))
    have : (0 : ℝ) ≤ Bern.evalZ repeatUncondCircleP x / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := div_nonneg h (by norm_num)
    linarith
  · intro w hw1 hw2
    have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw1
    rw [repeatUncond_curve_eq w hw0.ne']
    have h := Bern.nonneg_of_cover repeatUncondCurveP 40000000000000000000000000000 (by norm_num) _ _ _ repeatUncondCurve_cert w
      (le_trans (le_of_eq (by norm_num)) hw1)
      (hw2.trans (le_of_eq (by simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num)))
    have : (0 : ℝ) ≤ Bern.evalZ repeatUncondCurveP w / (50000000 * w ^ 1) := div_nonneg h (by positivity)
    linarith

/-! ### rep_grh -/

/-- `P(z)/z` for the rep_grh witness -/
def repeatGRHQ : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

theorem repeatGRHWitness_eq : repeatBlock = 0 :: repeatGRHQ := rfl

/-- `gD · (m − |Q|²)` on the circle `|z| = R`, as a polynomial in `x` -/
def repeatGRHCircleP : List ℤ := [-896572410643182580082861384586588944209685443569008786356984737516611731249714706722966306841, 1260363056036097220654525152330114125549743337510416744759171725334898918780599027240000000000]

/-- `fD · w⁸ (m − |Q|²)` on the curve, as a polynomial in `w` -/
def repeatGRHCurveP : List ℤ := [0, 249, 0, 0, 0, 0, 0, 0, -304200, 1054200, -1000000]

theorem repeatGRHCircle_cert : Bern.coverOK repeatGRHCircleP 4105201272200000 [2920403499203240, 2940740405334109] = true := by decide +kernel

theorem repeatGRHCurve_cert : Bern.coverOK repeatGRHCurveP 2500000000000000000000000000 [441066073022891695212940681, 1282875397562500000000000000] = true := by decide +kernel

theorem repeatGRH_circle_eq (x : ℝ) : gramForm repeatGRHQ x ((716345/1000000 : ℝ) ^ 2) =
    996/10^6 - Bern.evalZ repeatGRHCircleP x / 65536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  simp only [gramForm, repeatGRHQ, repeatGRHCircleP, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, cross, chebT, Bern.evalZ]
  norm_num
  ring

theorem repeatGRH_curve_eq (w : ℝ) (hw : w ≠ 0) :
    gramForm repeatGRHQ (1 + (78/100 : ℝ) ^ 2 / 2 - (78/100 : ℝ) ^ 2 / 2 / w) w =
      996/10^6 - Bern.evalZ repeatGRHCurveP w / (250000 * w ^ 1) := by
  simp only [gramForm, repeatGRHQ, repeatGRHCurveP, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, cross, chebT, Bern.evalZ]
  norm_num
  field_simp
  ring

/-- **Region cap for the rep_grh witness.** -/
theorem repeatGRHWitness_region :
    RegionCap (78/100) (716345/1000000) (996/10^6) (ratPoly repeatBlock) := by
  rw [repeatGRHWitness_eq]
  refine regionCap_of_boundary repeatGRHQ _ _ _ (21001573108291/50000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro x hx1 hx2
    rw [repeatGRH_circle_eq]
    have h := Bern.nonneg_of_cover repeatGRHCircleP 4105201272200000 (by norm_num) _ _ _ repeatGRHCircle_cert x
      (le_trans (le_of_eq (by norm_num)) hx1)
      (hx2.trans (le_of_eq (by simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num)))
    have : (0 : ℝ) ≤ Bern.evalZ repeatGRHCircleP x / 65536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := div_nonneg h (by norm_num)
    linarith
  · intro w hw1 hw2
    have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw1
    rw [repeatGRH_curve_eq w hw0.ne']
    have h := Bern.nonneg_of_cover repeatGRHCurveP 2500000000000000000000000000 (by norm_num) _ _ _ repeatGRHCurve_cert w
      (le_trans (le_of_eq (by norm_num)) hw1)
      (hw2.trans (le_of_eq (by simp only [List.getLast_cons_cons, List.getLast_singleton]; norm_num)))
    have : (0 : ℝ) ≤ Bern.evalZ repeatGRHCurveP w / (250000 * w ^ 1) := div_nonneg h (by positivity)
    linarith

/-- the repeat-block minor bases: `0.007930 < 0.585⁹` and `0.000996 < 0.465⁹` -/
theorem repeatUncond_cap_lt : (7930 / 10 ^ 6 : ℝ) < (585 / 1000) ^ 9 := by norm_num

theorem repeatGRH_cap_lt : (996 / 10 ^ 6 : ℝ) < (465 / 1000) ^ 9 := by norm_num

end

end Erdos10.Explicit.Signed
