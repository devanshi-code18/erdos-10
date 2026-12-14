import E5.WeightedMomentBarrierAssembly
import E5.WeightedMomentBarrierComplexTilt
import E5.WeightedMomentBarrierRealTilt
import E5.WeightedMomentBarrierCylinder
import E5.WeightedMomentBarrierPowerList

/-! # Proposition 6.13: the bounded-weight actual-prime moment barrier -/

namespace Erdos10.WeightedBarrier

/-- One bounded weight on the actual primes excludes all sufficiently large Mersenne
witnesses below `cRH`, preserves both stated prime moments, and has exponentially
small global tilted and prescribed-digit perturbations. -/
theorem weighted_moment_barrier : WeightedMomentBarrierStatement := by
  apply weightedMomentBarrier_of_digits
  intro c hc S w hw hcount
  exact ⟨tiltPerturbation_of_variation (tiltVariation_of_compensation hc hw hcount),
    cylinderPerturbation_of_compensation hc hw hcount⟩

/-- The stated weight-robust class does not imply an eventual budget below `cRH`.
The baseline gives the same named estimates for the unit weight. -/
theorem no_black_box_below_cRH : NoBlackBoxBelowStatement :=
  noBlackBoxBelow_of_barrier weighted_moment_barrier

/-- `cRH` is the least limiting coefficient for this input class. No claim of
attainment at equality is made. -/
theorem weighted_moment_barrier_sharp : SharpnessStatement :=
  sharpness_of_barrier weighted_moment_barrier

end Erdos10.WeightedBarrier
