import E6.SignedCompactAssembly
import E6.SignedCompactArithmetic
import E6.SignedRamanujanTail
import E6.SignedTailAdapter

/-! # The completed mixed major moments for both prime ranges -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

def compactDelta (K : ℕ) (a : ℕ→ℝ) : ℝ := ∑' e, compactLocal (fun z=>‖polyEval K a z‖^2) e

lemma compactLocal_mono_eq (j e : ℕ) : compactLocal (fun z=>‖z‖^(2*j)) e=deltaTerm j e := rfl

lemma tendsto_pure_compactTotal (j : ℕ) (hj : 1≤j) :
    Tendsto (compactTotal centerLimit (fun z=>‖z‖^(2*j))) atTop (nhds (2*(1+DeltaK j))) := by
  have hS : Summable (compactLocal (fun z=>‖z‖^(2*j))) := by
    change Summable (fun e => compactLocal (fun z=>‖z‖^(2*j)) e)
    simp only [compactLocal_mono_eq]
    exact summable_deltaTerm j hj
  unfold compactTotal
  simpa only [norm_one,one_pow,compactLocal_mono_eq,DeltaK] using
    tendsto_frozen_center_sum (fun z=>‖z‖^(2*j)) hS

lemma tendsto_poly_compactTotal (K : ℕ) (a : ℕ→ℝ) (ha : ∑ j∈range (K+1), a j=1)
    (hS : Summable (compactLocal (fun z=>‖polyEval K a z‖^2))) :
    Tendsto (compactTotal centerLimit (fun z=>‖polyEval K a z‖^2)) atTop (nhds (2*(1+compactDelta K a))) := by
  have h : polyEval K a 1=1 := by
    unfold polyEval
    simp only [one_pow,mul_one,← Complex.ofReal_sum,ha,Complex.ofReal_one]
  unfold compactTotal compactDelta
  simpa only [h,norm_one,one_pow] using
    tendsto_frozen_center_sum (fun z=>‖polyEval K a z‖^2) hS

lemma compactCenter_for_length (L : ℝ→ℕ) (hL : Tendsto L atTop atTop) :
    ∀ Q u, u∈centersAt Q → arcCoeff u.1≠0 →
      ‖centerLimit u‖≤1 ∧ Tendsto (fun X : ℝ=>dyadic (L X) (center u)) atTop (nhds (centerLimit u)) := by
  intro Q u hu hn
  have h := arcCoeff_ne_zero_squarefree hn
  exact ⟨norm_centerLimit_le_one hu h,(tendsto_center_dyadic hu h).comp hL⟩

lemma uniform_tail_outer_witness : UniformRamanujanTail cutoff :=
  uniformRamanujanTail_of_approximation singularSeries_partial cutoff cutoffAt_outer

lemma uniform_tail_inner_witness : UniformRamanujanTail innerCutoff :=
  uniformRamanujanTail_of_approximation singularSeries_partial innerCutoff cutoffAt_inner

lemma signedGRHMajor (w : Layout) (K : ℕ) (a : ℕ→ℝ) (ha : ∑ j∈range (K+1), a j=1)
    (hP : PrimeAdditiveEstimate w) (hdeg : ∀ j∈polySupport K a, 2≤j)
    (hSum : Summable (compactLocal (fun z=>‖polyEval K a z‖^2))) {d : ℝ} (hd : compactDelta K a≤d) :
    PolyMajorInput K a (inputPrimes w) bitLength major d :=
  poly_major_from_compact K a (inputPrimes w) bitLength major w centerLimit hd tendsto_bitLength_atTop
    (Eventually.of_forall bitLength_le_LL) (compactCenter_for_length bitLength tendsto_bitLength_atTop)
    (grh_compact_prime w hP) (fun _=>⟨arcRange_measurable _ _,arcRange_subset _ _⟩)
    (fun r=>(compact_core_grh r ((r:ℝ)+1) (by positivity)).mono (fun _ h=>h.1))
    (fun j hj=>pureMajor_of_model w (majorError_of_primeAdditive w hP) uniform_tail_outer_witness j (hdeg j hj))
    (fun j hj=>tendsto_pure_compactTotal j (by have := hdeg j hj; omega))
    (tendsto_poly_compactTotal K a ha hSum)

end
end Erdos10.Explicit.Signed
