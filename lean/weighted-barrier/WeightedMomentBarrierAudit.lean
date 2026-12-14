import E5.WeightedMomentBarrier

open Erdos10.WeightedBarrier

#check weighted_moment_barrier
#check no_black_box_below_cRH
#check weighted_moment_barrier_sharp

open Filter in
example : PointwiseInput unitWeights → Selberg2Input unitWeights →
    ∀ c : ℝ, c < E4.cRH → ∃ w : Weights,
      BoundedWeights w ∧
      (∀ᶠ L : ℕ in atTop, ∀ p : ℕ, p.Prime → p ≤ 2^L-1 → 0 < w p →
        c*(L : ℝ) < (E4.wt (2^L-1-p) : ℝ)) ∧
      PointwiseInput w ∧ Selberg2Input w ∧ TiltPerturbation w ∧ CylinderPerturbation w :=
  weighted_moment_barrier

example : InputClass unitWeights → ∀ c : ℝ, c < E4.cRH →
    ¬ (∀ w : Weights, InputClass w → BudgetEventually w c) :=
  no_black_box_below_cRH

example : InputClass unitWeights → IsLeast
    {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ w : Weights, InputClass w → BudgetEventually w (c+ε)} E4.cRH :=
  weighted_moment_barrier_sharp

#print axioms Erdos10.WeightedBarrier.weighted_moment_barrier
#print axioms Erdos10.WeightedBarrier.no_black_box_below_cRH
#print axioms Erdos10.WeightedBarrier.weighted_moment_barrier_sharp
#print axioms Erdos10.WeightedBarrier.budget_eventually_of_selberg
#print axioms Erdos10.WeightedBarrier.no_short_mersenne_powerlist
