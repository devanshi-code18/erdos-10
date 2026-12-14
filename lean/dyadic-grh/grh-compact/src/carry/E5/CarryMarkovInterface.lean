import Mathlib

/-! # Finite-law interface for the Markov carry bound -/

namespace E5.Carry.Markov

open Finset Filter
open scoped Topology

noncomputable section

/-- A probability law on the `r` output bits; values outside the range are ignored. -/
structure WordLaw (r : ℕ) where
  mass : ℕ → ℝ
  nonneg : ∀ s ∈ range (2^r), 0 ≤ mass s
  total : ∑ s ∈ range (2^r), mass s = 1

def collision {r : ℕ} (μ : WordLaw r) : ℝ :=
  ∑ s ∈ range (2^r), (μ.mass s)^2

/-- Pair average over two independent words, reduced to the `r` low sum bits. -/
def pairAvg {r : ℕ} (μ : WordLaw r) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (2^r), ∑ t ∈ range (2^r), μ.mass s * μ.mass t * g ((s+t)%2^r)

/-- `e` is a collision exponent in nats, `v` the output weight rate. The digit
weight is an explicit argument so this interface is independent of the binary-digit library. -/
def SourceLaw (weight : ℕ → ℕ) (e v η : ℝ) : Prop :=
  ∃ A B κ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < κ ∧
    ∀ᶠ r : ℕ in atTop, ∃ μ : WordLaw r,
      collision μ ≤ A * Real.exp (-e * (r:ℝ)) ∧
      pairAvg μ (fun t => if (v+η)*(r:ℝ) < (weight t:ℝ) then 1 else 0) ≤
        B * Real.exp (-κ * (r:ℝ))

abbrev states (d : ℕ) : Finset ℕ := range (2^d)

/-- The two states that can emit the last bit and land at `t`. -/
def predecessor (d t k : ℕ) : ℕ := t/2+k*2^(d-1)

def emit (a : ℕ → ℝ) (s b : ℕ) : ℝ := if b=0 then 1-a s else a s

def incomingCarry (i j c : ℕ) : ℕ := (i%2+j%2+c)/2

/-- Stationary masses in sparse predecessor form. The joint state is the pair of
input shift registers, followed by its outgoing carry (0 or 1). -/
structure BinarySource (d : ℕ) where
  probOne : ℕ → ℝ
  stateMass : ℕ → ℝ
  jointMass : ℕ → ℕ → ℕ → ℝ
  depth_pos : 0 < d
  prob_open : ∀ s ∈ states d, 0 < probOne s ∧ probOne s < 1
  state_nonneg : ∀ s ∈ states d, 0 ≤ stateMass s
  state_total : ∑ s ∈ states d, stateMass s = 1
  state_step : ∀ t ∈ states d,
    (∑ k ∈ range 2, stateMass (predecessor d t k) * emit probOne (predecessor d t k) (t%2)) =
      stateMass t
  joint_nonneg : ∀ i ∈ states d, ∀ j ∈ states d, ∀ c ∈ range 2, 0 ≤ jointMass i j c
  joint_marginal : ∀ i ∈ states d, ∀ j ∈ states d,
    jointMass i j 0+jointMass i j 1=stateMass i*stateMass j
  joint_step : ∀ i ∈ states d, ∀ j ∈ states d, ∀ c ∈ range 2,
    (∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
      if incomingCarry i j b=c then
        jointMass (predecessor d i k) (predecessor d j l) b *
          emit probOne (predecessor d i k) (i%2) * emit probOne (predecessor d j l) (j%2)
      else 0) = jointMass i j c

namespace BinarySource

/-- Source Shannon entropy per bit, in nats. -/
def entropy {d : ℕ} (S : BinarySource d) : ℝ :=
  ∑ s ∈ states d, S.stateMass s * Real.binEntropy (S.probOne s)

def inputRate {d : ℕ} (S : BinarySource d) : ℝ :=
  ∑ s ∈ states d, S.stateMass s * (s%2:ℕ)

def carryRate {d : ℕ} (S : BinarySource d) : ℝ :=
  ∑ i ∈ states d, ∑ j ∈ states d, S.jointMass i j 1

def outputRate {d : ℕ} (S : BinarySource d) : ℝ := 2*S.inputRate-S.carryRate

end BinarySource

end
end E5.Carry.Markov
