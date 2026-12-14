import E5.WeightedMomentBarrierStatement

/-! # Common interface for the weighted-moment barrier shards -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

/-- `⟨j,k⟩` represents the half-open cell `[k·2^j,(k+1)·2^j)`. -/
structure Cell where
  level : ℕ
  index : ℕ
  deriving DecidableEq

namespace Cell

def len (J : Cell) : ℕ := 2^J.level

def lo (J : Cell) : ℕ := J.index * J.len

def hi (J : Cell) : ℕ := (J.index+1) * J.len

def points (J : Cell) : Finset ℕ := Ico J.lo J.hi

def span (J : Cell) : Set ℝ := Set.Ico (J.lo : ℝ) (J.hi : ℝ)

def child (J : Cell) (side : Bool) : Cell := ⟨J.level - 1, 2*J.index + side.toNat⟩

def parent (J : Cell) : Cell := ⟨J.level + 1, J.index / 2⟩

def mass (J : Cell) (w : Weights) : ℝ := ∑ p ∈ J.points.filter Nat.Prime, w p * Real.log (p:ℝ)

lemma len_pos (J : Cell) : 0 < J.len := by unfold len; positivity

lemma hi_eq (J : Cell) : J.hi = J.lo + J.len := by unfold hi lo; rw [Nat.add_mul,one_mul]

lemma lo_lt_hi (J : Cell) : J.lo < J.hi := by rw [hi_eq]; exact Nat.lt_add_of_pos_right J.len_pos

lemma mem_span_iff (J : Cell) (p : ℕ) : (p:ℝ) ∈ J.span ↔ p ∈ J.points := by
  simp [span,points]

end Cell

/-- Band `L` consists of positive integers with exactly `L` binary digits when `L > 0`. -/
def bandBase (L : ℕ) : ℕ := 2^(L-1)

def bandCell (L : ℕ) : Cell := ⟨L-1, 1⟩

def inBand (L : ℕ) (J : Cell) : Prop := 0 < L ∧ bandBase L ≤ J.lo ∧ J.hi ≤ 2^L

def forbidden (c : ℝ) (L p : ℕ) : Prop := ((L - E4.wt p : ℕ) : ℝ) ≤ c*(L:ℝ)

def forbiddenMass (c : ℝ) (L : ℕ) (J : Cell) : ℝ :=
  ∑ p ∈ (J.points.filter Nat.Prime).filter (forbidden c L), Real.log (p:ℝ)

def Bad (c : ℝ) (L : ℕ) (J : Cell) : Prop := J.mass unitWeights < 2*forbiddenMass c L J

/-- Only geometric and nonnegative baseline data; no hard estimate is assumed here. -/
structure ValidCells (c : ℝ) (L : ℕ) (S : Finset Cell) : Prop where
  inside : ∀ J ∈ S, inBand L J
  disjoint : (↑S : Set Cell).PairwiseDisjoint Cell.span
  badChild : ∀ J ∈ S, 0 < J.level ∧ ∃ side : Bool, Bad c L (J.child side)
  touchesForbidden : ∀ J ∈ S, ∃ p ∈ J.points, p.Prime ∧ forbidden c L p

/-- The finite cells and one common set of weights across all bands. Construction is a theorem. -/
structure Compensation (c : ℝ) (S : ℕ → Finset Cell) (w : Weights) : Prop where
  valid : ∀ L, ValidCells c L (S L)
  bounded : BoundedWeights w
  matchesOff : ∀ p : ℕ, p.Prime → (∀ L : ℕ, ∀ J ∈ S L, p ∉ J.points) → w p = 1
  conserves : ∀ L : ℕ, ∀ J ∈ S L, J.mass w = J.mass unitWeights
  excludes : MersenneExcluded w c

/-- Uniform in both the real band size and the dyadic scale; denominator kept positive by multiplication. -/
def CellCount (S : ℕ → Finset Cell) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ j : ℕ,
    (((S L).filter (fun J => J.level = j)).card : ℝ) * (2:ℝ)^(2*j) ≤
      C*(bandBase L:ℝ)*(Real.log (bandBase L : ℝ))^2

end
end Erdos10.WeightedBarrier
