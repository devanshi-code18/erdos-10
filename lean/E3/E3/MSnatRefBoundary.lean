import E3.MSnatPrunedTree

/-!
# Nonnegative boundary sums for the decreasing-prime tree

The absolute boundary of a fixed-parity gate has no cancellation. Intersecting two
admission rules is subadditive for these boundary costs.
-/

namespace E3.MS.Ref

open Finset Erdos10.MSnat

abbrev Admit := List ℕ → ℕ → Bool

def noAdj : ℕ → ℕ → Bool := fun _ _ => false

@[simp] lemma child_noAdj (W : Finset ℕ) (q : ℕ) : child noAdj W q = W.filter (· < q) := by
  simp [child, noAdj]

@[simp] lemma rem_noAdj (x : ℕ → ℝ) (W : Finset ℕ) : Rem (x := x) (fun p q => noAdj p q) W = 0 := by
  simp [Rem, noAdj]

lemma rsum_noAdj (x : ℕ → ℝ) (A : Admit) (n : ℕ) (pre : List ℕ) (W : Finset ℕ) :
    rsum x A noAdj n pre W = 0 := by
  induction n generalizing pre W with
  | zero => rfl
  | succ n ih => simp [rsum, ih]

/-- Sum of the positive weights of the first rejected children. -/
def boundary (x : ℕ → ℝ) (A : Admit) : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, _, _ => 0
  | n+1, pre, W => ∑ q ∈ W, x q *
      (if A pre q then boundary x A n (pre ++ [q]) (W.filter (· < q)) else F x (W.filter (· < q)))

lemma boundary_nonneg {x : ℕ → ℝ} (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (A : Admit)
    (n : ℕ) (pre : List ℕ) (W : Finset ℕ) : 0 ≤ boundary x A n pre W := by
  induction n generalizing pre W with
  | zero => simp [boundary]
  | succ n ih =>
      apply sum_nonneg
      intro q _
      apply mul_nonneg (hx q).1
      split_ifs
      · exact ih _ _
      · exact F_nonneg hx _

lemma bsum_eq_signed_boundary (x : ℕ → ℝ) (A : Admit) (s : ℝ)
    (hs : ∀ pre q, A pre q = false → (-1 : ℝ) ^ (pre.length + 1) = s)
    (n : ℕ) (pre : List ℕ) (W : Finset ℕ) :
    bsum x A noAdj n pre W = s * boundary x A n pre W := by
  induction n generalizing pre W with
  | zero => simp [bsum, boundary]
  | succ n ih =>
      simp only [bsum, child_noAdj, boundary, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      cases h : A pre q
      · simp [h, hs pre q h]
      · simp [h, ih, mul_left_comm]

lemma boundary_eq_abs_bsum {x : ℕ → ℝ} (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (A : Admit) (s : ℝ)
    (hs : ∀ pre q, A pre q = false → (-1 : ℝ) ^ (pre.length + 1) = s) (hs' : |s| = 1)
    (n : ℕ) (pre : List ℕ) (W : Finset ℕ) : boundary x A n pre W = |bsum x A noAdj n pre W| := by
  rw [bsum_eq_signed_boundary x A s hs, abs_mul, hs', one_mul, abs_of_nonneg (boundary_nonneg hx _ _ _ _)]

lemma boundary_and_le {x : ℕ → ℝ} (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (A B : Admit)
    (n : ℕ) (pre : List ℕ) (W : Finset ℕ) :
    boundary x (fun pre q => A pre q && B pre q) n pre W ≤ boundary x A n pre W + boundary x B n pre W := by
  induction n generalizing pre W with
  | zero => simp [boundary]
  | succ n ih =>
      simp only [boundary, ← Finset.sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hx q).1
      by_cases hA : A pre q = true
      · by_cases hB : B pre q = true
        · simpa only [hA, hB, Bool.true_and, if_true] using ih (pre ++ [q]) (W.filter (· < q))
        · have hB' : B pre q = false := Bool.eq_false_iff.mpr hB
          simp [hA, hB', boundary_nonneg hx]
      · have hA' : A pre q = false := Bool.eq_false_iff.mpr hA
        by_cases hB : B pre q = true
        · simp [hA', hB, boundary_nonneg hx]
        · have hB' : B pre q = false := Bool.eq_false_iff.mpr hB
          simp [hA', hB', F_nonneg hx]

/-- Prefix reindexing for a recursion whose remaining vertices lie in a fixed set. -/
lemma boundary_prepend_congr (x : ℕ → ℝ) (A B : Admit) (pre : List ℕ) (L : Finset ℕ)
    (h : ∀ trail : List ℕ, (∀ q ∈ trail, q ∈ L) → ∀ q ∈ L, A (pre ++ trail) q = B trail q)
    (n : ℕ) (trail : List ℕ) (ht : ∀ q ∈ trail, q ∈ L) (W : Finset ℕ) (hW : W ⊆ L) :
    boundary x A n (pre ++ trail) W = boundary x B n trail W := by
  induction n generalizing trail W with
  | zero => rfl
  | succ n ih =>
      unfold boundary
      refine sum_congr rfl fun q hq => ?_
      rw [h trail ht q (hW hq), List.append_assoc]
      cases hB : B trail q
      · simp [hB]
      · simp only [hB, if_true]
        congr 1
        apply ih (trail ++ [q]) _ (W.filter (· < q)) ((filter_subset _ _).trans hW)
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ht p hp
        · exact hW hq

/-- The one-gate admission rule, in the shared set-gate notation with the low cutoff at zero. -/
noncomputable def oneGate (D : ℝ) (par : ℕ) : Admit := PT.admL (PT.admG 10 D D 0 par)

/-- The additional low-prime rule alone. The parity is still that of the entire prefix. -/
noncomputable def lowGate (D xc : ℝ) (par : ℕ) : Admit := fun pre q =>
  if (q : ℝ) ≤ xc then PT.admG 10 D D 0 par pre.length (pre.toFinset.filter (fun p : ℕ => (p:ℝ) ≤ xc)) q else true

/-- Both gates of the MS-natural tree. -/
noncomputable def bothGates (D₀ Ds xc : ℝ) (par : ℕ) : Admit :=
  PT.admL (PT.admG 10 D₀ Ds xc par)

lemma oneGate_test {D : ℝ} {par : ℕ} {pre : List ℕ} {q : ℕ} (hq : 0 < q) :
    oneGate D par pre q = true ↔ pre.length % 2 ≠ par ∨
      (∏ p ∈ pre.toFinset, (p:ℝ)) * (q:ℝ) ^ ((10:ℝ)+1) ≤ D := by
  have hq' : ¬ (q : ℝ) ≤ 0 := not_le.mpr (by exact_mod_cast hq)
  simp [oneGate, PT.admL, PT.admG, PT.gateP, hq']

lemma lowGate_test {D xc : ℝ} {par : ℕ} {pre : List ℕ} {q : ℕ} (hq : 0 < q) :
    lowGate D xc par pre q = true ↔ pre.length % 2 ≠ par ∨
      ((q:ℝ) ≤ xc → (∏ p ∈ pre.toFinset.filter (fun p : ℕ => (p:ℝ) ≤ xc), (p:ℝ)) *
        (q:ℝ) ^ ((10:ℝ)+1) ≤ D) := by
  have hq' : ¬ (q : ℝ) ≤ 0 := not_le.mpr (by exact_mod_cast hq)
  by_cases h : (q:ℝ) ≤ xc <;> simp [lowGate, PT.admG, PT.gateP, h, hq']

lemma bothGates_and {D₀ Ds xc : ℝ} {par : ℕ} {pre : List ℕ} {q : ℕ} (hq : 0 < q) :
    bothGates D₀ Ds xc par pre q = (oneGate D₀ par pre q && lowGate Ds xc par pre q) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, oneGate_test hq, lowGate_test hq]
  unfold bothGates PT.admL PT.admG
  rw [decide_eq_true_eq]
  unfold PT.gateP
  constructor
  · rintro (h | ⟨hg,hs⟩)
    · exact ⟨Or.inl h,Or.inl h⟩
    · exact ⟨Or.inr hg,Or.inr hs⟩
  · rintro ⟨h₁,h₂⟩
    by_cases hp : pre.length % 2 = par
    · exact Or.inr ⟨h₁.resolve_left (fun h => h hp), h₂.resolve_left (fun h => h hp)⟩
    · exact Or.inl hp

lemma boundary_congr_on (x : ℕ → ℝ) (A B : Admit) (n : ℕ) (pre : List ℕ) (W : Finset ℕ)
    (h : ∀ t q, q ∈ W → A t q = B t q) : boundary x A n pre W = boundary x B n pre W := by
  induction n generalizing pre W with
  | zero => rfl
  | succ n ih =>
      simp only [boundary]
      refine sum_congr rfl fun q hq => ?_
      rw [h pre q hq, ih _ _ (fun t p hp => h t p (mem_filter.mp hp).1)]

lemma boundary_both_le {x : ℕ → ℝ} (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (D₀ Ds xc : ℝ) (par n : ℕ) (pre : List ℕ) (W : Finset ℕ) (hW : ∀ q ∈ W, 0 < q) :
    boundary x (bothGates D₀ Ds xc par) n pre W ≤
      boundary x (oneGate D₀ par) n pre W + boundary x (lowGate Ds xc par) n pre W := by
  rw [boundary_congr_on x _ (fun pre q => oneGate D₀ par pre q && lowGate Ds xc par pre q) n pre W
    (fun _ q hq => bothGates_and (hW q hq))]
  exact boundary_and_le hx _ _ _ _ _

lemma bsum_gate_sign {β D₀ Ds xc : ℝ} {par : ℕ}
    (pre : List ℕ) (q : ℕ) (h : PT.admL (PT.admG β D₀ Ds xc par) pre q = false) :
    (-1 : ℝ) ^ (pre.length + 1) = (-1 : ℝ) ^ (par+1) := by
  have hp : pre.length % 2 = par := by
    simp only [PT.admL, PT.admG, decide_eq_false_iff_not, not_or, not_not] at h
    exact h.1
  have he : pre.length = 2*(pre.length/2) + par := by omega
  rw [he, add_assoc, pow_add, pow_mul]
  norm_num

lemma abs_boundary_eq_ref (x : ℕ → ℝ) (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (β D₀ Ds xc : ℝ) (par n : ℕ) (W : Finset ℕ) (hn : W.card ≤ n) :
    boundary x (PT.admL (PT.admG β D₀ Ds xc par)) n [] W =
      |wsum x (PT.admL (PT.admG β D₀ Ds xc par)) noAdj n [] W - F x W| := by
  let A := PT.admL (PT.admG β D₀ Ds xc par)
  have h := expand (adm := A) (adj := noAdj) hx n [] W hn
  simp only [List.length_nil, pow_zero, one_mul, rsum_noAdj, add_zero] at h
  rw [boundary_eq_abs_bsum hx A ((-1:ℝ)^(par+1)) bsum_gate_sign (by simp) n [] W, ← abs_neg]
  congr 1
  linarith only [h]

end E3.MS.Ref
