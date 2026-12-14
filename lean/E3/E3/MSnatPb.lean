import Mathlib

/-!
# Theorem 10.31 (MS♮), piece P_b: the graph-pruned least-hit identity

For hit values `x q ∈ [0, 1]` (Boolean hits are the case `x q ∈ {0, 1}`), an available set `V` of
vertices (ordered as natural numbers) and a graph `adj`, put `F(W) = ∏_{q ∈ W} (1 − x q)`.

* `least_hit`: `F(V) = 1 − ∑_{q ∈ V} x q · F(V_{<q})` (exact).
* `least_hit_pruned`: `F(V) = 1 − ∑_{q ∈ V} x q · F(V_{<q} \ N(q)) + R(V)` with
  `0 ≤ R(V) ≤ ∑_{p < q in V, p ~ q} x p · x q`.
-/

namespace Erdos10.MSnat

open Finset

variable (x : ℕ → ℝ)

/-- `F(W) = ∏_{q ∈ W} (1 − x q)`. -/
def F (W : Finset ℕ) : ℝ := ∏ q ∈ W, (1 - x q)

variable {x}

theorem F_nonneg (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (W : Finset ℕ) : 0 ≤ F x W :=
  Finset.prod_nonneg fun q _ => by linarith [(hx q).2]

theorem F_le_one (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (W : Finset ℕ) : F x W ≤ 1 :=
  Finset.prod_le_one₀ (fun q _ => by linarith [(hx q).2]) (fun q _ => by linarith [(hx q).1])

/-- Weierstrass product inequality: `1 − F(W) ≤ ∑_{q ∈ W} x q`. -/
theorem one_sub_F_le (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (W : Finset ℕ) :
    1 - F x W ≤ ∑ q ∈ W, x q := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [F]
  | insert a W ha ih =>
    rw [Finset.sum_insert ha]
    unfold F at ih ⊢
    rw [Finset.prod_insert ha]
    have h0 := F_nonneg hx W
    have h1 := F_le_one hx W
    unfold F at h0 h1
    nlinarith [(hx a).1, (hx a).2]

/-- **Least-hit identity** (exact). -/
theorem least_hit (V : Finset ℕ) :
    F x V = 1 - ∑ q ∈ V, x q * F x (V.filter (· < q)) := by
  classical
  induction V using Finset.induction_on_max with
  | empty => simp [F]
  | insert m V hm ih =>
    have hmV : m ∉ V := fun h => lt_irrefl _ (hm m h)
    rw [Finset.sum_insert hmV]
    have hfm : (insert m V).filter (· < m) = V := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact absurd h (ne_of_lt hlt)
        · exact h
      · intro h; exact ⟨Or.inr h, hm q h⟩
    have hfq : ∀ q ∈ V, (insert m V).filter (· < q) = V.filter (· < q) := by
      intro q hq
      ext p; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact absurd (h ▸ hlt) (not_lt.2 (hm q hq).le)
        · exact ⟨h, hlt⟩
      · rintro ⟨h, hlt⟩; exact ⟨Or.inr h, hlt⟩
    rw [hfm, Finset.sum_congr rfl fun q hq => by rw [hfq q hq]]
    unfold F at ih ⊢
    rw [Finset.prod_insert hmV]
    linarith [ih]

/-- Pruning a set changes `F` by at most the hits removed. -/
theorem F_filter_sub (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ F x (A.filter (fun p => ¬ P p)) - F x A ∧
      F x (A.filter (fun p => ¬ P p)) - F x A ≤ ∑ p ∈ A.filter P, x p := by
  have hsplit : F x A = F x (A.filter (fun p => ¬ P p)) * F x (A.filter P) := by
    unfold F
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have h0 := F_nonneg hx (A.filter (fun p => ¬ P p))
  have h1 := F_le_one hx (A.filter (fun p => ¬ P p))
  have h2 := F_nonneg hx (A.filter P)
  have h3 := F_le_one hx (A.filter P)
  have h4 := one_sub_F_le hx (A.filter P)
  constructor
  · nlinarith
  · nlinarith

/-- The remainder of the pruned identity. -/
def Rem (adj : ℕ → ℕ → Prop) [DecidableRel adj] (V : Finset ℕ) : ℝ :=
  ∑ q ∈ V, x q * (F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) - F x (V.filter (· < q)))

/-- **Graph-pruned least-hit identity**. -/
theorem least_hit_pruned (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (V : Finset ℕ) :
    F x V = 1 - ∑ q ∈ V, x q * F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) + Rem (x := x) adj V ∧
      0 ≤ Rem (x := x) adj V ∧
      Rem (x := x) adj V ≤ ∑ q ∈ V, ∑ p ∈ (V.filter (· < q)).filter (fun p => adj p q), x p * x q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [least_hit V]
    unfold Rem
    rw [← sub_eq_zero]
    rw [show (1 - ∑ q ∈ V, x q * F x (V.filter (· < q))) -
        (1 - ∑ q ∈ V, x q * F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) +
          ∑ q ∈ V, x q * (F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) - F x (V.filter (· < q)))) =
        ∑ q ∈ V, (x q * F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) - x q * F x (V.filter (· < q)) -
          x q * (F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) - F x (V.filter (· < q)))) by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring]
    exact Finset.sum_eq_zero fun q _ => by ring
  · unfold Rem
    exact Finset.sum_nonneg fun q _ =>
      mul_nonneg (hx q).1 (F_filter_sub hx (V.filter (· < q)) (fun p => adj p q)).1
  · unfold Rem
    apply Finset.sum_le_sum
    intro q _
    have h := (F_filter_sub hx (V.filter (· < q)) (fun p => adj p q)).2
    calc x q * (F x ((V.filter (· < q)).filter (fun p => ¬ adj p q)) - F x (V.filter (· < q)))
        ≤ x q * ∑ p ∈ (V.filter (· < q)).filter (fun p => adj p q), x p :=
          mul_le_mul_of_nonneg_left h (hx q).1
      _ = ∑ p ∈ (V.filter (· < q)).filter (fun p => adj p q), x p * x q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring

end Erdos10.MSnat

/-! ### The gated, graph-pruned expansion tree and its pointwise bracket -/

namespace Erdos10.MSnat

open Finset

variable (x : ℕ → ℝ) (adm : List ℕ → ℕ → Bool) (adj : ℕ → ℕ → Bool)

/-- Available set of the child `q` of an available set `W`: smaller vertices, not adjacent to `q`. -/
def child (W : Finset ℕ) (q : ℕ) : Finset ℕ := (W.filter (· < q)).filter (fun p => ¬ adj p q)

/-- Edge sum `∑_{p < q in W, p ~ q} x p x q`. -/
def edgeSum (W : Finset ℕ) : ℝ := ∑ q ∈ W, ∑ p ∈ (W.filter (· < q)).filter (fun p => adj p q), x p * x q

/-- Alternating retained-prefix sum `∑_{S ⊇ pre retained} (−1)^{|S|} x_{S \ pre}` (fuel `n`). -/
def wsum : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, pre, _ => (-1) ^ pre.length
  | n + 1, pre, W => (-1) ^ pre.length +
      ∑ q ∈ W.filter (fun q => adm pre q), x q * wsum n (pre ++ [q]) (child adj W q)

/-- Boundary sum over first omitted children, with absolute signs. -/
def bsum : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, pre, W =>
      ∑ q ∈ W.filter (fun q => ¬ adm pre q), (-1) ^ (pre.length + 1) * (x q * F x (child adj W q)) +
      ∑ q ∈ W.filter (fun q => adm pre q), x q * bsum n (pre ++ [q]) (child adj W q)

/-- Accumulated pruning remainders `∑_S (−1)^{|S|} x_S R(V_S)`. -/
def rsum : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, pre, W => (-1) ^ pre.length * Rem (x := x) (fun p q => adj p q) W +
      ∑ q ∈ W.filter (fun q => adm pre q), x q * rsum n (pre ++ [q]) (child adj W q)

/-- Edge corrections at prefixes of a given parity. -/
def esum (par : ℕ) : ℕ → List ℕ → Finset ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, pre, W => (if pre.length % 2 = par then edgeSum x adj W else 0) +
      ∑ q ∈ W.filter (fun q => adm pre q), x q * esum par n (pre ++ [q]) (child adj W q)

variable {x adm adj}

theorem card_child_lt (W : Finset ℕ) {q : ℕ} (hq : q ∈ W) : (child adj W q).card < W.card := by
  apply Finset.card_lt_card
  refine ⟨fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1, fun h => ?_⟩
  have := h hq
  exact lt_irrefl q (Finset.mem_filter.1 (Finset.mem_filter.1 this).1).2

/-- **The expansion identity**: `(−1)^{|pre|} F(W) = wsum + bsum + rsum` (fuel `n ≥ |W|`). -/
theorem expand (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), W.card ≤ n →
      (-1) ^ pre.length * F x W = wsum x adm adj n pre W + bsum x adm adj n pre W + rsum x adm adj n pre W := by
  intro n
  induction n with
  | zero =>
    intro pre W hW
    have : W = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    simp [F, wsum, bsum, rsum]
  | succ n ih =>
    intro pre W hW
    obtain ⟨hid, -, -⟩ := least_hit_pruned hx (fun p q => adj p q) W
    have hchild : ∀ q ∈ W, (-1) ^ (pre ++ [q]).length * F x (child adj W q) =
        wsum x adm adj n (pre ++ [q]) (child adj W q) + bsum x adm adj n (pre ++ [q]) (child adj W q) +
          rsum x adm adj n (pre ++ [q]) (child adj W q) := fun q hq =>
      ih _ _ (by have := card_child_lt (adj := adj) W hq; omega)
    simp only [wsum, bsum, rsum]
    have hsplit := Finset.sum_filter_add_sum_filter_not W (fun q => adm pre q)
      (fun q => x q * F x ((W.filter (· < q)).filter (fun p => ¬ adj p q)))
    have hadm : ∑ q ∈ W.filter (fun q => adm pre q), x q * F x ((W.filter (· < q)).filter (fun p => ¬ adj p q)) =
        (-1) ^ (pre.length + 1) * ∑ q ∈ W.filter (fun q => adm pre q),
          x q * (wsum x adm adj n (pre ++ [q]) (child adj W q) + bsum x adm adj n (pre ++ [q]) (child adj W q) +
            rsum x adm adj n (pre ++ [q]) (child adj W q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have h := hchild q (Finset.mem_filter.1 hq).1
      rw [List.length_append, List.length_singleton] at h
      rw [← h]
      unfold child
      have : ((-1 : ℝ) ^ (pre.length + 1)) * (-1) ^ (pre.length + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc x q * F x ((W.filter (· < q)).filter (fun p => ¬ adj p q))
          = ((-1 : ℝ) ^ (pre.length + 1) * (-1) ^ (pre.length + 1)) *
              (x q * F x ((W.filter (· < q)).filter (fun p => ¬ adj p q))) := by rw [this, one_mul]
        _ = _ := by ring
    rw [hid, ← hsplit, hadm]
    set L := pre.length
    set s : ℝ := (-1) ^ L
    have hs : s * s = 1 := by simp only [s]; rw [← mul_pow]; norm_num
    have hs1 : ((-1 : ℝ) ^ (L + 1)) = -s := by simp only [s]; rw [pow_succ]; ring
    set Sw := ∑ q ∈ W.filter (fun q => adm pre q), x q * wsum x adm adj n (pre ++ [q]) (child adj W q)
    set Sb := ∑ q ∈ W.filter (fun q => adm pre q), x q * bsum x adm adj n (pre ++ [q]) (child adj W q)
    set Sr := ∑ q ∈ W.filter (fun q => adm pre q), x q * rsum x adm adj n (pre ++ [q]) (child adj W q)
    have hA : ∑ q ∈ W.filter (fun q => adm pre q),
        x q * (wsum x adm adj n (pre ++ [q]) (child adj W q) + bsum x adm adj n (pre ++ [q]) (child adj W q) +
          rsum x adm adj n (pre ++ [q]) (child adj W q)) = Sw + Sb + Sr := by
      simp only [Sw, Sb, Sr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hB : ∑ q ∈ W.filter (fun q => ¬ adm pre q), (-1) ^ (L + 1) * (x q * F x (child adj W q)) =
        (-1) ^ (L + 1) * ∑ q ∈ W.filter (fun q => ¬ adm pre q), x q * F x ((W.filter (· < q)).filter (fun p => ¬ adj p q)) := by
      rw [Finset.mul_sum]; rfl
    rw [hA, hB, hs1]
    linear_combination (Sw + Sb + Sr) * hs

theorem bsum_nonpos (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (hodd : ∀ pre q, adm pre q = false → Odd (pre.length + 1)) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), bsum x adm adj n pre W ≤ 0 := by
  intro n
  induction n with
  | zero => intro pre W; simp [bsum]
  | succ n ih =>
    intro pre W
    simp only [bsum]
    apply add_nonpos
    · apply Finset.sum_nonpos
      intro q hq
      have hna : adm pre q = false := by simpa using (Finset.mem_filter.1 hq).2
      rw [(hodd pre q hna).neg_one_pow]
      have := mul_nonneg (hx q).1 (F_nonneg hx (child adj W q))
      linarith
    · exact Finset.sum_nonpos fun q _ => mul_nonpos_of_nonneg_of_nonpos (hx q).1 (ih _ _)

theorem bsum_nonneg (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (heven : ∀ pre q, adm pre q = false → Even (pre.length + 1)) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), 0 ≤ bsum x adm adj n pre W := by
  intro n
  induction n with
  | zero => intro pre W; simp [bsum]
  | succ n ih =>
    intro pre W
    simp only [bsum]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro q hq
      have hna : adm pre q = false := by simpa using (Finset.mem_filter.1 hq).2
      rw [(heven pre q hna).neg_one_pow, one_mul]
      exact mul_nonneg (hx q).1 (F_nonneg hx (child adj W q))
    · exact Finset.sum_nonneg fun q _ => mul_nonneg (hx q).1 (ih _ _)

theorem Rem_le_edgeSum (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (W : Finset ℕ) :
    0 ≤ Rem (x := x) (fun p q => adj p q) W ∧ Rem (x := x) (fun p q => adj p q) W ≤ edgeSum x adj W := by
  obtain ⟨-, h0, h1⟩ := least_hit_pruned hx (fun p q => adj p q) W
  exact ⟨h0, h1⟩

theorem rsum_le (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), rsum x adm adj n pre W ≤ esum x adm adj 0 n pre W := by
  intro n
  induction n with
  | zero => intro pre W; simp [rsum, esum]
  | succ n ih =>
    intro pre W
    simp only [rsum, esum]
    obtain ⟨h0, h1⟩ := Rem_le_edgeSum (adj := adj) hx W
    apply add_le_add
    · rcases Nat.even_or_odd pre.length with he | ho
      · rw [he.neg_one_pow, one_mul, if_pos (Nat.even_iff.1 he)]; exact h1
      · rw [ho.neg_one_pow, if_neg (by have := Nat.odd_iff.1 ho; omega)]; linarith
    · exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih _ _) (hx q).1

theorem rsum_ge (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) :
    ∀ (n : ℕ) (pre : List ℕ) (W : Finset ℕ), -esum x adm adj 1 n pre W ≤ rsum x adm adj n pre W := by
  intro n
  induction n with
  | zero => intro pre W; simp [rsum, esum]
  | succ n ih =>
    intro pre W
    simp only [rsum, esum, neg_add, ← Finset.sum_neg_distrib]
    obtain ⟨h0, h1⟩ := Rem_le_edgeSum (adj := adj) hx W
    apply add_le_add
    · rcases Nat.even_or_odd pre.length with he | ho
      · rw [he.neg_one_pow, one_mul, if_neg (by have := Nat.even_iff.1 he; omega)]; linarith
      · rw [ho.neg_one_pow, if_pos (Nat.odd_iff.1 ho)]; linarith
    · exact Finset.sum_le_sum fun q _ => by
        have := mul_le_mul_of_nonneg_left (ih (pre ++ [q]) (child adj W q)) (hx q).1
        linarith

/-- **Pointwise upper weight**: if children are omitted only at odd depth,
`F(W) ≤ wsum + (edge corrections at even prefixes)`. -/
theorem upper_bracket (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (hodd : ∀ pre q, adm pre q = false → Odd (pre.length + 1)) (W : Finset ℕ) :
    F x W ≤ wsum x adm adj W.card [] W + esum x adm adj 0 W.card [] W := by
  have h := expand (adm := adm) (adj := adj) hx W.card [] W le_rfl
  simp only [List.length_nil, pow_zero, one_mul] at h
  have h1 := bsum_nonpos (adj := adj) hx hodd W.card [] W
  have h2 := rsum_le (adm := adm) (adj := adj) hx W.card [] W
  linarith

/-- **Pointwise lower weight**: if children are omitted only at even depth,
`wsum − (edge corrections at odd prefixes) ≤ F(W)`. -/
theorem lower_bracket (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1)
    (heven : ∀ pre q, adm pre q = false → Even (pre.length + 1)) (W : Finset ℕ) :
    wsum x adm adj W.card [] W - esum x adm adj 1 W.card [] W ≤ F x W := by
  have h := expand (adm := adm) (adj := adj) hx W.card [] W le_rfl
  simp only [List.length_nil, pow_zero, one_mul] at h
  have h1 := bsum_nonneg (adj := adj) hx heven W.card [] W
  have h2 := rsum_ge (adm := adm) (adj := adj) hx W.card [] W
  linarith

end Erdos10.MSnat
