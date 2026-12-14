import E3.MSnatRefBoundary

/-! # Splitting the low gate at the high/low cutoff -/

namespace E3.MS.Ref

open Finset Erdos10.MSnat

open Classical in
noncomputable def lowPart (w : ℝ) (W : Finset ℕ) : Finset ℕ :=
  W.filter (fun q : ℕ => (q:ℝ) ≤ w)

open Classical in
noncomputable def highPart (w : ℝ) (W : Finset ℕ) : Finset ℕ :=
  W.filter (fun q : ℕ => ¬ (q:ℝ) ≤ w)

lemma mem_lowPart {w : ℝ} {W : Finset ℕ} {q : ℕ} : q ∈ lowPart w W ↔ q ∈ W ∧ (q:ℝ) ≤ w := by
  simp [lowPart]

lemma mem_highPart {w : ℝ} {W : Finset ℕ} {q : ℕ} : q ∈ highPart w W ↔ q ∈ W ∧ w < (q:ℝ) := by
  simp [highPart]

lemma child_low_of_low {w : ℝ} (W : Finset ℕ) (q : ℕ) (hq : (q:ℝ) ≤ w) :
    (lowPart w W).filter (· < q) = W.filter (· < q) := by
  ext p
  simp only [mem_filter, mem_lowPart]
  have h (hp : p < q) : (p:ℝ) ≤ w := (by exact_mod_cast hp.le : (p:ℝ) ≤ q).trans hq
  exact ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp => ⟨⟨hp.1,h hp.2⟩,hp.2⟩⟩

lemma low_child_of_high {w : ℝ} (W : Finset ℕ) (q : ℕ) (hq : w < (q:ℝ)) :
    lowPart w (W.filter (· < q)) = lowPart w W := by
  ext p
  simp only [mem_lowPart, mem_filter]
  have h (hp : (p:ℝ) ≤ w) : p < q := by exact_mod_cast hp.trans_lt hq
  exact ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp => ⟨⟨hp.1,h hp.2⟩,hp.2⟩⟩

lemma high_child (w : ℝ) (W : Finset ℕ) (q : ℕ) :
    highPart w (W.filter (· < q)) = (highPart w W).filter (· < q) := by
  ext p
  simp only [mem_highPart,mem_filter]
  tauto

lemma low_toFinset_append {w : ℝ} {pre trail : List ℕ}
    (hpre : ∀ q ∈ pre, w < (q:ℝ)) (ht : ∀ q ∈ trail, (q:ℝ) ≤ w) :
    lowPart w (pre ++ trail).toFinset = trail.toFinset := by
  ext q
  simp only [mem_lowPart, List.mem_toFinset, List.mem_append]
  exact ⟨fun h => h.1.resolve_left (fun hq => (not_lt.mpr h.2) (hpre q hq)), fun h => ⟨.inr h,ht q h⟩⟩

lemma lowGate_prefix {D w : ℝ} {par q : ℕ} {pre trail : List ℕ} (hpar : par < 2)
    (hpre : ∀ p ∈ pre, w < (p:ℝ)) (ht : ∀ p ∈ trail, (p:ℝ) ≤ w)
    (hq : (q:ℝ) ≤ w) :
    lowGate D w par (pre ++ trail) q = oneGate D ((par+pre.length)%2) trail q := by
  classical
  have hL := low_toFinset_append hpre ht
  unfold lowGate oneGate PT.admL PT.admG
  rw [if_pos hq, show ((pre ++ trail).toFinset.filter (fun (p : ℕ) => (p:ℝ) ≤ w)) = trail.toFinset from hL,
    List.length_append]
  have hP : (pre.length + trail.length) % 2 = par ↔ trail.length % 2 = (par+pre.length)%2 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact or_congr (not_congr hP) Iff.rfl

lemma lowGate_boundary_eq_oneGate {x : ℕ → ℝ} (D w : ℝ) (par n : ℕ) (hpar : par < 2)
    (pre : List ℕ) (hpre : ∀ q ∈ pre, w < (q:ℝ)) (W : Finset ℕ) (hW : ∀ q ∈ W, (q:ℝ) ≤ w) :
    boundary x (lowGate D w par) n pre W = boundary x (oneGate D ((par+pre.length)%2)) n [] W := by
  simpa using boundary_prepend_congr x (lowGate D w par) (oneGate D ((par+pre.length)%2)) pre W
    (fun trail ht q hq => lowGate_prefix hpar hpre (fun p hp => hW p (ht p hp)) (hW q hq)) n []
    (fun q hq => False.elim (List.not_mem_nil hq)) W (by rfl)

/-- When the next chosen prime is small, all remaining candidates are small. -/
lemma lowGate_split (x : ℕ → ℝ) (D w : ℝ) (par n : ℕ) (pre : List ℕ) (W : Finset ℕ) :
    boundary x (lowGate D w par) (n+1) pre W =
      boundary x (lowGate D w par) (n+1) pre (lowPart w W) +
      ∑ q ∈ highPart w W, x q * boundary x (lowGate D w par) n (pre++[q]) (W.filter (· < q)) := by
  classical
  simp only [boundary]
  rw [← Finset.sum_filter_add_sum_filter_not W (fun q : ℕ => (q:ℝ) ≤ w)]
  congr 1
  · refine sum_congr rfl fun q hq => ?_
    rw [child_low_of_low W q (mem_lowPart.mp hq).2]
  · refine sum_congr rfl fun q hq => ?_
    have h : ¬ (q:ℝ) ≤ w := not_le.mpr (mem_highPart.mp hq).2
    have hh : lowGate D w par pre q = true := by simp [lowGate,h]
    rw [if_pos hh]

/-- The sum of the weights of all high prefixes, in least-hit recursion form. -/
lemma plus_prod_expand (x : ℕ → ℝ) (W : Finset ℕ) :
    (∏ q ∈ W, (1 + x q)) = 1 + ∑ q ∈ W, x q * ∏ p ∈ W.filter (· < q), (1 + x p) := by
  simpa only [F, sub_neg_eq_add, neg_mul, Finset.sum_neg_distrib] using least_hit (x := fun q => -x q) W

/-- Applying only the second gate costs at most the worst ordinary low boundary for either
parity, multiplied by the positive sum of the weights of the high subsequences. -/
theorem lowGate_bound {x : ℕ → ℝ} (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) (D w : ℝ) (par : ℕ) (hpar : par < 2)
    (L : Finset ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hL : ∀ par' < 2, ∀ n, L.card ≤ n → boundary x (oneGate D par') n [] L ≤ E)
    (n : ℕ) (pre : List ℕ) (W : Finset ℕ) (hn : W.card ≤ n) (hW : lowPart w W = L)
    (hpre : ∀ q ∈ pre, w < (q:ℝ)) :
    boundary x (lowGate D w par) n pre W ≤ (∏ q ∈ highPart w W, (1+x q))*E := by
  induction n generalizing pre W with
  | zero =>
      simp only [boundary]
      exact mul_nonneg (Finset.prod_nonneg (fun q _ => by linarith only [(hx q).1])) hE
  | succ n ih =>
      rw [lowGate_split, lowGate_boundary_eq_oneGate D w par (n+1) hpar pre hpre _
        (fun q hq => (mem_lowPart.mp hq).2), hW]
      have hcL : L.card ≤ n+1 := by rw [← hW]; exact (card_filter_le _ _).trans hn
      have he := hL ((par+pre.length)%2) (Nat.mod_lt _ (by decide : 0 < 2)) (n+1) hcL
      rw [plus_prod_expand, add_mul, one_mul, Finset.sum_mul]
      apply add_le_add he
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqW,hqw⟩ := mem_highPart.mp hq
      have hqc : (W.filter (· < q)).card ≤ n := by
        rw [← child_noAdj]
        have h := card_child_lt (adj := noAdj) W hqW
        omega
      have htail := ih (pre++[q]) (W.filter (· < q)) hqc ((low_child_of_high W q hqw).trans hW)
        (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact hpre p hp
          · simpa only [List.mem_singleton.mp hp] using hqw)
      rw [high_child] at htail
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left htail (hx q).1

end E3.MS.Ref
