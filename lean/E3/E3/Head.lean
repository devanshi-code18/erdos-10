import E3.Cells
import E3.BCReduction

/-!
# Head survival on the box, and per-cell bounds for tail primes

* `completeAvoid_eq`: the complete-model count as a count of residue tuples.
* `card_head_filter`: counts inside the head-avoiding part of the box split over the
  head-avoiding cells modulo `L` (any common multiple of the head orders).
* `card_head_ge`: `#{head-avoiding box tuples} ≥ completeAvoid · ⌊H/L⌋^K`.
* `card_cell_hit_le`: on a cell, a prime `q` whose progression sums are all `≤ β·length` at
  nonzero frequencies hits at most `|cell|(1/q + β^K)` tuples.
* `prog_sum_le`: the progression sums `∑_{a ∈ prog} e_q(ξ2^a)` via Bourgain–Chang with period
  reduction.
-/

namespace E3

open Finset

/-- Avoidance of every `q ∈ P`. -/
def avoid {K : ℕ} (P : Finset ℕ) (r : ℕ → ℕ) (a : Fin K → ℕ) : Prop :=
  ∀ q ∈ P, (∑ i, 2 ^ a i) % q ≠ r q % q

instance {K : ℕ} (P : Finset ℕ) (r : ℕ → ℕ) : DecidablePred (avoid (K := K) P r) := by
  unfold avoid; infer_instance

/-- Hitting `q`. -/
def hit {K : ℕ} (q : ℕ) (r : ℕ → ℕ) (a : Fin K → ℕ) : Prop := (∑ i, 2 ^ a i) % q = r q % q

instance {K : ℕ} (q : ℕ) (r : ℕ → ℕ) : DecidablePred (hit (K := K) q r) := by
  unfold hit; infer_instance

lemma completeAvoid_eq (K L : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :
    completeAvoid K L P r = ((resTuples K L).filter (avoid P r)).card := by
  unfold completeAvoid
  refine Finset.card_bij (fun c _ => fun i => (c i : ℕ)) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_filter, resTuples, Fintype.mem_piFinset, mem_range, avoid]
    exact ⟨fun i => (c i).isLt, hc⟩
  · intro c _ c' _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro a ha
    simp only [mem_filter, resTuples, Fintype.mem_piFinset, mem_range, avoid] at ha
    refine ⟨fun i => ⟨a i, ha.1 i⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ha.2

/-- Counts inside the head-avoiding part of the box, split over the head-avoiding cells. -/
lemma card_head_filter (K H L : ℕ) (hL : 0 < L) (Ph : Finset ℕ) (r : ℕ → ℕ)
    (hdvd : ∀ q ∈ Ph, ord2 q ∣ L) (X : (Fin K → ℕ) → Prop) [DecidablePred X] :
    ((box K H).filter (fun a => avoid Ph r a ∧ X a)).card
      = ∑ c ∈ (resTuples K L).filter (avoid Ph r), ((cell K H L c).filter X).card := by
  rw [card_filter_box_eq_sum K H L hL, sum_filter]
  refine sum_congr rfl (fun c hc => ?_)
  have hinv : ∀ a ∈ cell K H L c, (avoid Ph r a ↔ avoid Ph r c) := by
    intro a ha
    rw [mem_cell hL hc] at ha
    have hac : ∀ i, a i % L = c i % L := by
      intro i
      have h1 : a i % L = c i := congrFun ha.2 i
      have hci : c i < L := by
        simp only [resTuples, Fintype.mem_piFinset, mem_range] at hc; exact hc i
      rw [h1, Nat.mod_eq_of_lt hci]
    unfold avoid
    exact forall₂_congr (fun q hq => not_congr (hit_congr_of_ord_dvd (hdvd q hq) a c hac (r q)))
  split_ifs with h
  · congr 1
    exact filter_congr (fun a ha => by rw [hinv a ha]; simp [h])
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha
    rw [hinv a ha]; tauto

lemma card_cell_ge (K H L : ℕ) (hL : 0 < L) {c : Fin K → ℕ} (hc : c ∈ resTuples K L) :
    (H / L) ^ K ≤ (cell K H L c).card := by
  rw [card_cell K H L hL]
  calc (H / L) ^ K = ∏ _i : Fin K, H / L := by simp
    _ ≤ ∏ i, progLen H L (c i) := by
      apply prod_le_prod' (fun i _ => progLen_ge H L (c i) ?_)
      simp only [resTuples, Fintype.mem_piFinset, mem_range] at hc; exact hc i

/-- `#{head-avoiding box tuples} ≥ #{head-avoiding residue tuples mod L} · ⌊H/L⌋^K`. -/
lemma card_head_ge (K H L : ℕ) (hL : 0 < L) (Ph : Finset ℕ) (r : ℕ → ℕ)
    (hdvd : ∀ q ∈ Ph, ord2 q ∣ L) :
    ((resTuples K L).filter (avoid Ph r)).card * (H / L) ^ K
      ≤ ((box K H).filter (avoid Ph r)).card := by
  have := card_head_filter K H L hL Ph r hdvd (fun _ => True)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial)] at this
  rw [this]
  have := Finset.card_nsmul_le_sum ((resTuples K L).filter (avoid Ph r)) (fun c => (cell K H L c).card)
    ((H / L) ^ K) (fun c hc => card_cell_ge K H L hL (mem_filter.1 hc).1)
  simpa [smul_eq_mul] using this

/-- **Per-cell bound.** If every progression sum at a nonzero frequency is at most `β` times its
length, then `q` hits at most `|cell|(1/q + β^K)` tuples of the cell. -/
lemma card_cell_hit_le (K H L : ℕ) (hL : 0 < L) (c : Fin K → ℕ) (q : ℕ) (hq : q ≠ 0)
    (r : ℕ → ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ ξ ∈ Ico 1 q, ∀ i, ‖∑ a ∈ prog H L (c i), eN q (ξ * 2 ^ a : ℤ)‖ ≤ β * progLen H L (c i)) :
    (((cell K H L c).filter (hit q r)).card : ℝ) ≤ (cell K H L c).card * (1 / q + β ^ K) := by
  have hcard : ((cell K H L c).card : ℝ) = ∏ i, ((prog H L (c i)).card : ℝ) := by
    rw [card_cell K H L hL]; push_cast; simp [card_prog _ _ _ hL]
  have hB : ∀ ξ ∈ Ico 1 q, ∏ i, ‖∑ a ∈ prog H L (c i), eN q (ξ * 2 ^ a : ℤ)‖
      ≤ β ^ K * (cell K H L c).card := by
    intro ξ hξ
    rw [hcard, ← Fin.prod_const, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => by
      rw [card_prog _ _ _ hL]; exact hβ ξ hξ i)
  have := abs_count_hits_sub_le (fun i => prog H L (c i)) q hq (r q) _
    (by positivity) hB
  have hfilt : (cell K H L c).filter (hit q r)
      = (Fintype.piFinset fun i => prog H L (c i)).filter (fun a => (∑ i, 2 ^ a i) % q = r q % q) := rfl
  rw [hfilt]
  rw [← hcard] at this
  have h2 := (abs_le.1 this).2
  have : ((cell K H L c).card : ℝ) * (1 / q + β ^ K)
      = (cell K H L c).card / q + β ^ K * (cell K H L c).card := by ring
  rw [this]; linarith

/-! ## Progression sums via Bourgain–Chang -/

lemma prog_sum_eq (H L c q : ℕ) (hL : 0 < L) (ξ : ℕ) :
    ∑ a ∈ prog H L c, eN q (ξ * 2 ^ a : ℤ)
      = ∑ j ∈ range (progLen H L c), eN q (((ξ * 2 ^ c) * (2 ^ L) ^ j : ℕ) : ℤ) := by
  unfold prog
  rw [sum_image]
  · refine sum_congr rfl (fun j _ => ?_)
    congr 1; push_cast; rw [pow_add, pow_mul]; ring
  · intro x _ y _ h
    simp only at h
    have : L * x = L * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hL this

/-- A geometric progression sum `∑_{j<n} e_q(xθ^j)` is an orbit sum `∑_{s=1}^n e_q(ξ'θ^s)` with
`ξ' = xθ^{T-1}`, `T = ord_q θ`. -/
lemma geom_sum_eq_orbitSum (q θ x n : ℕ) (hq : q ≠ 0) (hθ : Nat.Coprime θ q) :
    ∑ j ∈ range n, eN q ((x * θ ^ j : ℕ) : ℤ)
      = orbitSum q θ (x * θ ^ (orderOf (θ : ZMod q) - 1)) n := by
  rw [orbitSum_eq_range]
  refine sum_congr rfl (fun j _ => ?_)
  apply eN_congr q hq
  push_cast
  have hT : 0 < orderOf (θ : ZMod q) := by
    have : NeZero q := ⟨hq⟩
    have h1 : ((ZMod.unitOfCoprime θ hθ : (ZMod q)ˣ) : ZMod q) = (θ : ZMod q) := rfl
    rw [← h1, orderOf_units]; exact orderOf_pos _
  rw [mul_assoc, ← pow_add, show orderOf (θ : ZMod q) - 1 + (j + 1) = j + orderOf (θ : ZMod q) by omega,
    pow_add, pow_orderOf_eq_one, mul_one]

end E3
