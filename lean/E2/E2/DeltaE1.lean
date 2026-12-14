import E2.DeltaCert
import E1.DeltaDefs

/-!
# Proposition 8.20 against E1's definitions

E1's `delta k = Σ' Q, deltaFactorTerm k Q` (over finite sets `Q` of odd primes) has the same summands
as E6's `DeltaK k` (over the moduli `e = Π Q`). `deltaFactorTerm_summable`: summable for `k ≥ 1`
(partial sums are bounded by E6's `DeltaK k`, as `Q ↦ Π Q` is injective on sets of primes).
`prop_fixed_delta_E1`: `Δ_3 ≥ 0.012543`, `Δ_2 ≥ 0.0545` for E1's `delta`, from the same
certificates. Kernel proofs apart from the shared `native_decide` certificates.
-/

open Finset
open scoped Classical

namespace Erdos10.E2.DeltaBounds

open Erdos10.Variance

/-- Valid prime sets. -/
def Valid (Q : Finset ℕ) : Prop := Q.Nonempty ∧ ∀ q ∈ Q, q.Prime ∧ 2 < q

theorem E1_term_eq (k : ℕ) (Q : Finset ℕ) (hQ : Valid Q) :
    Erdos10.E1.deltaTerm k (PP Q) = deltaTerm k (∏ q ∈ Q, q) := by
  have hS : Fact (∀ q ∈ Q, q.Prime) := ⟨fun q hq => (hQ.2 q hq).1⟩
  have hodd : Odd (∏ q ∈ Q, q) := odd_prod Q (fun q hq =>
    (hQ.2 q hq).1.odd_of_ne_two (by have := (hQ.2 q hq).2; omega))
  have hsq : Squarefree (∏ q ∈ Q, q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (hQ.2 q hq).1.squarefree)
    intro q hq q' hq' hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ.2 q hq).1 (hQ.2 q' hq').1).2 hne)
  have hgt : 1 < ∏ q ∈ Q, q := by
    obtain ⟨q, hq⟩ := hQ.1
    have h1 : q ∣ ∏ q ∈ Q, q := Finset.dvd_prod_of_mem _ hq
    have hpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos (fun q hq => (hQ.2 q hq).1.pos)
    have := Nat.le_of_dvd hpos h1
    have := (hQ.2 q hq).2
    omega
  unfold Erdos10.E1.deltaTerm deltaTerm
  rw [if_pos ⟨hodd, hsq, hgt⟩]

theorem E1_factor_eq (k : ℕ) (Q : Finset ℕ) :
    Erdos10.E1.deltaFactorTerm k Q = if Valid Q then deltaTerm k (∏ q ∈ Q, q) else 0 := by
  unfold Erdos10.E1.deltaFactorTerm
  by_cases h : Valid Q
  · have h' : Q.Nonempty ∧ ∀ q ∈ Q, q.Prime ∧ 2 < q := h
    rw [if_pos h', if_pos h, E1_term_eq k Q h]
  · have h' : ¬ (Q.Nonempty ∧ ∀ q ∈ Q, q.Prime ∧ 2 < q) := h
    rw [if_neg h', if_neg h]

theorem prod_injOn_valid : Set.InjOn (fun Q : Finset ℕ => ∏ q ∈ Q, q) {Q | Valid Q} := by
  intro Q hQ Q' hQ' h
  simp only [Set.mem_setOf_eq] at hQ hQ'
  have h1 := Nat.primeFactors_prod (s := Q) (fun p hp => (hQ.2 p hp).1)
  have h2 := Nat.primeFactors_prod (s := Q') (fun p hp => (hQ'.2 p hp).1)
  simp only at h
  rw [← h1, ← h2, h]

theorem deltaFactorTerm_summable (k : ℕ) (hk : 1 ≤ k) : Summable (Erdos10.E1.deltaFactorTerm k) := by
  have hnn : ∀ Q, 0 ≤ Erdos10.E1.deltaFactorTerm k Q := by
    intro Q; rw [E1_factor_eq]; split_ifs
    · exact deltaTerm_nonneg k _
    · exact le_rfl
  apply summable_of_sum_le hnn (c := DeltaK k)
  intro I
  calc ∑ Q ∈ I, Erdos10.E1.deltaFactorTerm k Q
      = ∑ Q ∈ I.filter Valid, deltaTerm k (∏ q ∈ Q, q) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun Q _ => E1_factor_eq k Q)
    _ = ∑ e ∈ (I.filter Valid).image (fun Q => ∏ q ∈ Q, q), deltaTerm k e := by
        rw [Finset.sum_image]
        intro Q hQ Q' hQ' h
        exact prod_injOn_valid (Finset.mem_filter.mp hQ).2 (Finset.mem_filter.mp hQ').2 h
    _ ≤ DeltaK k := (summable_deltaTerm k hk).sum_le_tsum _ (fun e _ => deltaTerm_nonneg k e)

theorem total_le_delta_E1 (K : ℕ) (hK : 1 ≤ K) (L : List (List ℕ × ℕ)) (h : okList L = true) :
    (total K L : ℝ) ≤ Erdos10.E1.delta K := by
  have h' := h
  simp only [okList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨hall, hnd⟩ := h'
  -- the prime sets of the entries
  have hvalid : ∀ x ∈ L, Valid x.1.toFinset := by
    intro x hx
    have := hall x hx
    simp only [okEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
    obtain ⟨⟨⟨⟨_, hne⟩, hpr⟩, _⟩, _⟩ := this
    refine ⟨?_, fun q hq => ?_⟩
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil x.1 hne; exact ⟨q, List.mem_toFinset.mpr hq⟩
    · have := hpr q (List.mem_toFinset.mp hq)
      exact ⟨this.1, by have := this.1.two_le; have := this; omega⟩
  have hprod : ∀ x ∈ L, ∏ q ∈ x.1.toFinset, q = x.1.prod := by
    intro x hx
    have := hall x hx
    simp only [okEntry, Bool.and_eq_true] at this
    rw [List.prod_toFinset _ (by simpa using this.1.1.1.1)]; simp
  have hnd' : (L.map (fun x => x.1.toFinset)).Nodup := by
    have : L.map (fun x => x.1.prod) = (L.map (fun x => x.1.toFinset)).map (fun Q => ∏ q ∈ Q, q) := by
      rw [List.map_map]; apply List.map_congr_left; intro x hx; exact (hprod x hx).symm
    rw [this] at hnd
    exact List.Nodup.of_map _ hnd
  have h1 : (total K L : ℝ) = ∑ Q ∈ (L.map (fun x => x.1.toFinset)).toFinset,
      Erdos10.E1.deltaFactorTerm K Q := by
    unfold total
    rw [Rat.cast_list_sum, List.map_map, List.sum_toFinset _ hnd', List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp]
    rw [E1_factor_eq, if_pos (hvalid x hx), hprod x hx, entry_val K x (hall x hx)]
  rw [h1]
  exact (deltaFactorTerm_summable K hK).sum_le_tsum _ (fun Q _ => by
    rw [E1_factor_eq]; split_ifs
    · exact deltaTerm_nonneg K _
    · exact le_rfl)

/-- **Proposition 8.20, E1's `delta`.** -/
theorem prop_fixed_delta_E1 : (0.012543 : ℝ) ≤ Erdos10.E1.delta 3 ∧ (0.0545 : ℝ) ≤ Erdos10.E1.delta 2 := by
  constructor
  · have h := total_le_delta_E1 3 (by norm_num) L3 cert3.1
    have hq : ((12543 / 1000000 : ℚ) : ℝ) ≤ (total 3 L3 : ℝ) := by exact_mod_cast cert3.2
    have : (0.012543 : ℝ) = ((12543 / 1000000 : ℚ) : ℝ) := by norm_num
    linarith
  · have h := total_le_delta_E1 2 (by norm_num) L2 cert2.1
    have hq : ((545 / 10000 : ℚ) : ℝ) ≤ (total 2 L2 : ℝ) := by exact_mod_cast cert2.2
    have : (0.0545 : ℝ) = ((545 / 10000 : ℚ) : ℝ) := by norm_num
    linarith

end Erdos10.E2.DeltaBounds
