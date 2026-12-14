import E5.Lower3

/-!
# Averaging the residue assignments in the 32/9 construction

Coordinates are indexed by items (the sieving primes), not by their periods. Two different
primes with the same period therefore still have independent residue choices.
-/

namespace E5.Lower

open Finset

/-- A finite residue system, with one period and one slice label for each item. -/
structure Residues47 where
  H : ℕ
  K : ℕ
  P : Finset ℕ
  d : P → ℕ
  pos : ∀ q, 0 < d q
  tag : P → Fin (2*K+1)

namespace Residues47

variable (S : Residues47)

/-- Residues are indexed by primes, even if some period values coincide. -/
def R : Finset (S.P → ℕ) := Fintype.piFinset (fun q => range (S.d q))

abbrev Pair : Type := ℕ × Fin (2*S.K+1)

def pairs : Finset S.Pair := range (S.H+1) ×ˢ univ

/-- No prime in this slice detects the proposed first exponent. -/
def missed (r : S.P → ℕ) (p : S.Pair) : Prop :=
  ∀ q : S.P, S.tag q = p.2 → p.1 % S.d q ≠ r q

open Classical in
noncomputable def missedPairs (r : S.P → ℕ) : Finset S.Pair := (S.pairs).filter (S.missed r)

theorem R_nonempty : S.R.Nonempty :=
  ⟨fun _ => 0, Fintype.mem_piFinset.mpr (fun q => mem_range.mpr (S.pos q))⟩

theorem res_lt (r : S.P → ℕ) (hr : r ∈ S.R) (q : S.P) : r q < S.d q :=
  mem_range.mp (Fintype.mem_piFinset.mp hr q)

theorem R_card : (S.R.card : ℝ) = ∏ q : S.P, (S.d q : ℝ) := by
  unfold R
  rw [Fintype.card_piFinset]
  push_cast
  simp

open Classical in
/-- Exactly `1 - 1/d` of the choices miss a given residue in a given coordinate. -/
theorem missed_card (p : S.Pair) :
    (((S.R).filter (fun r => S.missed r p)).card : ℝ) = S.R.card *
      ∏ q ∈ (univ : Finset S.P).filter (fun q => S.tag q = p.2), (1-1/(S.d q:ℝ)) := by
  let U (q : S.P) : Finset ℕ := if S.tag q = p.2 then
    (range (S.d q)).erase (p.1 % S.d q) else range (S.d q)
  have e : (S.R).filter (fun r => S.missed r p) = Fintype.piFinset U := by
    ext r
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [R, Fintype.mem_piFinset, missed]
    constructor
    · rintro ⟨hr,hm⟩ q
      by_cases hq : S.tag q = p.2
      · exact by simpa [U,hq] using (mem_erase.mpr ⟨(hm q hq).symm,hr q⟩)
      · simpa [U,hq] using hr q
    · intro h
      refine ⟨fun q => ?_,fun q hq => ?_⟩
      · have hq' := h q
        by_cases hq : S.tag q = p.2
        · simp only [U, if_pos hq] at hq'
          exact (mem_erase.mp hq').2
        · simpa [U,hq] using hq'
      · have hq' := h q
        simp only [U,if_pos hq] at hq'
        exact (mem_erase.mp hq').1.symm
  rw [e,Fintype.card_piFinset,S.R_card]
  push_cast
  rw [Finset.prod_filter,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  by_cases hq : S.tag q = p.2
  · have hd : (S.d q : ℝ) ≠ 0 := by exact_mod_cast (S.pos q).ne'
    simp only [U,if_pos hq,card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (S.pos q))),card_range]
    rw [Nat.cast_sub (S.pos q)]
    push_cast
    field_simp
  · simp [U,hq]

open Classical in
lemma miss_prod_le_exp (t : Fin (2*S.K+1)) :
    ∏ q ∈ (univ : Finset S.P).filter (fun q => S.tag q = t), (1-1/(S.d q:ℝ)) ≤
      Real.exp (-(∑ q ∈ (univ : Finset S.P).filter (fun q => S.tag q = t), 1/(S.d q:ℝ))) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun q _ => ?_) (fun q _ => ?_)
  · have hd1 : (1:ℝ) ≤ S.d q := by exact_mod_cast (S.pos q)
    have h := (div_le_one (by linarith : (0:ℝ)<S.d q)).2 hd1
    linarith
  · simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1/(S.d q:ℝ)))

open Classical in
/-- There is a single residue assignment with no more than the expected total uncovered mass. -/
theorem exists_few_missed (L : ℝ)
    (hL : ∀ t : Fin (2*S.K+1), L ≤ ∑ q ∈ (univ : Finset S.P).filter (fun q => S.tag q = t), 1/(S.d q:ℝ)) :
    ∃ r ∈ S.R, ((S.missedPairs r).card : ℝ) ≤ ((S.H:ℝ)+1)*(2*(S.K:ℝ)+1)*Real.exp (-L) := by
  let c := ((S.H:ℝ)+1)*(2*(S.K:ℝ)+1)*Real.exp (-L)
  have hcard : (S.pairs.card : ℝ) = ((S.H:ℝ)+1)*(2*(S.K:ℝ)+1) := by
    unfold pairs
    rw [card_product,card_range,card_univ,Fintype.card_fin]
    push_cast
    rfl
  have hflip : (∑ r ∈ S.R, ((S.missedPairs r).card : ℝ)) =
      ∑ p ∈ S.pairs, (((S.R).filter (fun r => S.missed r p)).card : ℝ) := by
    unfold missedPairs
    simp only [Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  have hsum : (∑ r ∈ S.R, ((S.missedPairs r).card : ℝ)) ≤ (S.R.card:ℝ)*c := by
    rw [hflip]
    calc
      _ ≤ ∑ _p ∈ S.pairs, (S.R.card:ℝ)*Real.exp (-L) := by
        refine sum_le_sum fun p _ => ?_
        rw [S.missed_card]
        exact mul_le_mul_of_nonneg_left ((S.miss_prod_le_exp p.2).trans
          (Real.exp_le_exp.mpr (neg_le_neg (hL p.2)))) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hcard]; unfold c; ring
  by_contra! h
  have hlt : (∑ _r ∈ S.R, c) < ∑ r ∈ S.R, ((S.missedPairs r).card : ℝ) :=
    sum_lt_sum_of_nonempty S.R_nonempty (fun r hr => h r hr)
  rw [sum_const,nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

end Residues47

end E5.Lower
