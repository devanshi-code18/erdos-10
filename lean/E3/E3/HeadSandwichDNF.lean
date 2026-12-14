module

public import Mathlib

/-!
# Finite conjunctions and disjunctions of literal formulas

A formula in disjunctive normal form is a finite set of clauses. The conjunction
of two formulas takes the union of each pair of clauses; the disjunction takes
the union of the formulas themselves. Duplicate clauses do not increase the count.
-/

@[expose] public section

namespace E3.HeadSandwichDNF

/-- A clause conjoins its literals. -/
abbrev Clause (ι : Type*) := Finset (ι × Bool)

/-- A formula disjoins its clauses. -/
abbrev DNF (ι : Type*) := Finset (Clause ι)

variable {ι κ : Type*}

/-- A clause is satisfied when every indicated bit has its indicated value. -/
def Satisfies (x : ι → Bool) (C : Clause ι) : Prop :=
  ∀ p ∈ C, x p.1 = p.2

/-- A formula is satisfied when at least one of its clauses is satisfied. -/
def SatisfiesDNF (x : ι → Bool) (D : DNF ι) : Prop :=
  ∃ C ∈ D, Satisfies x C

@[simp] theorem satisfies_empty (x : ι → Bool) : Satisfies x ∅ := by
  simp [Satisfies]

@[simp] theorem not_satisfiesDNF_empty (x : ι → Bool) : ¬ SatisfiesDNF x ∅ := by
  simp [SatisfiesDNF]

@[simp] theorem satisfiesDNF_singleton (x : ι → Bool) (C : Clause ι) :
    SatisfiesDNF x {C} ↔ Satisfies x C := by
  simp [SatisfiesDNF]

variable [DecidableEq ι]

/-- Form the conjunction by distributing over all pairs of clauses. -/
def andDNF (D E : DNF ι) : DNF ι :=
  (D ×ˢ E).image (fun p => p.1 ∪ p.2)

theorem mem_andDNF {D E : DNF ι} {C : Clause ι} :
    C ∈ andDNF D E ↔ ∃ A ∈ D, ∃ B ∈ E, A ∪ B = C := by
  unfold andDNF
  constructor
  · intro h
    obtain ⟨⟨A, B⟩, hAB, hC⟩ := Finset.mem_image.mp h
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    exact ⟨A, hA, B, hB, hC⟩
  · rintro ⟨A, hA, B, hB, hC⟩
    exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, hC⟩

theorem andDNF_comm (D E : DNF ι) : andDNF D E = andDNF E D := by
  ext C
  simp only [mem_andDNF]
  constructor
  · rintro ⟨A, hA, B, hB, hC⟩
    exact ⟨B, hB, A, hA, (Finset.union_comm B A).trans hC⟩
  · rintro ⟨B, hB, A, hA, hC⟩
    exact ⟨A, hA, B, hB, (Finset.union_comm A B).trans hC⟩

theorem andDNF_assoc (D E F : DNF ι) : andDNF (andDNF D E) F = andDNF D (andDNF E F) := by
  ext C
  simp only [mem_andDNF]
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, T, hT, rfl⟩
    exact ⟨A, hA, B ∪ T, ⟨B, hB, T, hT, rfl⟩, (Finset.union_assoc A B T).symm⟩
  · rintro ⟨A, hA, _, ⟨B, hB, T, hT, rfl⟩, rfl⟩
    exact ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, T, hT, Finset.union_assoc A B T⟩

instance : Std.Commutative (andDNF (ι := ι)) := ⟨andDNF_comm⟩
instance : Std.Associative (andDNF (ι := ι)) := ⟨andDNF_assoc⟩

@[simp] theorem satisfies_union (x : ι → Bool) (A B : Clause ι) :
    Satisfies x (A ∪ B) ↔ Satisfies x A ∧ Satisfies x B := by
  unfold Satisfies
  constructor
  · intro h
    exact ⟨fun p hp => h p (Finset.mem_union.mpr (.inl hp)),
      fun p hp => h p (Finset.mem_union.mpr (.inr hp))⟩
  · rintro ⟨hA, hB⟩ p hp
    exact (Finset.mem_union.mp hp).elim (hA p) (hB p)

@[simp] theorem satisfies_andDNF (x : ι → Bool) (D E : DNF ι) :
    SatisfiesDNF x (andDNF D E) ↔ SatisfiesDNF x D ∧ SatisfiesDNF x E := by
  simp only [SatisfiesDNF, mem_andDNF]
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, h⟩
    obtain ⟨hxA, hxB⟩ := (satisfies_union x A B).mp h
    exact ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
  · rintro ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
    exact ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, (satisfies_union x A B).mpr ⟨hxA, hxB⟩⟩

theorem card_andDNF_le (D E : DNF ι) : (andDNF D E).card ≤ D.card * E.card := by
  unfold andDNF
  calc
    _ ≤ (D ×ˢ E).card := Finset.card_image_le
    _ = _ := Finset.card_product D E

/-- Conjoin the selected formulas. The empty conjunction is the single empty clause. -/
def conjoin (I : Finset κ) (forms : κ → DNF ι) : DNF ι :=
  I.fold andDNF {∅} forms

@[simp] theorem conjoin_empty (forms : κ → DNF ι) :
    conjoin ∅ forms = {∅} := rfl

theorem conjoin_insert [DecidableEq κ] {I : Finset κ} {i : κ} (hi : i ∉ I)
    (forms : κ → DNF ι) : conjoin (insert i I) forms = andDNF (forms i) (conjoin I forms) :=
  Finset.fold_insert hi

@[simp] theorem satisfies_conjoin (x : ι → Bool) (I : Finset κ) (forms : κ → DNF ι) :
    SatisfiesDNF x (conjoin I forms) ↔ ∀ i ∈ I, SatisfiesDNF x (forms i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [conjoin_insert hi, satisfies_andDNF, ih, Finset.forall_mem_insert]

theorem card_conjoin_le (I : Finset κ) (forms : κ → DNF ι) :
    (conjoin I forms).card ≤ ∏ i ∈ I, (forms i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [conjoin_insert hi, Finset.prod_insert hi]
    exact (card_andDNF_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Disjoin the selected formulas by collecting their clauses. -/
def disjoin (I : Finset κ) (forms : κ → DNF ι) : DNF ι :=
  I.biUnion forms

@[simp] theorem satisfies_disjoin (x : ι → Bool) (I : Finset κ) (forms : κ → DNF ι) :
    SatisfiesDNF x (disjoin I forms) ↔ ∃ i ∈ I, SatisfiesDNF x (forms i) := by
  simp only [SatisfiesDNF, disjoin, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, ⟨i, hi, hC⟩, hx⟩
    exact ⟨i, hi, C, hC, hx⟩
  · rintro ⟨i, hi, C, hC, hx⟩
    exact ⟨C, ⟨i, hi, hC⟩, hx⟩

theorem card_disjoin_le (I : Finset κ) (forms : κ → DNF ι) :
    (disjoin I forms).card ≤ ∑ i ∈ I, (forms i).card :=
  Finset.card_biUnion_le

/-- A union of conjunctions has the expected existential-universal semantics. -/
theorem satisfies_disjoin_conjoin {η : Type*} (x : ι → Bool) (I : Finset κ)
    (J : κ → Finset η) (forms : κ → η → DNF ι) :
    SatisfiesDNF x (disjoin I (fun i => conjoin (J i) (forms i))) ↔
      ∃ i ∈ I, ∀ j ∈ J i, SatisfiesDNF x (forms i j) := by
  simp only [satisfies_disjoin, satisfies_conjoin]

/-- A union of conjunctions has at most the sum of the per-conjunction products. -/
theorem card_disjoin_conjoin_le {η : Type*} (I : Finset κ) (J : κ → Finset η)
    (forms : κ → η → DNF ι) :
    (disjoin I (fun i => conjoin (J i) (forms i))).card ≤
      ∑ i ∈ I, ∏ j ∈ J i, (forms i j).card :=
  (card_disjoin_le I _).trans (Finset.sum_le_sum (fun i _ => card_conjoin_le (J i) (forms i)))

end E3.HeadSandwichDNF
