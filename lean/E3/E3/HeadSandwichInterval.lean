module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Binary intervals as disjunctions of literal clauses

Bits are indexed most-significant first. A threshold test uses at most one new
clause per bit, plus a possible empty clause at width zero. An interval test
combines the clauses of its lower and upper threshold tests pairwise.
-/

@[expose] public section

namespace E3.HeadSandwichInterval

/-- The natural value of a word, with bit `0` the most significant. -/
def binaryValue : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + binaryValue (fun i => x i.succ)

theorem binaryValue_lt {n : ℕ} (x : Fin n → Bool) : binaryValue x < 2 ^ n := by
  induction n with
  | zero => simp [binaryValue]
  | succ n ih =>
    have ht := ih (fun i => x i.succ)
    rw [binaryValue, pow_succ]
    split <;> omega

theorem binaryValue_injective (n : ℕ) : Function.Injective (@binaryValue n) := by
  induction n with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    have hx := binaryValue_lt (fun i => x i.succ)
    have hy := binaryValue_lt (fun i => y i.succ)
    rw [binaryValue, binaryValue] at h
    have hzero : x 0 = y 0 := by
      cases h₁ : x 0 <;> cases h₂ : y 0 <;> simp [h₁, h₂] at h ⊢ <;> omega
    rw [hzero, Nat.add_left_cancel_iff] at h
    have htail := ih h
    funext i
    exact Fin.cases hzero (fun j => congrFun htail j) i

/-- Decode a natural number by taking its high bit, then decoding the remainder.
The result is specified by `binaryValue_binaryDecode` on in-range inputs. -/
def binaryDecode : (n : ℕ) → ℕ → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cons (decide (2 ^ n ≤ k)) (binaryDecode n (k % 2 ^ n))

theorem binaryValue_binaryDecode (n k : ℕ) (hk : k < 2 ^ n) :
    binaryValue (binaryDecode n k) = k := by
  induction n generalizing k with
  | zero => simpa [binaryValue] using (show 0 = k by simp at hk; omega)
  | succ n ih =>
    have hp : 0 < 2 ^ n := pow_pos (by decide) _
    rw [pow_succ] at hk
    rw [binaryDecode, binaryValue]
    simp only [Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
    rw [ih _ (Nat.mod_lt _ hp)]
    by_cases h : 2 ^ n ≤ k
    · have hlt : k - 2 ^ n < 2 ^ n := by omega
      have hmod : k % 2 ^ n = k - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
      simp [h, hmod]
    · simp [h, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

/-- Fixed-width binary coding, in most-significant-bit-first order. -/
def binaryEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨binaryValue x, binaryValue_lt x⟩
  invFun k := binaryDecode n k.val
  left_inv x := binaryValue_injective n (binaryValue_binaryDecode n _ (binaryValue_lt x))
  right_inv k := Fin.ext (binaryValue_binaryDecode n _ k.isLt)

@[simp] theorem binaryEquiv_val {n : ℕ} (x : Fin n → Bool) :
    (binaryEquiv n x).val = binaryValue x := rfl

/-- A clause is a conjunction of literals, each fixing a bit to the indicated value. -/
abbrev Clause (ι : Type*) := Finset (ι × Bool)

/-- A finite disjunction of clauses. -/
abbrev DNF (ι : Type*) := Finset (Clause ι)

/-- An assignment satisfies a clause when it satisfies every literal. -/
def Satisfies {ι : Type*} (x : ι → Bool) (C : Clause ι) : Prop :=
  ∀ p ∈ C, x p.1 = p.2

/-- An assignment satisfies a DNF when it satisfies some clause in it. -/
def SatisfiesDNF {ι : Type*} (x : ι → Bool) (D : DNF ι) : Prop :=
  ∃ C ∈ D, Satisfies x C

/-- Move clause coordinates along a map. Injectivity is not required. -/
def reindexClause {ι κ : Type*} [DecidableEq κ] (f : ι → κ) (C : Clause ι) : Clause κ :=
  C.image (fun p => (f p.1, p.2))

@[simp] theorem satisfies_reindexClause {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) (x : κ → Bool) (C : Clause ι) :
    Satisfies x (reindexClause f C) ↔ Satisfies (x ∘ f) C := by
  unfold Satisfies reindexClause
  rw [Finset.forall_mem_image]
  rfl

/-- Shift a clause to the tail and require the given leading bit. -/
def prependClause {n : ℕ} (b : Bool) (C : Clause (Fin n)) : Clause (Fin (n + 1)) :=
  insert (0, b) (reindexClause Fin.succ C)

private theorem satisfies_prependClause {n : ℕ} (x : Fin (n + 1) → Bool) (b : Bool)
    (C : Clause (Fin n)) :
    Satisfies x (prependClause b C) ↔ x 0 = b ∧ Satisfies (fun i => x i.succ) C := by
  change Satisfies x (insert (0, b) (reindexClause Fin.succ C)) ↔ _
  rw [show Satisfies x (insert (0, b) (reindexClause Fin.succ C)) ↔
    x 0 = b ∧ Satisfies x (reindexClause Fin.succ C) by
      simp only [Satisfies, Finset.forall_mem_insert]]
  rw [satisfies_reindexClause]
  rfl

private theorem satisfiesDNF_prepend {n : ℕ} (x : Fin (n + 1) → Bool) (b : Bool)
    (D : DNF (Fin n)) :
    SatisfiesDNF x (D.image (prependClause b)) ↔
      x 0 = b ∧ SatisfiesDNF (fun i => x i.succ) D := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hb, ht⟩ := (satisfies_prependClause x b C').mp h
    exact ⟨hb, C', hC', ht⟩
  · rintro ⟨hb, C, hC, ht⟩
    exact ⟨_, Finset.mem_image.mpr ⟨C, hC, rfl⟩, (satisfies_prependClause x b C).mpr ⟨hb, ht⟩⟩

private theorem satisfiesDNF_insert {ι : Type*} [DecidableEq ι] (x : ι → Bool)
    (C : Clause ι) (D : DNF ι) :
    SatisfiesDNF x (insert C D) ↔ Satisfies x C ∨ SatisfiesDNF x D := by
  simp only [SatisfiesDNF, Finset.mem_insert]
  aesop

/-- A DNF for the strict upper threshold, valid even when `a ≥ 2^n`. -/
def belowDNF : (n : ℕ) → ℕ → DNF (Fin n)
  | 0, a => if 0 < a then {∅} else ∅
  | n + 1, a =>
    if a ≤ 2 ^ n then
      (belowDNF n a).image (prependClause false)
    else
      insert {(0, false)} ((belowDNF n (a - 2 ^ n)).image (prependClause true))

theorem belowDNF_card (n a : ℕ) : (belowDNF n a).card ≤ n + 1 := by
  induction n generalizing a with
  | zero => rw [belowDNF]; split <;> simp
  | succ n ih =>
    rw [belowDNF]
    split
    · exact (Finset.card_image_le.trans (ih a)).trans (Nat.le_succ _)
    · exact (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_image_le.trans (ih _)))

@[simp] theorem satisfies_belowDNF {n : ℕ} (x : Fin n → Bool) (a : ℕ) :
    SatisfiesDNF x (belowDNF n a) ↔ binaryValue x < a := by
  induction n generalizing a with
  | zero =>
    by_cases h : 0 < a <;> simp [belowDNF, binaryValue, SatisfiesDNF, Satisfies, h]
  | succ n ih =>
    have ht := binaryValue_lt (fun i => x i.succ)
    rw [belowDNF, binaryValue]
    split
    · rename_i ha
      rw [satisfiesDNF_prepend, ih]
      cases x 0 <;> simp; omega
    · rename_i ha
      rw [satisfiesDNF_insert, satisfiesDNF_prepend, ih]
      have hs : Satisfies x ({(0, false)} : Clause (Fin (n + 1))) ↔ x 0 = false := by
        simp [Satisfies]
      rw [hs]
      cases x 0 <;> simp <;> omega

private theorem binaryValue_complement {n : ℕ} (x : Fin n → Bool) :
    binaryValue (fun i => !(x i)) + binaryValue x + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i => x i.succ)
    rw [binaryValue, binaryValue, pow_succ]
    cases x 0 <;> simp <;> omega

/-- Flip the Boolean value of each literal. -/
def complementClause {ι : Type*} [DecidableEq ι] (C : Clause ι) : Clause ι :=
  C.image (fun p => (p.1, !p.2))

private theorem satisfies_complementClause {ι : Type*} [DecidableEq ι] (x : ι → Bool)
    (C : Clause ι) : Satisfies x (complementClause C) ↔ Satisfies (fun i => !(x i)) C := by
  have hflip (b c : Bool) : b = !c ↔ (!b) = c := by cases b <;> cases c <;> decide
  unfold Satisfies complementClause
  rw [Finset.forall_mem_image]
  constructor
  · intro h p hp
    exact (hflip _ _).mp (h hp)
  · intro h p hp
    exact (hflip _ _).mpr (h p hp)

/-- A DNF for the inclusive lower threshold, valid for arbitrary natural endpoints. -/
def atLeastDNF (n a : ℕ) : DNF (Fin n) :=
  (belowDNF n (2 ^ n - a)).image complementClause

theorem atLeastDNF_card (n a : ℕ) : (atLeastDNF n a).card ≤ n + 1 :=
  Finset.card_image_le.trans (belowDNF_card _ _)

@[simp] theorem satisfies_atLeastDNF {n : ℕ} (x : Fin n → Bool) (a : ℕ) :
    SatisfiesDNF x (atLeastDNF n a) ↔ a ≤ binaryValue x := by
  have h : SatisfiesDNF x (atLeastDNF n a) ↔
      SatisfiesDNF (fun i => !(x i)) (belowDNF n (2 ^ n - a)) := by
    simp only [SatisfiesDNF, atLeastDNF, Finset.exists_mem_image, satisfies_complementClause]
  rw [h, satisfies_belowDNF]
  have hc := binaryValue_complement x
  omega

private theorem satisfies_union {ι : Type*} [DecidableEq ι] (x : ι → Bool)
    (C C' : Clause ι) : Satisfies x (C ∪ C') ↔ Satisfies x C ∧ Satisfies x C' := by
  simp only [Satisfies, Finset.mem_union]
  aesop

/-- Distribute conjunction over the lower and upper threshold disjunctions. -/
def intervalDNF (n lo hi : ℕ) : DNF (Fin n) :=
  ((atLeastDNF n lo) ×ˢ (belowDNF n hi)).image (fun p => p.1 ∪ p.2)

theorem intervalDNF_card (n lo hi : ℕ) : (intervalDNF n lo hi).card ≤ (n + 1) ^ 2 := by
  unfold intervalDNF
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul (atLeastDNF_card n lo) (belowDNF_card n hi)

@[simp] theorem satisfies_intervalDNF {n : ℕ} (x : Fin n → Bool) (lo hi : ℕ) :
    SatisfiesDNF x (intervalDNF n lo hi) ↔ lo ≤ binaryValue x ∧ binaryValue x < hi := by
  rw [← satisfies_atLeastDNF x lo, ← satisfies_belowDNF x hi]
  constructor
  · rintro ⟨C, hC, hx⟩
    obtain ⟨⟨L, U⟩, hLU, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hL, hU⟩ := Finset.mem_product.mp hLU
    obtain ⟨hxL, hxU⟩ := (satisfies_union x L U).mp hx
    exact ⟨⟨L, hL, hxL⟩, ⟨U, hU, hxU⟩⟩
  · rintro ⟨⟨L, hL, hxL⟩, ⟨U, hU, hxU⟩⟩
    exact ⟨L ∪ U, Finset.mem_image.mpr ⟨(L, U), Finset.mem_product.mpr ⟨hL, hU⟩, rfl⟩,
      (satisfies_union x L U).mpr ⟨hxL, hxU⟩⟩

/-- Every half-open interval of binary values is a disjunction of at most
`(n + 1)^2` conjunctions of literals. No assumptions on the endpoints are needed. -/
theorem exists_intervalDNF (n lo hi : ℕ) :
    ∃ D : Finset (Finset (Fin n × Bool)), D.card ≤ (n + 1) ^ 2 ∧
      ∀ x : Fin n → Bool,
        (lo ≤ (binaryEquiv n x).val ∧ (binaryEquiv n x).val < hi) ↔
          ∃ C ∈ D, ∀ p ∈ C, x p.1 = p.2 := by
  exact ⟨intervalDNF n lo hi, intervalDNF_card n lo hi,
    fun x => (satisfies_intervalDNF x lo hi).symm⟩

/-- The number of words in a half-open interval, with the upper endpoint clipped
at the size of the code space. Natural subtraction also handles empty intervals. -/
theorem card_binaryInterval (n lo hi : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun x => lo ≤ binaryValue x ∧ binaryValue x < hi)).card = min hi (2 ^ n) - lo := by
  let words := (Finset.univ : Finset (Fin n → Bool)).filter
    (fun x => lo ≤ binaryValue x ∧ binaryValue x < hi)
  have himage : words.image binaryValue = Finset.Ico lo (min hi (2 ^ n)) := by
    ext k
    simp only [words, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨hlo, lt_min hhi (binaryValue_lt x)⟩
    · rintro ⟨hlo, hhi⟩
      have hbound : k < 2 ^ n := hhi.trans_le (min_le_right _ _)
      let y : Fin (2 ^ n) := ⟨k, hbound⟩
      have hval : binaryValue ((binaryEquiv n).symm y) = k :=
        congrArg Fin.val ((binaryEquiv n).apply_symm_apply y)
      refine ⟨(binaryEquiv n).symm y, ⟨?_, ?_⟩, hval⟩
      · rwa [hval]
      · rw [hval]
        exact hhi.trans_le (min_le_left _ _)
  change words.card = _
  rw [← Finset.card_image_of_injective words (binaryValue_injective n), himage, Nat.card_Ico]

/-- Rounding both scaled endpoints up preserves half-open membership on the
uniform dyadic grid. Endpoints outside `[0, 1]` are allowed. -/
theorem satisfies_intervalDNF_dyadic {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {n : ℕ} (x : Fin n → Bool) (lo hi : R) :
    SatisfiesDNF x (intervalDNF n (Nat.ceil (lo * (2 : R) ^ n)) (Nat.ceil (hi * (2 : R) ^ n))) ↔
      lo ≤ ((binaryEquiv n x).val : R) / (2 : R) ^ n ∧
        ((binaryEquiv n x).val : R) / (2 : R) ^ n < hi := by
  have hp : (0 : R) < 2 ^ n := pow_pos (by norm_num) _
  rw [satisfies_intervalDNF, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ hp, div_lt_iff₀ hp,
    binaryEquiv_val]

end E3.HeadSandwichInterval
