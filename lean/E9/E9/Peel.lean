import E9.Three

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`: the peeling, checked stage by stage

A *stage* `(q, c, R)` lifts a triple from the current prime set `cur` to `cur ∪ R`. With
`M = L / q^c` (`L` a fixed number, here the lcm of all orders): every `(p, t) ∈ cur` has `t ∣ M` and
`2^t ≡ 1 (mod p)`, so `2^{x + M j} ≡ 2^x` there; every removed `(p, t, m) ∈ R` has `g = 2^M` of order
exactly `q^m` in `ZMod p` (`q` prime), and `Σ_{R} A_p / q^{3m} < 1` with `A_p = abound` the atom bound.
Then some lift `x + M j`, `j ∈ [0, K)³`, avoids every prime of `cur ∪ R` (`stage_lift`): the bad
lifts of a removed prime number at most `K³ A_p / q^{3m}` (`Three.lift_bad_le`).
-/

namespace Erdos10.E9.Peel

open Finset Erdos10.E9.Three Erdos10.E9.Atom
open Mathlib.Tactic.Primality (powMod powMod_def)

/-- `2^a + 2^b + 2^c ≢ r(p) (mod p)`. -/
def Avoids (r : ℕ → ℕ) (p a b c : ℕ) : Prop := (2 ^ a + 2 ^ b + 2 ^ c) % p ≠ r p % p

/-- A triple of positive exponents avoiding `r` at every prime of `L` (pairs `(p, t)`). -/
def Good (r : ℕ → ℕ) (L : List (ℕ × ℕ)) (x : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ ∀ pt ∈ L, Avoids r pt.1 x.1 x.2.1 x.2.2

/-- Checks for a removed prime `(p, t, m, useE)` at a stage with prime `q` and modulus `M`. -/
def removedOK (q M : ℕ) (pr : ℕ × ℕ × ℕ × Bool) : Bool :=
  2 < pr.1 && 0 < pr.2.1 && 0 < pr.2.2.1 && powMod 2 pr.2.1 pr.1 == 1 &&
    powMod (powMod 2 (M % pr.2.1) pr.1) (q ^ pr.2.2.1) pr.1 == 1 &&
    powMod (powMod 2 (M % pr.2.1) pr.1) (q ^ (pr.2.2.1 - 1)) pr.1 != 1

/-- `Σ_{(p,t,m) ∈ R} A_p / q^{3m}`. -/
def stageSum (q M : ℕ) (R : List (ℕ × ℕ × ℕ × Bool)) : ℚ :=
  (R.map fun pr => (abound pr.1 (powMod 2 (M % pr.2.1) pr.1) (q ^ pr.2.2.1) pr.2.2.2 : ℚ) /
    ((q : ℚ) ^ pr.2.2.1) ^ 3).sum

/-- The stage check. -/
def stageOK (q M : ℕ) (cur : List (ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ × Bool)) : Bool :=
  (cur.all fun pt => decide (1 < pt.1) && M % pt.2 == 0 && powMod 2 pt.2 pt.1 == 1) &&
    R.all (removedOK q M) &&
    decide (stageSum q M R < 1)

theorem natCast_powMod (p b e : ℕ) : ((powMod b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e :=
  Pock.cast_powMod (dvd_refl p) b e

theorem powMod_eq_one_iff {p : ℕ} (hp : 1 < p) (b e : ℕ) :
    powMod b e p = 1 ↔ (b : ZMod p) ^ e = 1 := by
  rw [← natCast_powMod]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have hlt : powMod b e p < p := by rw [powMod_def]; exact Nat.mod_lt _ (by omega)
    have := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by rw [h]; simp)
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at this

theorem avoids_iff (r : ℕ → ℕ) (p a b c : ℕ) :
    Avoids r p a b c ↔ ((2 : ZMod p) ^ a + 2 ^ b + 2 ^ c ≠ (r p : ZMod p)) := by
  unfold Avoids
  rw [Ne, Ne, ← ZMod.natCast_eq_natCast_iff']
  push_cast; rfl

/-- The union of the bad sets, as a fold, with its card bound. -/
theorem card_foldr_union_le {α ι : Type*} [DecidableEq α] (B : ι → Finset α) :
    ∀ L : List ι, (L.foldr (fun i acc => B i ∪ acc) ∅).card ≤ (L.map fun i => (B i).card).sum
  | [] => by simp
  | i :: L => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_foldr_union_le B L) _)

theorem mem_foldr_union {α ι : Type*} [DecidableEq α] (B : ι → Finset α) (a : α) :
    ∀ L : List ι, a ∈ L.foldr (fun i acc => B i ∪ acc) ∅ ↔ ∃ i ∈ L, a ∈ B i
  | [] => by simp
  | i :: L => by
    simp only [List.foldr_cons, mem_union, mem_foldr_union B a L, List.mem_cons]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨i, Or.inl rfl, h⟩
      · exact ⟨j, Or.inr hj, h⟩
    · rintro ⟨j, rfl | hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

theorem stage_lift (r : ℕ → ℕ) (q M : ℕ) (hq : q.Prime) (cur : List (ℕ × ℕ))
    (R : List (ℕ × ℕ × ℕ × Bool)) (hprime : ∀ pr ∈ R, pr.1.Prime) (h : stageOK q M cur R = true)
    (x : ℕ × ℕ × ℕ) (hx : Good r cur x) :
    ∃ x', Good r (cur ++ R.map fun pr => (pr.1, pr.2.1)) x' := by
  have := Fact.mk hq
  simp only [stageOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hcur, hR⟩, hsum⟩ := h
  obtain ⟨hx1, hx2, hx3, hxav⟩ := hx
  -- common range K = q ^ (max m)
  set mm := (R.map fun pr => pr.2.2.1).foldr max 0 with hmm
  have hmle : ∀ pr ∈ R, pr.2.2.1 ≤ mm := by
    intro pr hpr
    have : ∀ L : List (ℕ × ℕ × ℕ × Bool), pr ∈ L → pr.2.2.1 ≤ (L.map fun pr => pr.2.2.1).foldr max 0 := by
      intro L; induction L with
      | nil => simp
      | cons a L ih =>
        intro hm
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hm with rfl | hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
    exact this R hpr
  set K := q ^ mm with hK
  set S := range K ×ˢ range K ×ˢ range K with hS
  -- bad lifts of a removed prime
  let bad : ℕ × ℕ × ℕ × Bool → Finset (ℕ × ℕ × ℕ) := fun pr =>
    S.filter fun j => (2 : ZMod pr.1) ^ (x.1 + M * j.1) + 2 ^ (x.2.1 + M * j.2.1) +
      2 ^ (x.2.2 + M * j.2.2) = (r pr.1 : ZMod pr.1)
  have hbad : ∀ pr ∈ R, ((bad pr).card : ℚ) ≤ (K : ℚ) ^ 3 *
      ((abound pr.1 (powMod 2 (M % pr.2.1) pr.1) (q ^ pr.2.2.1) pr.2.2.2 : ℚ) / ((q : ℚ) ^ pr.2.2.1) ^ 3) := by
    intro pr hpr
    have hp := hprime pr hpr
    have := Fact.mk hp
    have hok := hR pr hpr
    simp only [removedOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨⟨⟨hp2, ht0⟩, hm0⟩, h2t⟩, hgd⟩, hgd'⟩ := hok
    have hp1 : 1 < pr.1 := by omega
    rw [powMod_eq_one_iff hp1] at h2t hgd
    rw [powMod_eq_one_iff hp1] at hgd'
    push_cast at h2t
    set gN := powMod 2 (M % pr.2.1) pr.1 with hgN
    have hg : (gN : ZMod pr.1) = (2 : ZMod pr.1) ^ M := by
      rw [hgN, natCast_powMod]; push_cast
      conv_rhs => rw [← Nat.mod_add_div M pr.2.1, pow_add, pow_mul, h2t, one_pow, mul_one]
    have hord : orderOf (gN : ZMod pr.1) = q ^ pr.2.2.1 := by
      obtain ⟨k, hk⟩ : ∃ k, pr.2.2.1 = k + 1 := ⟨pr.2.2.1 - 1, by omega⟩
      rw [hk] at hgd hgd' ⊢
      simp only [Nat.add_sub_cancel] at hgd'
      exact orderOf_eq_prime_pow hgd' hgd
    have hd0 : 0 < q ^ pr.2.2.1 := pow_pos hq.pos _
    have hdK : q ^ pr.2.2.1 ∣ K := pow_dvd_pow q (hmle pr hpr)
    have hp2' : pr.1 ≠ 2 := by omega
    have hle := lift_bad_le hp2' M K (q ^ pr.2.2.1) x.1 x.2.1 x.2.2 (r pr.1 : ZMod pr.1)
      (by rw [← hg]; exact hord) hd0 hdK (abound pr.1 gN (q ^ pr.2.2.1) pr.2.2.2)
      (fun c₁ c₂ c₃ r' h₁ h₂ h₃ => by
        rw [← hg]; exact atom_le_abound gN (q ^ pr.2.2.1) pr.2.2.2 hord hd0 c₁ c₂ c₃ r' h₁ h₂ h₃)
    have hle0 : (bad pr).card * (q ^ pr.2.2.1) ^ 3 ≤ K ^ 3 * abound pr.1 gN (q ^ pr.2.2.1) pr.2.2.2 := hle
    have hle' : ((bad pr).card : ℚ) * ((q : ℚ) ^ pr.2.2.1) ^ 3 ≤
        (K : ℚ) ^ 3 * (abound pr.1 gN (q ^ pr.2.2.1) pr.2.2.2 : ℚ) := by exact_mod_cast hle0
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hqpos : (0 : ℚ) < ((q : ℚ) ^ pr.2.2.1) ^ 3 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hqpos]; exact hle'
  -- the union of bad sets is smaller than S
  set U := R.foldr (fun pr acc => bad pr ∪ acc) ∅ with hU
  have hUcard : (U.card : ℚ) < (S.card : ℚ) := by
    have h1 : (U.card : ℚ) ≤ ((R.map fun pr => (bad pr).card).sum : ℕ) := by
      exact_mod_cast card_foldr_union_le bad R
    have h2 : (((R.map fun pr => (bad pr).card).sum : ℕ) : ℚ) ≤ (K : ℚ) ^ 3 * stageSum q M R := by
      rw [stageSum, ← List.sum_map_mul_left, Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum (fun pr hpr => hbad pr hpr)
    have h3 : (S.card : ℚ) = (K : ℚ) ^ 3 := by
      rw [hS, card_product, card_product, card_range]; push_cast; ring
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have hKpos : (0 : ℚ) < (K : ℚ) ^ 3 := by rw [hK]; push_cast; positivity
    calc (U.card : ℚ) ≤ (K : ℚ) ^ 3 * stageSum q M R := h1.trans h2
      _ < (K : ℚ) ^ 3 * 1 := by gcongr
      _ = S.card := by rw [h3, mul_one]
  obtain ⟨j, hjS, hjU⟩ : ∃ j ∈ S, j ∉ U := by
    by_contra hcon
    push Not at hcon
    have : S ⊆ U := hcon
    have := card_le_card this
    have : (S.card : ℚ) ≤ U.card := by exact_mod_cast this
    linarith
  refine ⟨(x.1 + M * j.1, x.2.1 + M * j.2.1, x.2.2 + M * j.2.2), ?_, ?_, ?_, ?_⟩
  · exact le_trans hx1 (Nat.le_add_right _ _)
  · exact le_trans hx2 (Nat.le_add_right _ _)
  · exact le_trans hx3 (Nat.le_add_right _ _)
  · intro pt hpt
    rcases List.mem_append.mp hpt with hc | hr
    · -- primes already avoided: 2^M ≡ 1
      have hc' := hcur pt hc
      obtain ⟨⟨hp1, hMt⟩, h2t⟩ := hc'
      have hav := hxav pt hc
      rw [avoids_iff] at hav ⊢
      have h2M : (2 : ZMod pt.1) ^ M = 1 := by
        rw [powMod_eq_one_iff hp1] at h2t
        push_cast at h2t
        rw [← Nat.mod_add_div M pt.2, hMt, zero_add, pow_mul, h2t, one_pow]
      simp only [pow_add, pow_mul, h2M, one_pow, mul_one]
      exact hav
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hr
      rw [avoids_iff]
      intro heq
      apply hjU
      rw [hU, mem_foldr_union]
      exact ⟨pr, hpr, mem_filter.mpr ⟨hjS, heq⟩⟩

/-- The pairs `(p, t)` of a removed group. -/
def addR (R : List (ℕ × ℕ × ℕ × Bool)) : List (ℕ × ℕ) := R.map fun pr => (pr.1, pr.2.1)

/-- Run the stages outward from `cur`; `M = L / q^c` at stage `(q, c, R)`; `q = 2` or `q ∈ P`,
removed `p ∈ P`. -/
def checkStages (L : ℕ) (P : List ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ × List (ℕ × ℕ × ℕ × Bool)) → Bool
  | _, [] => true
  | cur, (q, c, R) :: rest =>
    (q == 2 || P.contains q) && (R.all fun pr => P.contains pr.1) && stageOK q (L / q ^ c) cur R &&
      checkStages L P (cur ++ addR R) rest

/-- The prime set after all stages. -/
def finalSet : List (ℕ × ℕ) → List (ℕ × ℕ × List (ℕ × ℕ × ℕ × Bool)) → List (ℕ × ℕ)
  | cur, [] => cur
  | cur, (_, _, R) :: rest => finalSet (cur ++ addR R) rest

theorem of_checkStages (r : ℕ → ℕ) (L : ℕ) (P : List ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (stages : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × Bool))) (cur : List (ℕ × ℕ)),
      checkStages L P cur stages = true → (∃ x, Good r cur x) →
        ∃ x, Good r (finalSet cur stages) x
  | [], cur, _, hx => hx
  | (q, c, R) :: rest, cur, h, ⟨x, hx⟩ => by
    simp only [checkStages, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hq, hRP⟩, hst⟩, hrest⟩ := h
    have hqp : q.Prime := by rcases hq with rfl | hq; exact Nat.prime_two; exact hP q hq
    have hprime : ∀ pr ∈ R, pr.1.Prime := fun pr hpr => hP _ (hRP pr hpr)
    obtain ⟨x', hx'⟩ := stage_lift r q (L / q ^ c) hqp cur R hprime hst x hx
    exact of_checkStages r L P hP rest (cur ++ addR R) hrest ⟨x', hx'⟩

/-- `n` has a factor `f` with `2 ≤ f < n`, `f ≤ 100`. -/
def hasSmallFactor (n : ℕ) : Bool := (List.range 101).any fun f => 2 ≤ f && f < n && n % f == 0

theorem not_prime_of_hasSmallFactor {n : ℕ} (h : hasSmallFactor n = true) : ¬ n.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf2, hfn⟩, hmod⟩ := h
  intro hp
  have := (Nat.prime_def_lt.mp hp).2 f hfn (Nat.dvd_of_mod_eq_zero hmod)
  omega

/-- Every odd prime `n ≤ B` lies in `P`. -/
def completeCheck (B : ℕ) (P : List ℕ) : Bool :=
  (List.range (B + 1)).all fun n => decide (n < 3) || n % 2 == 0 || hasSmallFactor n || P.contains n

theorem mem_of_completeCheck {B : ℕ} {P : List ℕ} (h : completeCheck B P = true) (n : ℕ)
    (hn : n.Prime) (h2 : n ≠ 2) (hB : n ≤ B) : n ∈ P := by
  simp only [completeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem] at h
  rcases h n (by omega) with ((h3 | hev) | hsf) | hmem
  · have := hn.two_le; interval_cases n <;> simp_all
  · exact absurd (hn.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hev)) (by omega)
  · exact absurd hn (not_prime_of_hasSmallFactor hsf)
  · exact hmem

end Erdos10.E9.Peel
