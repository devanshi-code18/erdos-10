import Erdos10

/-!
# Three-power certificate through 37

The data are witness triples. Lean proves the checker sound and reduces its
finite Boolean checks in the kernel.
-/

open Erdos10

namespace Erdos10.FiniteCertificate

abbrev Triple := Nat × Nat × Nat

def exponents (t : Triple) : List Nat := [t.1, t.2.1, t.2.2]
def value (t : Triple) : Nat := shift (exponents t)

def smallPrimes : List Nat := [3, 5, 7, 11]
def extraPrimes : List Nat := [13, 17, 19, 23, 29, 31, 37]

/-- No two members of the bundle give the same residue modulo p. -/
def DistinctAt (p : Nat) : List Triple → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, value y % p ≠ value x % p) ∧ DistinctAt p xs

def checkDistinct (p : Nat) : List Triple → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (value y % p ≠ value x % p)) && checkDistinct p xs

theorem checkDistinct_sound {p : Nat} {xs : List Triple} (h : checkDistinct p xs = true) :
    DistinctAt p xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [checkDistinct, Bool.and_eq_true] at h
    exact ⟨fun y hy => of_decide_eq_true ((List.all_eq_true.mp h.1) y hy), ih h.2⟩

theorem filter_preserves_distinct {p : Nat} (keep : Triple → Bool) {xs : List Triple}
    (h : DistinctAt p xs) : DistinctAt p (xs.filter keep) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have hhead : ∀ y ∈ xs, value y % p ≠ value x % p := h.1
    have htail := ih h.2
    cases hx : keep x
    · simpa [List.filter, hx] using htail
    · rw [List.filter_cons, hx]
      exact ⟨fun y hy => hhead y (List.mem_filter.mp hy).1, htail⟩

def keepFor (p r : Nat) (x : Triple) : Bool := decide (value x % p ≠ r % p)

theorem filter_eq_of_all {keep : Triple → Bool} {xs : List Triple}
    (h : ∀ x ∈ xs, keep x = true) : xs.filter keep = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filter, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- A residue condition at p removes at most one member of a bundle. -/
theorem loses_at_most_one {p : Nat} (r : Nat) {xs : List Triple} (hd : DistinctAt p xs) :
    xs.length ≤ (xs.filter (keepFor p r)).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : value x % p = r % p
    · have hkeep : keepFor p r x = false := by simp [keepFor, hx]
      have hall : ∀ y ∈ xs, keepFor p r y = true := by
        intro y hy
        have hne := hd.1 y hy
        rw [hx] at hne
        simp [keepFor, hne]
      simp [List.filter, hkeep, filter_eq_of_all hall]
    · have hkeep : keepFor p r x = true := by simp [keepFor, hx]
      have ht := ih hd.2
      simp only [List.filter_cons, hkeep, if_true, List.length_cons]
      omega

/-- More candidates than residue conditions guarantee a survivor. -/
theorem one_survives (target : Nat → Nat) (ps : List Nat) (xs : List Triple)
    (hd : ∀ p ∈ ps, DistinctAt p xs) (hsize : ps.length < xs.length) :
    ∃ x ∈ xs, ∀ p ∈ ps, value x % p ≠ target p % p := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at hsize
    | cons x xs => exact ⟨x, by simp, by simp⟩
  | cons p ps ih =>
    let filtered := xs.filter (keepFor p (target p))
    have hf : ps.length < filtered.length := by
      have hcount : xs.length ≤ filtered.length + 1 :=
        loses_at_most_one (target p) (hd p (by simp))
      simp only [List.length_cons] at hsize
      omega
    obtain ⟨x, hxf, hrest⟩ := ih filtered (by
      intro q hq
      exact filter_preserves_distinct _ (hd q (by simp [hq]))) hf
    have hx := List.mem_filter.mp hxf
    refine ⟨x, hx.1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst q
      exact of_decide_eq_true hx.2
    · exact hrest q h

abbrev increasing (x : Triple) : Prop := 0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2

def validBundle (xs : List Triple) : Bool :=
  decide (extraPrimes.length < xs.length) &&
  xs.all (fun x => decide (0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2)) &&
  extraPrimes.all (fun p => checkDistinct p xs)

def avoidsSmall (r : Nat) (xs : List Triple) : Bool :=
  xs.all (fun x => smallPrimes.all (fun p => decide (value x % p ≠ r % p)))

def bundles : List (List Triple) := [
  [(20, 26, 77), (5, 16, 26), (6, 41, 44), (10, 44, 65), (49, 50, 56), (14, 53, 72), (14, 32, 57), (28, 30, 61)],
  [(18, 35, 53), (39, 54, 61), (10, 15, 21), (17, 42, 51), (33, 47, 66), (3, 14, 41), (14, 69, 75), (31, 33, 78)],
  [(21, 70, 74), (41, 54, 58), (28, 44, 75), (11, 52, 72), (47, 64, 76), (12, 60, 71), (25, 54, 62), (10, 49, 50)],
  [(1, 8, 23), (16, 51, 77), (49, 51, 64), (3, 21, 60), (7, 44, 45), (12, 23, 25), (11, 20, 65), (37, 39, 56)],
  [(8, 45, 46), (29, 30, 52), (16, 21, 26), (1, 36, 50), (18, 37, 60), (25, 40, 50), (17, 22, 76), (56, 73, 78)],
  [(22, 23, 73), (62, 67, 73), (21, 22, 39), (2, 25, 39), (3, 49, 66), (29, 43, 54), (7, 18, 21), (43, 45, 50)],
  [(21, 60, 69), (32, 65, 69), (5, 13, 32), (3, 23, 42), (17, 36, 69), (50, 63, 71), (31, 38, 59), (51, 66, 75)],
  [(38, 40, 55), (31, 46, 68), (12, 18, 27), (23, 50, 64), (2, 19, 32), (11, 22, 56), (54, 59, 68), (28, 34, 47)],
  [(31, 36, 46), (4, 15, 66), (19, 36, 54), (6, 48, 75), (27, 34, 60), (16, 30, 55), (2, 8, 11), (2, 23, 40)],
  [(8, 41, 63), (21, 51, 56), (12, 33, 47), (11, 49, 64), (32, 45, 71), (15, 53, 60), (19, 25, 28), (4, 67, 77)],
  [(1, 9, 52), (49, 56, 65), (2, 43, 71), (13, 48, 49), (5, 53, 64), (19, 30, 67), (15, 19, 70), (9, 21, 36)],
  [(4, 34, 43), (26, 39, 60), (10, 64, 75), (23, 28, 54), (24, 42, 47), (30, 31, 32), (14, 51, 76), (46, 48, 59)],
  [(24, 35, 48), (4, 28, 31), (8, 31, 56), (26, 62, 73), (28, 48, 63), (30, 45, 58), (36, 43, 60), (27, 68, 72)],
  [(11, 36, 78), (7, 32, 78), (8, 27, 34), (6, 32, 51), (58, 59, 60), (28, 30, 55), (31, 34, 48), (10, 52, 55)],
  [(7, 14, 19), (13, 28, 77), (1, 36, 77), (31, 34, 35), (10, 15, 47), (69, 72, 73), (9, 20, 73), (15, 31, 38)],
  [(2, 5, 43), (6, 57, 59), (15, 41, 62), (14, 63, 69), (21, 63, 66), (1, 2, 11), (35, 38, 69), (10, 23, 41)]
]

theorem bundles_valid : bundles.all validBundle = true := by decide

def below : Nat → List Nat
  | 0 => []
  | n + 1 => n :: below n

theorem mem_below {x n : Nat} (hx : x < n) : x ∈ below n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [below, List.mem_cons]
    by_cases he : x = n
    · exact Or.inl he
    · exact Or.inr (ih (by omega))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem every_small_residue_covered :
    (below 1155).all (fun r => bundles.any (avoidsSmall r)) = true := by decide

def smallTarget (target : Nat → Nat) : Nat :=
  385 * target 3 + 231 * target 5 + 330 * target 7 + 210 * target 11

theorem small_target_correct (target : Nat → Nat) {p : Nat} (hp : p ∈ smallPrimes) :
    (smallTarget target % 1155) % p = target p % p := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h <;> subst p <;> unfold smallTarget <;> omega

/-- All independent residue assignments at the odd primes through 37 admit three powers. -/
theorem avoid_primes_through_37 (target : Nat → Nat) :
    ∃ x : Triple, increasing x ∧
      ∀ p ∈ smallPrimes ++ extraPrimes, value x % p ≠ target p % p := by
  let r := smallTarget target % 1155
  have hr : r ∈ below 1155 := mem_below (Nat.mod_lt _ (by decide))
  have hsome := List.all_eq_true.mp every_small_residue_covered r hr
  obtain ⟨xs, hxs, hs⟩ := List.any_eq_true.mp hsome
  have hv := List.all_eq_true.mp bundles_valid xs hxs
  simp only [validBundle, Bool.and_eq_true] at hv
  obtain ⟨x, hx, he⟩ := one_survives target extraPrimes xs
    (fun p hp => checkDistinct_sound (List.all_eq_true.mp hv.2 p hp))
    (of_decide_eq_true hv.1.1)
  refine ⟨x, of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx), ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · have hsx := List.all_eq_true.mp hs x hx
    have hn : value x % p ≠ r % p := of_decide_eq_true (List.all_eq_true.mp hsx p hp)
    simpa only [r, small_target_correct target hp] using hn
  · exact he p hp

private theorem odd_prime_candidates_checked :
    (below 38).all (fun p => decide
      (2 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 → p ∈ smallPrimes ++ extraPrimes)) =
      true := by decide

theorem odd_prime_through_37_in_list {p : Nat} (hp : IsPrime p) (hp2 : p ≠ 2) (hle : p ≤ 37) :
    p ∈ smallPrimes ++ extraPrimes := by
  have hodd : p % 2 = 1 := (prime_two_or_odd hp).resolve_left hp2
  have h3 : p % 3 = 0 → p = 3 := by
    intro h
    exact ((hp.2 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have h5 : p % 5 = 0 → p = 5 := by
    intro h
    exact ((hp.2 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have hmin := hp.1
  by_cases hp3 : p = 3
  · simp [hp3, smallPrimes]
  by_cases hp5 : p = 5
  · simp [hp5, smallPrimes]
  have hrem3 : p % 3 ≠ 0 := fun he => hp3 (h3 he)
  have hrem5 : p % 5 ≠ 0 := fun he => hp5 (h5 he)
  have hb : p ∈ below 38 := mem_below (by omega)
  exact (of_decide_eq_true (List.all_eq_true.mp odd_prime_candidates_checked p hb))
    ⟨hmin, hodd, hrem3, hrem5⟩

theorem three_powers_avoid_primes_through_37 (target : Nat → Nat) :
    ∃ a b c : Nat, 0 < a ∧ a < b ∧ b < c ∧
      ∀ p : Nat, IsPrime p → p ≠ 2 → p ≤ 37 →
        (2 ^ a + 2 ^ b + 2 ^ c) % p ≠ target p % p := by
  obtain ⟨⟨a,b,c⟩, hx, hs⟩ := avoid_primes_through_37 target
  refine ⟨a,b,c,hx.1,hx.2.1,hx.2.2,?_⟩
  intro p hp hp2 hle
  simpa [value, exponents, Nat.add_assoc] using hs p (odd_prime_through_37_in_list hp hp2 hle)

end Erdos10.FiniteCertificate
