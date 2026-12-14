import ExplicitExceptions

/-!
# Consecutive inputs 1,117,175,145 and 1,117,175,146

Lean verifies the two minimum budgets. The separate exhaustive check establishes
the range before them.
-/

namespace Erdos10.FirstFour

open FiniteCertificate (below mem_below)
open ExplicitExceptions (checkTwo checkTwo_sound checkPrime checkPrime_sound)

def divisors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47, 59, 61, 73, 79, 89, 97, 101, 103,
   107, 131, 163, 199, 211, 229, 257, 379, 547, 659, 877, 1381, 1481, 1699, 2099,
   7283, 7703, 19391]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem odd_certificate_valid : checkTwo 1117175145 31 divisors = true := by decide

theorem odd_exception : ¬ PrimeRepresents 2 1117175145 :=
  checkTwo_sound (by decide) odd_certificate_valid

private def powersMod512 : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256]

private theorem power_mod_mem (e : Nat) : 2 ^ e % 512 ∈ powersMod512 := by
  by_cases he : 9 ≤ e
  · have hd : 512 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he
    simp [powersMod512, Nat.mod_eq_zero_of_dvd hd]
  · have verified :
        (below 9).all (fun a => decide (2 ^ a % 512 ∈ powersMod512)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp verified e (mem_below (by omega)))

set_option maxRecDepth 16384 in
private theorem check_triples :
    powersMod512.all (fun a => powersMod512.all (fun b =>
      powersMod512.all (fun c => decide ((a + b + c) % 512 ≠ 360)))) = true := by decide

private theorem residues_miss {a b c : Nat}
    (ha : a ∈ powersMod512) (hb : b ∈ powersMod512) (hc : c ∈ powersMod512) :
    (a + b + c) % 512 ≠ 360 := by
  have hrow := List.all_eq_true.mp check_triples a ha
  have hcol := List.all_eq_true.mp hrow b hb
  exact of_decide_eq_true (List.all_eq_true.mp hcol c hc)

theorem three_powers_miss_360_mod_512 {es : List Nat} (hlen : es.length ≤ 3) :
    shift es % 512 ≠ 360 := by
  have hzero : 0 ∈ powersMod512 := by decide
  cases es with
  | nil => decide
  | cons a es =>
    cases es with
    | nil =>
      have h := residues_miss (power_mod_mem a) hzero hzero
      simpa [Nat.mod_mod] using h
    | cons b es =>
      cases es with
      | nil =>
        have h := residues_miss (power_mod_mem a) (power_mod_mem b) hzero
        simp only [shift_cons, shift_nil, Nat.add_zero]
        omega
      | cons c es =>
        cases es with
        | nil =>
          have h := residues_miss (power_mod_mem a) (power_mod_mem b) (power_mod_mem c)
          simp only [shift_cons, shift_nil, Nat.add_zero]
          omega
        | cons d es => simp at hlen

theorem even_exception : ¬ PrimeRepresents 3 1117175146 := by
  intro hex
  obtain ⟨p, es, hp, hlen, hsum⟩ := hex
  rcases prime_two_or_odd hp with hp2 | hodd
  · subst p
    have hs : shift es = 1117175144 := by omega
    apply three_powers_miss_360_mod_512 hlen
    rw [hs]
  · have hpar : (1117175145 : Nat) % 2 = 1 := by decide
    exact odd_exception (odd_prime_rep_from_successor (k := 2) hpar
      ⟨p, es, ⟨hp, hodd⟩, hlen, hsum⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem witness_prime : IsPrime 9874793 :=
  checkPrime_sound (by decide) (by decide) (show checkPrime 9874793 13 = true by decide)

theorem odd_representation : PrimeRepresents 3 1117175145 :=
  ⟨9874793, [12, 25, 30], witness_prime, by decide, by decide⟩

theorem even_representation : PrimeRepresents 4 1117175146 :=
  ⟨9874793, [0, 12, 25, 30], witness_prime, by decide, by decide⟩

end Erdos10.FirstFour
