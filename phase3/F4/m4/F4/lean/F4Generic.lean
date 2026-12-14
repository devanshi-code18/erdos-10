import ExplicitExceptions

/-!
# Explicit exceptions beyond 2^47 (phase 3, F4)

Generic lemmas for certificates of the form used in `FirstFour.lean`:
* `checkTwo` (from `ExplicitExceptions`) proves that an odd `n` is not a prime plus at most two powers of two;
* `missThree j r` proves that no sum of at most three powers of two is `r` modulo `2^j`;
* together they give that the even successor `n + 1` is not a prime plus at most three powers of two;
* a trial-division prime certificate gives the representation with four powers.
-/

namespace Erdos10.F4

open FiniteCertificate (below mem_below)
open ExplicitExceptions (checkTwo checkTwo_sound checkPrime checkPrime_sound)

/-- Residues of powers of two modulo `2 ^ j`. -/
def powersMod (j : Nat) : List Nat := 0 :: (below j).map (fun a => 2 ^ a)

theorem power_mod_mem (j e : Nat) : 2 ^ e % 2 ^ j ∈ powersMod j := by
  by_cases he : j ≤ e
  · have hd : 2 ^ j ∣ 2 ^ e := Nat.pow_dvd_pow 2 he
    simp [powersMod, Nat.mod_eq_zero_of_dvd hd]
  · have hlt : 2 ^ e < 2 ^ j := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    rw [Nat.mod_eq_of_lt hlt]
    simp only [powersMod, List.mem_cons, List.mem_map]
    exact Or.inr ⟨e, mem_below (by omega), rfl⟩

theorem zero_mem_powersMod (j : Nat) : 0 ∈ powersMod j := by simp [powersMod]

/-- No three residues of powers of two sum to `r` modulo `2 ^ j`. -/
def missThree (j r : Nat) : Bool :=
  (powersMod j).all (fun a => (powersMod j).all (fun b =>
    (powersMod j).all (fun c => decide ((a + b + c) % 2 ^ j ≠ r))))

theorem residues_miss {j r a b c : Nat} (h : missThree j r = true)
    (ha : a ∈ powersMod j) (hb : b ∈ powersMod j) (hc : c ∈ powersMod j) :
    (a + b + c) % 2 ^ j ≠ r := by
  have hrow := List.all_eq_true.mp h a ha
  have hcol := List.all_eq_true.mp hrow b hb
  exact of_decide_eq_true (List.all_eq_true.mp hcol c hc)

theorem three_powers_miss {j r : Nat} (h : missThree j r = true) {es : List Nat}
    (hlen : es.length ≤ 3) : shift es % 2 ^ j ≠ r := by
  have hz := zero_mem_powersMod j
  have key : ∀ x y z : Nat, (2 ^ x % 2 ^ j + 2 ^ y % 2 ^ j + 2 ^ z % 2 ^ j) % 2 ^ j
      = (2 ^ x + 2 ^ y + 2 ^ z) % 2 ^ j := by
    intro x y z
    simp [Nat.add_mod]
  cases es with
  | nil =>
    have h0 := residues_miss h hz hz hz
    simpa using h0
  | cons a es =>
    cases es with
    | nil =>
      have h1 := residues_miss h (power_mod_mem j a) hz hz
      simpa [Nat.mod_mod] using h1
    | cons b es =>
      cases es with
      | nil =>
        have h2 := residues_miss h (power_mod_mem j a) (power_mod_mem j b) hz
        simp only [shift_cons, shift_nil, Nat.add_zero]
        simp only [Nat.add_zero] at h2
        rwa [← Nat.add_mod] at h2
      | cons c es =>
        cases es with
        | nil =>
          have h3 := residues_miss h (power_mod_mem j a) (power_mod_mem j b) (power_mod_mem j c)
          simp only [shift_cons, shift_nil, Nat.add_zero]
          rw [key a b c] at h3
          rwa [Nat.add_assoc] at h3
        | cons d es => simp at hlen

/-- An odd failure at two powers lifts to its even successor at three powers, given a residue
obstruction for the prime `2` (that is, `n - 1` is not a sum of three powers of two). -/
theorem even_exception_of {n j : Nat} (hodd : n % 2 = 1)
    (hfail : ¬ PrimeRepresents 2 n) (hmiss : missThree j ((n - 1) % 2 ^ j) = true) :
    ¬ PrimeRepresents 3 (n + 1) := by
  intro hrep
  obtain ⟨p, es, hp, hlen, hsum⟩ := hrep
  rcases prime_two_or_odd hp with hp2 | hpo
  · subst p
    have hs : shift es = n - 1 := by omega
    exact three_powers_miss hmiss hlen (by rw [hs])
  · exact hfail (odd_prime_rep_from_successor hodd ⟨p, es, ⟨hp, hpo⟩, hlen, hsum⟩)

/-- The full statement for one explicit exception: `n + 1` needs exactly four powers. -/
theorem needs_exactly_four {n j E rows p : Nat} {divisors : List Nat} (es : List Nat)
    (hodd : n % 2 = 1) (hbound : n < 2 ^ E) (hcert : checkTwo n E divisors = true)
    (hmiss : missThree j ((n - 1) % 2 ^ j) = true)
    (hp2 : 2 ≤ p) (hprow : p < (256 * rows) ^ 2) (hprime : checkPrime p rows = true)
    (hlen : es.length ≤ 4) (hsum : n + 1 = p + shift es) :
    ¬ PrimeRepresents 3 (n + 1) ∧ PrimeRepresents 4 (n + 1) :=
  ⟨even_exception_of hodd (checkTwo_sound hbound hcert) hmiss,
   ⟨p, es, checkPrime_sound hp2 hprow hprime, hlen, hsum⟩⟩

end Erdos10.F4
