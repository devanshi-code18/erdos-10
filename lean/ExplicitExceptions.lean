import Applications
import FiniteCertificate

/-!
# An explicit pair of exceptions

The certificate uses only integer divisibility. Every exponent in a possible
representation is at most the binary logarithm of the target.
-/

namespace Erdos10.ExplicitExceptions

open FiniteCertificate (below mem_below)

def failsAt (n s : Nat) (divisors : List Nat) : Bool :=
  decide (n - s < 2) ||
    divisors.any (fun d => decide (1 < d ∧ d < n - s ∧ (n - s) % d = 0))

theorem failsAt_sound {n p s : Nat} {divisors : List Nat}
    (h : failsAt n s divisors = true) (hp : IsPrime p) (hn : n = p + s) :
    False := by
  have hrem : n - s = p := by omega
  simp only [failsAt, hrem, Bool.or_eq_true] at h
  rcases h with hsmall | hfactor
  · exact (Nat.not_lt_of_ge hp.1) (of_decide_eq_true hsmall)
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hfactor
  obtain ⟨hgt, hlt, hmod⟩ := of_decide_eq_true hd
  rcases hp.2 d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

def checkTwo (n exponentCount : Nat) (divisors : List Nat) : Bool :=
  let exponents := below exponentCount
  failsAt n 0 divisors &&
    exponents.all (fun a => failsAt n (2 ^ a) divisors &&
      exponents.all (fun b => failsAt n (2 ^ a + 2 ^ b) divisors))

private theorem exponent_mem {e n exponentCount : Nat}
    (hn : n ≠ 0) (hbound : n < 2 ^ exponentCount) (he : 2 ^ e ≤ n) :
    e ∈ below exponentCount :=
  mem_below (Nat.lt_of_le_of_lt ((Nat.le_log2 hn).mpr he) ((Nat.log2_lt hn).mpr hbound))

theorem checkTwo_sound {n exponentCount : Nat} {divisors : List Nat}
    (hbound : n < 2 ^ exponentCount) (h : checkTwo n exponentCount divisors = true) :
    ¬ PrimeRepresents 2 n := by
  intro hrep
  obtain ⟨p, es, hp, hlen, hsum⟩ := hrep
  have hpmin := hp.1
  have hn : n ≠ 0 := by omega
  simp only [checkTwo, Bool.and_eq_true] at h
  cases es with
  | nil =>
      exact failsAt_sound h.1 hp (by simpa using hsum)
  | cons a es =>
      cases es with
      | nil =>
          simp only [shift_cons, shift_nil, Nat.add_zero] at hsum
          have ha := List.all_eq_true.mp h.2 a (exponent_mem hn hbound (by omega))
          simp only [Bool.and_eq_true] at ha
          exact failsAt_sound ha.1 hp hsum
      | cons b es =>
          cases es with
          | nil =>
              simp only [shift_cons, shift_nil, Nat.add_zero] at hsum
              have hshift : 2 ^ a + 2 ^ b ≤ n := by
                rw [hsum]
                exact Nat.le_add_left _ _
              have ha := List.all_eq_true.mp h.2 a
                (exponent_mem hn hbound (Nat.le_trans (Nat.le_add_right _ _) hshift))
              simp only [Bool.and_eq_true] at ha
              have hb := List.all_eq_true.mp ha.2 b
                (exponent_mem hn hbound (Nat.le_trans (Nat.le_add_left _ _) hshift))
              exact failsAt_sound hb hp hsum
          | cons c es => simp at hlen

def witnessDivisors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 83, 89,
   97, 107, 157, 163, 173, 197, 257, 263, 367, 373, 397, 443, 563, 577, 1367,
   2273, 10039, 21911, 42391, 127493, 274139]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem certificate_valid : checkTwo 208730613375 38 witnessDivisors = true := by decide

theorem odd_exception : ¬ PrimeRepresents 2 208730613375 :=
  checkTwo_sound (by decide) certificate_valid

theorem even_exception : ¬ PrimeRepresents 3 208730613376 :=
  successor_of_failed_two_at_31 (by decide : 208730613375 % 32 = 31) odd_exception

/-- Check candidate divisors in rows to keep kernel reduction depth small. -/
def checkPrime (p rows : Nat) : Bool :=
  (below rows).all (fun a => (below 256).all (fun b =>
    let d := 256 * a + b
    decide (d < 2 ∨ p % d ≠ 0)))

private theorem noSmallDivisors {p rows d : Nat}
    (h : checkPrime p rows = true) (hmin : 2 ≤ d) (hbound : d < 256 * rows) :
    ¬ d ∣ p := by
  have ha : d / 256 < rows := by omega
  have hb := Nat.mod_lt d (by decide : 0 < 256)
  have hrow := List.all_eq_true.mp h (d / 256) (mem_below ha)
  have hitem := List.all_eq_true.mp hrow (d % 256) (mem_below hb)
  have hd : 256 * (d / 256) + d % 256 = d := Nat.div_add_mod d 256
  have hgood : d < 2 ∨ p % d ≠ 0 := by simpa only [hd] using of_decide_eq_true hitem
  intro hdvd
  rcases hgood with hsmall | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

theorem checkPrime_sound {p rows : Nat} (hmin : 2 ≤ p)
    (hbound : p < (256 * rows) ^ 2) (h : checkPrime p rows = true) : IsPrime p := by
  refine ⟨hmin, ?_⟩
  intro d hd
  by_cases hone : d = 1
  · exact Or.inl hone
  by_cases hself : d = p
  · exact Or.inr hself
  obtain ⟨e, hprod⟩ := hd
  have hd2 : 2 ≤ d := by
    by_cases hzero : d = 0
    · simp [hzero] at hprod
      omega
    · omega
  have he2 : 2 ≤ e := by
    by_cases hzero : e = 0
    · simp [hzero] at hprod
      omega
    · by_cases heone : e = 1
      · simp [heone] at hprod
        omega
      · omega
  by_cases hdsmall : d < 256 * rows
  · exact False.elim (noSmallDivisors h hd2 hdsmall ⟨e, hprod⟩)
  by_cases hesmall : e < 256 * rows
  · exact False.elim (noSmallDivisors h he2 hesmall ⟨d, by simpa [Nat.mul_comm] using hprod⟩)
  have hlarge : (256 * rows) ^ 2 ≤ p := by
    rw [hprod, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_of_not_gt hdsmall) (Nat.le_of_not_gt hesmall)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
theorem witness_prime : IsPrime 2571658879 :=
  checkPrime_sound (by decide) (by decide) (show checkPrime 2571658879 199 = true by decide)

theorem odd_representation : PrimeRepresents 3 208730613375 :=
  ⟨2571658879, [19, 36, 37], witness_prime, by decide, by decide⟩

theorem even_representation : PrimeRepresents 4 208730613376 :=
  ⟨2571658879, [0, 19, 36, 37], witness_prime, by decide, by decide⟩

end Erdos10.ExplicitExceptions
