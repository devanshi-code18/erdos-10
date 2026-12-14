import Std

namespace Erdos10

private theorem dvd_of_dvd_two_mul {d m : Nat} (hodd : d % 2 = 1)
    (h : d ∣ 2 * m) : d ∣ m := by
  obtain ⟨k, hk⟩ := h
  have hmod := congrArg (fun x : Nat => x % 2) hk
  have hkeven : k % 2 = 0 := by
    simpa only [Nat.mul_mod_right, Nat.mul_mod d k 2, hodd, Nat.one_mul, Nat.mod_mod]
      using hmod.symm
  have hkhalf : k = 2 * (k / 2) := by omega
  refine ⟨k / 2, ?_⟩
  rw [hkhalf, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at hk
  omega

private theorem dvd_of_dvd_two_pow_mul {d m : Nat} (hodd : d % 2 = 1)
    (a : Nat) (h : d ∣ 2 ^ a * m) : d ∣ m := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [Nat.pow_add_one', Nat.mul_assoc] at h
    exact ih (dvd_of_dvd_two_mul hodd h)

/-- The common divisors of two odd remainders are controlled by the gap in exponents. -/
theorem gcd_sub_two_pows_eq_mersenne {m a b : Nat} (hab : a ≤ b)
    (hm : 2 ^ b ≤ m) (hodd : (m - 2 ^ a) % 2 = 1) :
    Nat.gcd (m - 2 ^ a) (m - 2 ^ b) =
      Nat.gcd (m - 2 ^ a) (2 ^ (b - a) - 1) := by
  let r := m - 2 ^ a
  let s := m - 2 ^ b
  let t := 2 ^ (b - a) - 1
  have hp : 0 < 2 ^ (b - a) := Nat.pow_pos (by decide)
  have ht : t + 1 = 2 ^ (b - a) := by
    dsimp [t]
    omega
  have hprod : 2 ^ a * t + 2 ^ a = 2 ^ b := by
    calc
      2 ^ a * t + 2 ^ a = 2 ^ a * (t + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ b := by rw [ht, ← Nat.pow_add, Nat.add_sub_of_le hab]
  have hrs : r = s + 2 ^ a * t := by
    dsimp [r, s]
    omega
  change Nat.gcd r s = Nat.gcd r t
  apply Nat.dvd_antisymm
  · have hdr := Nat.gcd_dvd_left r s
    have hds := Nat.gcd_dvd_right r s
    have hdt : Nat.gcd r s ∣ 2 ^ a * t := by
      exact (Nat.dvd_add_iff_right hds).mpr (hrs ▸ hdr)
    have hdodd : Nat.gcd r s % 2 = 1 := by
      obtain ⟨k, hk⟩ := hdr
      have hdmod := congrArg (fun x : Nat => x % 2) hk
      change r % 2 = (Nat.gcd r s * k) % 2 at hdmod
      change r % 2 = 1 at hodd
      rw [hodd, Nat.mul_mod] at hdmod
      by_cases heven : Nat.gcd r s % 2 = 0
      · simp [heven] at hdmod
      · omega
    exact Nat.dvd_gcd hdr (dvd_of_dvd_two_pow_mul hdodd a hdt)
  · have hdr := Nat.gcd_dvd_left r t
    have hdt := Nat.dvd_trans (Nat.gcd_dvd_right r t) (Nat.dvd_mul_left t (2 ^ a))
    exact Nat.dvd_gcd hdr ((Nat.dvd_add_iff_left hdt).mpr (hrs ▸ hdr))

/-- A block of exponents gives pairwise coprime remainders under finite Mersenne avoidance. -/
theorem pairwise_coprime_sub_two_pows {m lo length : Nat} (good : Nat → Prop)
    (hrange : ∀ e, good e → lo ≤ e ∧ e < lo + length)
    (hsize : ∀ e, good e → 2 ^ e ≤ m)
    (hodd : ∀ e, good e → (m - 2 ^ e) % 2 = 1)
    (havoid : ∀ e, good e → ∀ j, 0 < j → j < length →
      Nat.gcd (m - 2 ^ e) (2 ^ j - 1) = 1) :
    ∀ a b, good a → good b → a ≠ b → Nat.gcd (m - 2 ^ a) (m - 2 ^ b) = 1 := by
  have ordered : ∀ a b, good a → good b → a < b →
      Nat.gcd (m - 2 ^ a) (m - 2 ^ b) = 1 := by
    intro a b ha hb hab
    obtain ⟨halow, _⟩ := hrange a ha
    obtain ⟨_, hbhigh⟩ := hrange b hb
    rw [gcd_sub_two_pows_eq_mersenne (Nat.le_of_lt hab) (hsize b hb) (hodd a ha)]
    exact havoid a ha (b - a) (by omega) (by omega)
  intro a b ha hb hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hba
  · exact ordered a b ha hb hab
  · rw [Nat.gcd_comm]
    exact ordered b a hb ha hba

end Erdos10
