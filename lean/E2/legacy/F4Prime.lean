import F4Generic

/-! Faster trial-division prime certificate: odd divisors only, Bool arithmetic, rows of 256. -/

namespace Erdos10.F4

open FiniteCertificate (below mem_below)

/-- `rowOK p base k`: no `d = base + 2 * i` with `i < k` divides `p`. -/
def rowOK (p base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (p % (base + 2 * k) != 0) && rowOK p base k

theorem rowOK_sound {p base : Nat} : ∀ {k i : Nat}, rowOK p base k = true → i < k → p % (base + 2 * i) ≠ 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, h, hi => by
    simp only [rowOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hik : i = k
    · subst hik; exact h.1
    · exact rowOK_sound h.2 (by omega)

/-- Odd trial division: `p` odd and no odd `d` with `3 ≤ d < 3 + 512 * rows` divides `p`. -/
def checkPrimeOdd (p rows : Nat) : Bool :=
  (p % 2 != 0) && (below rows).all (fun a => rowOK p (3 + 512 * a) 256)

theorem no_odd_divisor {p rows d : Nat} (h : checkPrimeOdd p rows = true)
    (hd3 : 3 ≤ d) (hdodd : d % 2 = 1) (hd : d < 3 + 512 * rows) : p % d ≠ 0 := by
  simp only [checkPrimeOdd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have ha : (d - 3) / 512 < rows := by omega
  have hrow := List.all_eq_true.mp h.2 ((d - 3) / 512) (mem_below ha)
  have hi : ((d - 3) % 512) / 2 < 256 := by omega
  have key := rowOK_sound hrow hi
  have hd' : 3 + 512 * ((d - 3) / 512) + 2 * (((d - 3) % 512) / 2) = d := by omega
  rwa [hd'] at key

theorem checkPrimeOdd_sound {p rows : Nat} (hmin : 3 ≤ p)
    (hbound : p < (3 + 512 * rows) ^ 2) (h : checkPrimeOdd p rows = true) : IsPrime p := by
  have hp2 : p % 2 ≠ 0 := by
    simp only [checkPrimeOdd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1
  have small : ∀ d, 2 ≤ d → d < 3 + 512 * rows → ¬ d ∣ p := by
    intro d hd2 hdb hdvd
    by_cases hev : d % 2 = 0
    · have h2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hev
      exact hp2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 hdvd))
    · exact no_odd_divisor h (by omega) (by omega) hdb (Nat.mod_eq_zero_of_dvd hdvd)
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases hone : d = 1
  · exact Or.inl hone
  by_cases hself : d = p
  · exact Or.inr hself
  obtain ⟨e, hprod⟩ := hd
  have hd2 : 2 ≤ d := by
    by_cases hzero : d = 0
    · simp [hzero] at hprod; omega
    · omega
  have he2 : 2 ≤ e := by
    by_cases hzero : e = 0
    · simp [hzero] at hprod; omega
    · by_cases heone : e = 1
      · simp [heone] at hprod; omega
      · omega
  by_cases hdsmall : d < 3 + 512 * rows
  · exact False.elim (small d hd2 hdsmall ⟨e, hprod⟩)
  by_cases hesmall : e < 3 + 512 * rows
  · exact False.elim (small e he2 hesmall ⟨d, by simpa [Nat.mul_comm] using hprod⟩)
  have hlarge : (3 + 512 * rows) ^ 2 ≤ p := by
    rw [hprod, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_of_not_gt hdsmall) (Nat.le_of_not_gt hesmall)
  omega

open ExplicitExceptions (checkTwo checkTwo_sound)

/-- One explicit exception with the faster prime certificate: `n + 1` needs exactly four powers. -/
theorem needs_exactly_four_odd {n j E rows p : Nat} {divisors : List Nat} (es : List Nat)
    (hodd : n % 2 = 1) (hbound : n < 2 ^ E) (hcert : checkTwo n E divisors = true)
    (hmiss : missThree j ((n - 1) % 2 ^ j) = true)
    (hp3 : 3 ≤ p) (hprow : p < (3 + 512 * rows) ^ 2) (hprime : checkPrimeOdd p rows = true)
    (hlen : es.length ≤ 4) (hsum : n + 1 = p + shift es) :
    ¬ PrimeRepresents 3 (n + 1) ∧ PrimeRepresents 4 (n + 1) :=
  ⟨even_exception_of hodd (checkTwo_sound hbound hcert) hmiss,
   ⟨p, es, checkPrimeOdd_sound hp3 hprow hprime, hlen, hsum⟩⟩

/-- Two-level version (keeps every list short): rows `64 * a + b`, `a < blocks`, `b < 64`. -/
def checkPrimeOdd2 (p blocks : Nat) : Bool :=
  (p % 2 != 0) && (below blocks).all (fun a => (below 64).all (fun b => rowOK p (3 + 512 * (64 * a + b)) 256))

theorem no_odd_divisor2 {p blocks d : Nat} (h : checkPrimeOdd2 p blocks = true)
    (hd3 : 3 ≤ d) (hdodd : d % 2 = 1) (hd : d < 3 + 512 * (64 * blocks)) : p % d ≠ 0 := by
  simp only [checkPrimeOdd2, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have ha : (d - 3) / 512 / 64 < blocks := by omega
  have hrow := List.all_eq_true.mp h.2 ((d - 3) / 512 / 64) (mem_below ha)
  have hb : (d - 3) / 512 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hrow2 := List.all_eq_true.mp hrow ((d - 3) / 512 % 64) (mem_below hb)
  have hi : ((d - 3) % 512) / 2 < 256 := by omega
  have key := rowOK_sound hrow2 hi
  have hd' : 3 + 512 * (64 * ((d - 3) / 512 / 64) + (d - 3) / 512 % 64) + 2 * (((d - 3) % 512) / 2) = d := by omega
  rwa [hd'] at key

theorem checkPrimeOdd2_sound {p blocks : Nat} (hmin : 3 ≤ p)
    (hbound : p < (3 + 512 * (64 * blocks)) ^ 2) (h : checkPrimeOdd2 p blocks = true) : IsPrime p := by
  have hp2 : p % 2 ≠ 0 := by
    simp only [checkPrimeOdd2, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact h.1
  have small : ∀ d, 2 ≤ d → d < 3 + 512 * (64 * blocks) → ¬ d ∣ p := by
    intro d hd2 hdb hdvd
    by_cases hev : d % 2 = 0
    · have h2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hev
      exact hp2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 hdvd))
    · exact no_odd_divisor2 h (by omega) (by omega) hdb (Nat.mod_eq_zero_of_dvd hdvd)
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases hone : d = 1
  · exact Or.inl hone
  by_cases hself : d = p
  · exact Or.inr hself
  obtain ⟨e, hprod⟩ := hd
  have hd2 : 2 ≤ d := by
    by_cases hzero : d = 0
    · simp [hzero] at hprod; omega
    · omega
  have he2 : 2 ≤ e := by
    by_cases hzero : e = 0
    · simp [hzero] at hprod; omega
    · by_cases heone : e = 1
      · simp [heone] at hprod; omega
      · omega
  by_cases hdsmall : d < 3 + 512 * (64 * blocks)
  · exact False.elim (small d hd2 hdsmall ⟨e, hprod⟩)
  by_cases hesmall : e < 3 + 512 * (64 * blocks)
  · exact False.elim (small e he2 hesmall ⟨d, by simpa [Nat.mul_comm] using hprod⟩)
  have hlarge : (3 + 512 * (64 * blocks)) ^ 2 ≤ p := by
    rw [hprod, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_of_not_gt hdsmall) (Nat.le_of_not_gt hesmall)
  omega

theorem needs_exactly_four_odd2 {n j E blocks p : Nat} {divisors : List Nat} (es : List Nat)
    (hodd : n % 2 = 1) (hbound : n < 2 ^ E) (hcert : checkTwo n E divisors = true)
    (hmiss : missThree j ((n - 1) % 2 ^ j) = true)
    (hp3 : 3 ≤ p) (hprow : p < (3 + 512 * (64 * blocks)) ^ 2) (hprime : checkPrimeOdd2 p blocks = true)
    (hlen : es.length ≤ 4) (hsum : n + 1 = p + shift es) :
    ¬ PrimeRepresents 3 (n + 1) ∧ PrimeRepresents 4 (n + 1) :=
  ⟨even_exception_of hodd (checkTwo_sound hbound hcert) hmiss,
   ⟨p, es, checkPrimeOdd2_sound hp3 hprow hprime, hlen, hsum⟩⟩

end Erdos10.F4
