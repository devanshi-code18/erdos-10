import E5.Lower

/-!
# Large primes of prescribed order for Theorem 4.7

The first prime comes from the integer specialization of Stewart's cyclotomic bound.
When the order is `4m` with `m` odd, it divides exactly one Aurifeuillian half, so
Lemma 4.6 applied to the other half supplies a distinct second prime.
-/

namespace E5.Lower

open Polynomial

/-- The size threshold from Stewart's cyclotomic bound. -/
noncomputable def stewartSize (d : ℕ) : ℝ :=
  (d : ℝ) * Real.exp (Real.log d / (104 * Real.log (Real.log d)))

/-- Stewart (2013), Theorem 1, specialized to `(α, β) = (2, 1)` and written as
existence of a sufficiently large rational prime divisor of `Φ_d(2)`. -/
def StewartCyclotomic : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ (cyclotomic d ℤ).eval 2 ∧ stewartSize d < (q : ℝ)

/-- Above the fixed cutoff, the size threshold is at least the order. -/
theorem stewartSize_ge (d : ℕ) (hd : 16 ≤ d) : (d : ℝ) ≤ stewartSize d := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 < Real.log d := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hloglog : 0 < Real.log (Real.log d) := Real.log_pos hlog
  have hpos : 0 ≤ Real.log d / (104 * Real.log (Real.log d)) := by positivity
  unfold stewartSize
  calc
    (d : ℝ) = d * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp hpos) (by positivity)

/-- A cyclotomic divisor larger than the index gives exactly that order modulo the prime. -/
theorem orderOf_two_eq_of_cyclotomic_dvd {d q : ℕ} (hd : 0 < d) (hq : q.Prime) (hdq : d < q)
    (hdiv : (q : ℤ) ∣ (cyclotomic d ℤ).eval 2) : orderOf (2 : ZMod q) = d := by
  have : Fact q.Prime := ⟨hq⟩
  have hnot : ¬ q ∣ d := fun h => (not_le_of_gt hdq) (Nat.le_of_dvd hd h)
  have : NeZero (d : ZMod q) := ⟨fun h => hnot ((ZMod.natCast_eq_zero_iff d q).mp h)⟩
  have hzero : (((cyclotomic d ℤ).eval 2 : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdiv
  have hroot : IsRoot (cyclotomic d (ZMod q)) (2 : ZMod q) := by
    have heval := Polynomial.eval_map_apply (p := cyclotomic d ℤ) (Int.castRingHom (ZMod q)) (2 : ℤ)
    have htwo : Int.castRingHom (ZMod q) (2 : ℤ) = (2 : ZMod q) := by norm_num
    rw [htwo, Polynomial.map_cyclotomic_int] at heval
    exact heval.trans hzero
  exact IsPrimitiveRoot.iff_orderOf.mp (Polynomial.isRoot_cyclotomic_iff.mp hroot)

/-- A prime of order `4m` divides `2^(2m) + 1`. -/
theorem dvd_two_pow_half_add_one_of_order {q m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hord : orderOf (2 : ZMod q) = 4 * m) : (q : ℤ) ∣ (2 : ℤ) ^ (2 * m) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let x := (2 : ZMod q) ^ (2 * m)
  have hx1 : x ≠ 1 := by
    intro hx
    have hdiv : orderOf (2 : ZMod q) ∣ 2 * m := orderOf_dvd_of_pow_eq_one hx
    rw [hord] at hdiv
    have hle := Nat.le_of_dvd (show 0 < 2 * m by omega) hdiv
    omega
  have hx2 : x ^ 2 = 1 := by
    dsimp [x]
    rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, ← hord, pow_orderOf_eq_one]
  have hmul : (x - 1) * (x + 1) = 0 := by
    calc
      _ = x ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hx2
  have hxneg := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx1)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  push_cast
  exact hxneg

/-- A prime of order `4m` divides exactly one of the coprime halves. -/
theorem order_four_mul_dvd_one_half {q m : ℕ} (hq : q.Prime) (hm : Odd m) (hm3 : 3 ≤ m)
    (hord : orderOf (2 : ZMod q) = 4 * m) :
    ((q : ℤ) ∣ Aminus m ∧ ¬ (q : ℤ) ∣ Aplus m) ∨
      ((q : ℤ) ∣ Aplus m ∧ ¬ (q : ℤ) ∣ Aminus m) := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hprod : (q : ℤ) ∣ Aminus m * Aplus m := by
    rw [halves_mul m hm]
    exact dvd_two_pow_half_add_one_of_order hq (by omega) hord
  have hcop := halves_coprime m hm hm3
  have hnot (ha : (q : ℤ) ∣ Aminus m) (hb : (q : ℤ) ∣ Aplus m) : False :=
    hqZ.not_isUnit (hcop.isUnit_of_dvd' ha hb)
  rcases hqZ.dvd_or_dvd hprod with ha | hb
  · exact Or.inl ⟨ha, hnot ha⟩
  · exact Or.inr ⟨hb, fun ha => hnot ha hb⟩

/-- Two indexed choices of large primes, the second on indices `d ≡ 4 (mod 8)`. -/
structure Supply47 where
  cutoff : ℕ
  cutoff_ge : 16 ≤ cutoff
  first : ℕ → ℕ
  second : ℕ → ℕ
  first_spec : ∀ d : ℕ, cutoff ≤ d →
    (first d).Prime ∧ orderOf (2 : ZMod (first d)) = d ∧ stewartSize d < (first d : ℝ)
  second_spec : ∀ d : ℕ, cutoff ≤ d → d % 8 = 4 →
    (second d).Prime ∧ orderOf (2 : ZMod (second d)) = d ∧
      hsize (d / 4) < (second d : ℝ) ∧ second d ≠ first d

/-- Construct the prime supply from the three named arithmetic inputs. -/
theorem supply47_of_inputs (hStewart : StewartCyclotomic) (hHong : HongIneq) (hSchinzel : Schinzel) :
    Nonempty Supply47 := by
  classical
  obtain ⟨a, ha⟩ := hStewart
  obtain ⟨b, hb⟩ := second_prime hHong hSchinzel
  let cutoff := max 16 (max a (4 * max b 3))
  have h16 : 16 ≤ cutoff := le_max_left _ _
  have hca : a ≤ cutoff := (le_max_left a _).trans (le_max_right 16 _)
  have hcb : 4 * max b 3 ≤ cutoff := (le_max_right a _).trans (le_max_right 16 _)
  have hFirst (d : ℕ) : ∃ q : ℕ, cutoff ≤ d →
      q.Prime ∧ orderOf (2 : ZMod q) = d ∧ stewartSize d < (q : ℝ) := by
    by_cases hd : cutoff ≤ d
    · obtain ⟨q, hq, hdiv, hsize⟩ := ha d (hca.trans hd)
      have hd16 := h16.trans hd
      have hdq : d < q := by exact_mod_cast (stewartSize_ge d hd16).trans_lt hsize
      exact ⟨q, fun _ => ⟨hq, orderOf_two_eq_of_cyclotomic_dvd (by omega) hq hdq hdiv, hsize⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose first hfirst using hFirst
  have hSecond (d : ℕ) : ∃ q : ℕ, cutoff ≤ d → d % 8 = 4 →
      q.Prime ∧ orderOf (2 : ZMod q) = d ∧ hsize (d / 4) < (q : ℝ) ∧ q ≠ first d := by
    by_cases hd : cutoff ≤ d
    · by_cases hmod : d % 8 = 4
      · let m := d / 4
        have hdm : 4 * m = d := by dsimp [m]; omega
        have hm : Odd m := ⟨d / 8, by dsimp [m]; omega⟩
        have hdb := hcb.trans hd
        have hmBound : max b 3 ≤ m := by dsimp [m]; omega
        have hm3 : 3 ≤ m := (le_max_right b 3).trans hmBound
        obtain ⟨hprime, hord, _⟩ := hfirst d hd
        have hhalf : ∃ A : ℤ, (A = Aminus m ∨ A = Aplus m) ∧ ¬ (first d : ℤ) ∣ A := by
          rcases order_four_mul_dvd_one_half hprime hm hm3 (hord.trans hdm.symm) with h | h
          · exact ⟨Aplus m, Or.inr rfl, h.2⟩
          · exact ⟨Aminus m, Or.inl rfl, h.2⟩
        obtain ⟨A, hA, hnA⟩ := hhalf
        obtain ⟨q, hq, hqA, hqord, hqsize⟩ := hb m ((le_max_left b 3).trans hmBound) hm A hA
        refine ⟨q, fun _ _ => ⟨hq, hqord.trans hdm, hqsize, ?_⟩⟩
        intro hqfirst
        exact hnA (hqfirst ▸ hqA)
      · exact ⟨0, fun _ h => (hmod h).elim⟩
    · exact ⟨0, fun h _ => (hd h).elim⟩
  choose second hsecond using hSecond
  exact ⟨⟨cutoff, h16, first, second, hfirst, hsecond⟩⟩

end E5.Lower
