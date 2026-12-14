import Mathlib

/-!
# Section 4: integers that need four powers — Lemma 4.2 (Fermat numbers) and Lemma 4.5 (Aurifeuillian halves)
-/

namespace E5.Lower

open Nat Finset

/-- **Lemma 4.2 (i).** If `b − a = 2^s u` with `u` odd, then `F_s ∣ 2^a + 2^b`. -/
theorem fermat_dvd (s a u : ℕ) (hu : Odd u) : fermatNumber s ∣ 2 ^ a + 2 ^ (a + 2 ^ s * u) := by
  have h : 2 ^ (2 ^ s) + 1 ∣ (2 ^ (2 ^ s)) ^ u + 1 ^ u := Odd.nat_add_dvd_pow_add_pow _ _ hu
  rw [one_pow] at h
  have e : 2 ^ a + 2 ^ (a + 2 ^ s * u) = 2 ^ a * ((2 ^ (2 ^ s)) ^ u + 1) := by
    rw [pow_add, ← pow_mul]; ring
  rw [e, fermatNumber]
  exact Dvd.dvd.mul_left h _

/-- **Lemma 4.2 (ii).** Every prime `γ ∣ F_s` has `ord_γ(2) = 2^{s+1}` and `γ ≡ 1 (mod 2^{s+1})`. -/
theorem fermat_prime_order (s γ : ℕ) (hγ : γ.Prime) (hd : γ ∣ fermatNumber s) :
    orderOf (2 : ZMod γ) = 2 ^ (s + 1) ∧ γ % 2 ^ (s + 1) = 1 := by
  have : Fact γ.Prime := ⟨hγ⟩
  have hγ2 : γ ≠ 2 := by
    intro h; subst h
    have := (odd_fermatNumber s)
    exact (Nat.not_even_iff_odd.2 this) (even_iff_two_dvd.2 hd)
  have : Fact (2 < γ) := Fact.mk (lt_of_le_of_ne hγ.two_le (Ne.symm hγ2))
  have ha1 : (2 : ZMod γ) ^ (2 ^ s) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s) + 1) γ).mpr hd
    exact_mod_cast this
  have hord : orderOf (2 : ZMod γ) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [ha1]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, ha1, neg_one_sq]
  refine ⟨hord, ?_⟩
  obtain ⟨k, hk⟩ := pow_pow_add_primeFactors_one_lt hγ hγ2 hd
  rw [hk, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

/-- **Lemma 4.2 (iii).** `Π_{s<m} F_s = 2^{2^m} − 1`. -/
theorem prod_fermat (m : ℕ) : ∏ s ∈ range m, fermatNumber s = 2 ^ (2 ^ m) - 1 := by
  rw [prod_fermatNumber, fermatNumber]; omega

/-! ## Lemma 4.5: Aurifeuillian halves -/

/-- `A^−_m = 2^m − 2^{(m+1)/2} + 1` and `A^+_m = 2^m + 2^{(m+1)/2} + 1` (as integers) -/
def Aminus (m : ℕ) : ℤ := 2 ^ m - 2 ^ ((m + 1) / 2) + 1
def Aplus (m : ℕ) : ℤ := 2 ^ m + 2 ^ ((m + 1) / 2) + 1

/-- `A^−_m A^+_m = 2^{2m} + 1` for odd `m` -/
theorem halves_mul (m : ℕ) (hm : Odd m) : Aminus m * Aplus m = 2 ^ (2 * m) + 1 := by
  obtain ⟨k, rfl⟩ := hm
  unfold Aminus Aplus
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  ring

/-- the halves are coprime -/
theorem halves_coprime (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) : IsCoprime (Aminus m) (Aplus m) := by
  obtain ⟨k, rfl⟩ := hm
  unfold Aminus Aplus
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d := Int.gcd (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1)
  have h1 : (d : ℤ) ∣ 2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1 := Int.gcd_dvd_left _ _
  have h2 : (d : ℤ) ∣ 2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1 := Int.gcd_dvd_right _ _
  -- d divides the difference 2^{k+2}
  have h3 : (d : ℤ) ∣ 2 ^ (k + 2) := by
    have := dvd_sub h2 h1
    rw [show (2 : ℤ) ^ (2 * k + 1) + 2 ^ (k + 1) + 1 - (2 ^ (2 * k + 1) - 2 ^ (k + 1) + 1) = 2 ^ (k + 2) by ring] at this
    exact this
  -- d is odd (divides an odd number)
  have hodd : Odd ((2 : ℤ) ^ (2 * k + 1) - 2 ^ (k + 1) + 1) := by
    have : Even ((2 : ℤ) ^ (2 * k + 1) - 2 ^ (k + 1)) := by
      apply Even.sub
      · exact (even_two.pow_of_ne_zero (by omega))
      · exact (even_two.pow_of_ne_zero (by omega))
    exact this.add_one
  have hd2 : ¬ (2 : ℤ) ∣ d := fun h => by
    have := dvd_trans h h1
    exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
  -- an odd divisor of a power of two is 1
  have hd : (d : ℤ) ∣ 2 ^ (k + 2) := h3
  have : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h; apply hd2; exact_mod_cast h
  have hdn : d ∣ 2 ^ (k + 2) := by exact_mod_cast hd
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right (k + 2) this) hdn

end E5.Lower

namespace E5.Lower

open GaussianInt

/-- `g = 1 + i` -/
def g : GaussianInt := ⟨1, 1⟩

lemma g_sq : g ^ 2 = ⟨0, 2⟩ := by
  ext <;> simp only [g, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> norm_num

lemma g_pow_odd (k : ℕ) : |(g ^ (2 * k + 1)).re| = 2 ^ k ∧ |(g ^ (2 * k + 1)).im| = 2 ^ k := by
  induction k with
  | zero => simp [g]
  | succ k ih =>
    have e : g ^ (2 * (k + 1) + 1) = g ^ (2 * k + 1) * ⟨0, 2⟩ := by
      rw [← g_sq, ← pow_add, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
    rw [e]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    set a := (g ^ (2 * k + 1)).re
    set b := (g ^ (2 * k + 1)).im
    have e1 : a * 0 + -1 * b * 2 = -(2 * b) := by ring
    have e2 : a * 2 + b * 0 = 2 * a := by ring
    rw [e1, e2, abs_neg, abs_mul, abs_mul, ih.2, ih.1, pow_succ]
    norm_num
    ring

lemma norm_g_pow (m : ℕ) : (g ^ m).norm = 2 ^ m := by
  show Zsqrtd.normMonoidHom (g ^ m) = 2 ^ m
  rw [map_pow]
  show (Zsqrtd.norm g) ^ m = 2 ^ m
  rw [Zsqrtd.norm_def]; simp [g]

lemma norm_one_sub (w : GaussianInt) : (1 - w).norm = 1 - 2 * w.re + w.norm := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one]; ring

lemma norm_one_add (w : GaussianInt) : (1 + w).norm = 1 + 2 * w.re + w.norm := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one]; ring

/-- **Lemma 4.5, halves as norms.** `{N(1 − g^m), N(1 − (−g)^m)} = {A^−_m, A^+_m}` for odd `m`. -/
theorem halves_norms (m : ℕ) (hm : Odd m) :
    ({(1 - g ^ m).norm, (1 - (-g) ^ m).norm} : Set ℤ) = {Aminus m, Aplus m} := by
  obtain ⟨k, rfl⟩ := hm
  rw [Odd.neg_pow ⟨k, rfl⟩, sub_neg_eq_add, norm_one_sub, norm_one_add, norm_g_pow]
  unfold Aminus Aplus
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have h := (g_pow_odd k).1
  rcases abs_eq (by positivity) |>.1 h with h1 | h1 <;> rw [h1]
  · congr 1 <;> ring
  · rw [Set.pair_comm]; congr 1 <;> ring

end E5.Lower

namespace E5.Lower

/-- `i ∈ ℤ[i]` -/
def ii : GaussianInt := ⟨0, 1⟩

lemma two_eq (ε : GaussianInt) (hε : ε = 1 ∨ ε = -1) : (2 : GaussianInt) = -ii * (ε * g) ^ 2 := by
  have : (ε * g) ^ 2 = g ^ 2 := by rcases hε with rfl | rfl <;> ring
  rw [this, g_sq]
  ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma ii_sq : ii ^ 2 = -1 := by
  ext <;> simp [ii, sq, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- **Lemma 4.5, primitive divisors.** If a maximal ideal `𝔓` of `ℤ[i]` is a primitive divisor of
`(εg)^m − 1` (`m` odd, `ε = ±1`), then its norm `|ℤ[i]/𝔓|` is a rational prime `p` with `p ∈ 𝔓`,
`ord_p(2) = 4m`, `p ≡ 1 (mod 4)` (so `p` splits), and `p ∣ N(1 − (εg)^m)`. -/
theorem primitive_prime (m : ℕ) (hm : Odd m) (ε : GaussianInt) (hε : ε = 1 ∨ ε = -1)
    (P : Ideal GaussianInt) [hP : P.IsMaximal]
    (h1 : (ε * g) ^ m - 1 ∈ P) (h2 : ∀ j, 0 < j → j < m → (ε * g) ^ j - 1 ∉ P) :
    ∃ p : ℕ, p.Prime ∧ Nat.card (GaussianInt ⧸ P) = p ∧ (p : GaussianInt) ∈ P ∧
      orderOf (2 : ZMod p) = 4 * m ∧ p % 4 = 1 ∧ (p : ℤ) ∣ (1 - (ε * g) ^ m).norm := by
  letI : Field (GaussianInt ⧸ P) := Ideal.Quotient.field P
  set π := Ideal.Quotient.mk P
  have hm0 : 0 < m := hm.pos
  set x := π (ε * g)
  have hx1 : x ^ m = 1 := by
    have : π ((ε * g) ^ m - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h1
    rw [map_sub, map_pow, map_one, sub_eq_zero] at this; exact this
  have hxj : ∀ j, j < m → 0 < j → x ^ j ≠ 1 := by
    intro j hj hj0 h
    apply h2 j hj0 hj
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]; exact h
  have hordx : orderOf x = m := (orderOf_eq_iff hm0).2 ⟨hx1, hxj⟩
  have hcop : Nat.Coprime m 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm.not_two_dvd_nat).symm
  have hcop4 : Nat.Coprime 4 m := by
    have := Nat.Coprime.pow_left 2 hcop.symm; norm_num at this; exact this
  have hordy : orderOf (x ^ 2) = m := by
    rw [orderOf_pow' x two_ne_zero, hordx, hcop.gcd_eq_one, Nat.div_one]
  set z := π (-ii)
  have hz2 : z ^ 2 = -1 := by
    rw [← map_pow, neg_sq, ii_sq, map_neg, map_one]
  have h2F : (2 : GaussianInt ⧸ P) = z * x ^ 2 := by
    rw [← map_pow, ← map_mul, ← two_eq ε hε, map_ofNat]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz2; simp at hz2
  have hx0 : x ≠ 0 := by intro h; rw [h, zero_pow hm0.ne'] at hx1; exact zero_ne_one hx1
  have h20 : (2 : GaussianInt ⧸ P) ≠ 0 := by rw [h2F]; exact mul_ne_zero hz0 (pow_ne_zero _ hx0)
  have hn1 : (-1 : GaussianInt ⧸ P) ≠ 1 := by
    intro h; apply h20
    calc (2 : GaussianInt ⧸ P) = 1 + 1 := by norm_num
      _ = 1 + -1 := by rw [h]
      _ = 0 := by ring
  have hordz : orderOf z = 4 := by
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := z) (by rw [pow_one, hz2]; exact hn1)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hz2]; norm_num)
    simpa using this
  have hord2 : orderOf (2 : GaussianInt ⧸ P) = 4 * m := by
    rw [h2F, (Commute.all z (x ^ 2)).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hordz, hordy]; exact hcop4),
      hordz, hordy]
  -- the characteristic
  set p := ringChar (GaussianInt ⧸ P)
  haveI : CharP (GaussianInt ⧸ P) p := ringChar.charP _
  set w := 1 - (ε * g) ^ m
  have hwP : w ∈ P := by
    have : w = -((ε * g) ^ m - 1) := by simp only [w]; ring
    rw [this]; exact P.neg_mem h1
  have hNF : ((w.norm : ℤ) : GaussianInt ⧸ P) = 0 := by
    have e : ((w.norm : ℤ) : GaussianInt) = w * star w := Zsqrtd.norm_eq_mul_conj w
    have : π ((w.norm : ℤ) : GaussianInt) = 0 := by
      rw [e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (P.mul_mem_right _ hwP)
    simpa using this
  have hw0 : w.norm ≠ 0 := by
    intro h
    have hw : w = 0 := GaussianInt.norm_eq_zero.1 h
    have h1' : (ε * g) ^ m = 1 := by simp only [w] at hw; linear_combination -hw
    have hn : Zsqrtd.normMonoidHom ((ε * g) ^ m) = Zsqrtd.normMonoidHom (1 : GaussianInt) := by rw [h1']
    rw [map_pow, map_one, map_mul] at hn
    have hε' : Zsqrtd.normMonoidHom ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one _
      · show Zsqrtd.norm (-1 : GaussianInt) = 1; simp [Zsqrtd.norm_def]
    have hg' : Zsqrtd.normMonoidHom g = 2 := by
      show Zsqrtd.norm g = 2; simp [Zsqrtd.norm_def, g]
    rw [hε', hg', one_mul] at hn
    have : (2 : ℤ) ≤ 2 ^ m := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm0
    linarith
  have hp0 : p ≠ 0 := by
    intro hp
    have := (CharP.intCast_eq_zero_iff (GaussianInt ⧸ P) p w.norm).1 hNF
    rw [hp, Nat.cast_zero, zero_dvd_iff] at this; exact hw0 this
  have hpprime : p.Prime := (CharP.char_is_prime_or_zero (GaussianInt ⧸ P) p).resolve_right hp0
  haveI : Fact p.Prime := ⟨hpprime⟩
  set ι := ZMod.castHom (dvd_refl p) (GaussianInt ⧸ P)
  have hinj : Function.Injective ι := ι.injective
  have hι2 : ι 2 = 2 := map_ofNat ι 2
  have hord2' : orderOf (2 : ZMod p) = 4 * m := by
    have := orderOf_injective ι.toMonoidHom hinj 2
    rw [← this, ← hord2]; congr 1
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h; apply h20; rw [← hι2, h, map_zero]
  have hdvd := ZMod.orderOf_dvd_card_sub_one h2z
  rw [hord2'] at hdvd
  have hp2 := hpprime.two_le
  have hp4 : p % 4 = 1 := by
    have h4 : 4 ∣ p - 1 := dvd_trans (dvd_mul_right 4 m) hdvd
    omega
  obtain ⟨c, hc⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  have hii2 : π ii * π ii = -1 := by rw [← map_mul, ← sq, ii_sq, map_neg, map_one]
  have hc2 : ι c * ι c = -1 := by rw [← map_mul, ← hc, map_neg, map_one]
  have hi : π ii = ι c ∨ π ii = -ι c := by
    have : (π ii - ι c) * (π ii + ι c) = 0 := by
      have : (π ii - ι c) * (π ii + ι c) = π ii * π ii - ι c * ι c := by ring
      rw [this, hii2, hc2, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · left; exact sub_eq_zero.1 h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hsurj : Function.Surjective ι := by
    intro u
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective u
    have ew : w' = ((w'.re : ℤ) : GaussianInt) + ((w'.im : ℤ) : GaussianInt) * ii := by
      ext <;> simp [ii, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have hπ : Ideal.Quotient.mk P w' = π w' := rfl
    rw [hπ, ew, map_add, map_mul, map_intCast, map_intCast]
    rcases hi with hi | hi
    · refine ⟨(w'.re : ZMod p) + (w'.im : ZMod p) * c, ?_⟩
      rw [hi, map_add, map_mul, map_intCast, map_intCast]
    · refine ⟨(w'.re : ZMod p) + (w'.im : ZMod p) * (-c), ?_⟩
      rw [hi, map_add, map_mul, map_neg, map_intCast, map_intCast]
  have hcard : Nat.card (GaussianInt ⧸ P) = p := by
    rw [← Nat.card_congr (Equiv.ofBijective ι ⟨hinj, hsurj⟩), Nat.card_zmod]
  refine ⟨p, hpprime, hcard, ?_, hord2', hp4, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero _ p
  · exact (CharP.intCast_eq_zero_iff (GaussianInt ⧸ P) p w.norm).1 hNF

end E5.Lower

namespace E5.Lower

open Polynomial

/-- `ε g` is a root of `X^m − 1` modulo any ideal containing `Φ_m(εg)` -/
lemma pow_sub_one_mem (m : ℕ) (γ : GaussianInt) (P : Ideal GaussianInt)
    (h : aeval γ (cyclotomic m ℤ) ∈ P) : γ ^ m - 1 ∈ P := by
  obtain ⟨r, hr⟩ := cyclotomic.dvd_X_pow_sub_one m ℤ
  have : aeval γ ((X : ℤ[X]) ^ m - 1) = aeval γ (cyclotomic m ℤ) * aeval γ r := by rw [hr, map_mul]
  rw [map_sub, map_pow, aeval_X, map_one] at this
  rw [this]; exact P.mul_mem_right _ h

/-- two rational primes in a proper ideal of `ℤ[i]` coincide -/
lemma prime_unique (P : Ideal GaussianInt) (hP : P ≠ ⊤) {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (h : (p : GaussianInt) ∈ P) (h' : (p' : GaussianInt) ∈ P) : p = p' := by
  by_contra hne
  have hc : Nat.Coprime p p' := (Nat.coprime_primes hp hp').2 hne
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hc)
  have : (1 : GaussianInt) ∈ P := by
    have e : (1 : GaussianInt) = (a : GaussianInt) * p + (b : GaussianInt) * p' := by
      have := congrArg (fun t : ℤ => (t : GaussianInt)) hab
      push_cast at this; rw [this]
    rw [e]; exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_left _ h')
  exact hP ((Ideal.eq_top_iff_one P).2 this)

/-- the size function of Lemma 4.6 -/
noncomputable def hsize (n : ℕ) : ℝ := n * Real.exp (0.0001 * Real.log n / Real.log (Real.log n))

/-- **Named input: Hong's inequality (3.1)**, for `γ = ±(1+i)` in `ℚ(i)`: for `n ≥ n₀` some prime ideal
dividing `Φ_n(γ)` lies over a rational prime `P > n exp(0.0001 log n / log log n)`. -/
def HongIneq : Prop :=
  ∃ n₀ : ℕ, ∀ ε : GaussianInt, (ε = 1 ∨ ε = -1) → ∀ n : ℕ, n₀ ≤ n →
    ∃ P : Ideal GaussianInt, P.IsMaximal ∧ aeval (ε * g) (cyclotomic n ℤ) ∈ P ∧
      ∃ p : ℕ, p.Prime ∧ (p : GaussianInt) ∈ P ∧ hsize n < p

/-- **Named input: Schinzel's lemma** for `γ = ±(1+i)`: a prime ideal dividing `Φ_n(γ)` that is not a
primitive divisor of `γ^n − 1` lies over a rational prime dividing `n`. Source: H. Hong,
arXiv:2204.01858, Proposition 2.4(2) (Schinzel 1974, Lemma 4), which assumes `n ≥ 2^{d+1}`; here
`d = [ℚ(i) : ℚ] = 2`, hence `8 ≤ n`. -/
def Schinzel : Prop :=
  ∀ ε : GaussianInt, (ε = 1 ∨ ε = -1) → ∀ n : ℕ, 8 ≤ n → ∀ P : Ideal GaussianInt, P.IsMaximal →
    aeval (ε * g) (cyclotomic n ℤ) ∈ P → (∃ j, 0 < j ∧ j < n ∧ (ε * g) ^ j - 1 ∈ P) →
      ∃ p : ℕ, p.Prime ∧ (p : GaussianInt) ∈ P ∧ p ∣ n

lemma hsize_ge (n : ℕ) (hn : 16 ≤ n) : (n : ℝ) ≤ hsize n := by
  unfold hsize
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hll : 0 < Real.log (Real.log n) := Real.log_pos hl
  have h0 : 0 ≤ 0.0001 * Real.log n / Real.log (Real.log n) := by positivity
  have := Real.one_le_exp h0
  nlinarith

/-- **Lemma 4.6 (second large prime)**, modulo Hong's inequality (3.1) and Schinzel's lemma. -/
theorem second_prime (hH : HongIneq) (hS : Schinzel) :
    ∃ n₀ : ℕ, ∀ m : ℕ, n₀ ≤ m → Odd m → ∀ A : ℤ, (A = Aminus m ∨ A = Aplus m) →
      ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ A ∧ orderOf (2 : ZMod q) = 4 * m ∧ hsize m < q := by
  obtain ⟨n₀, hn₀⟩ := hH
  refine ⟨max n₀ 16, fun m hm hodd A hA => ?_⟩
  have hm16 : 16 ≤ m := le_trans (le_max_right _ _) hm
  -- the half is `N(1 − (εg)^m)` for some `ε = ±1`
  have hhalf : ∃ ε : GaussianInt, (ε = 1 ∨ ε = -1) ∧ (1 - (ε * g) ^ m).norm = A := by
    have hs := halves_norms m hodd
    have hA' : A ∈ ({Aminus m, Aplus m} : Set ℤ) := by rcases hA with rfl | rfl <;> simp
    rw [← hs] at hA'
    rcases hA' with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h.symm⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [show (-1 : GaussianInt) * g = -g by ring]; exact (Set.mem_singleton_iff.1 h).symm
  obtain ⟨ε, hε, hεA⟩ := hhalf
  obtain ⟨P, hPm, hΦ, p, hp, hpP, hpsize⟩ := hn₀ ε hε m (le_trans (le_max_left _ _) hm)
  have hPtop : P ≠ ⊤ := hPm.ne_top
  have hm1 := pow_sub_one_mem m (ε * g) P hΦ
  -- the ideal is a primitive divisor
  have hprim : ∀ j, 0 < j → j < m → (ε * g) ^ j - 1 ∉ P := by
    intro j hj0 hjm hj
    obtain ⟨p', hp', hp'P, hp'm⟩ := hS ε hε m (by omega) P hPm hΦ ⟨j, hj0, hjm, hj⟩
    have := prime_unique P hPtop hp hp' hpP hp'P
    subst this
    have hle : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega) hp'm
    have := hsize_ge m hm16
    linarith
  obtain ⟨q, hq, -, hqP, hord, -, hdvd⟩ := primitive_prime m hodd ε hε P hm1 hprim
  have hqp : q = p := prime_unique P hPtop hq hp hqP hpP
  refine ⟨q, hq, by rw [← hεA]; exact hdvd, hord, by rw [hqp]; exact hpsize⟩

end E5.Lower
