import Mathlib

/-!
# Section 4: integers that need four powers (elementary parts)

* Lemma 4.2 (`lem:lower-fermat`): `E4.fermat_lemma`.
* Lemma 4.5 (`lem:lower-aurif`), the halves identity and coprimality: `E4.aurif_halves`,
  `E4.aurif_coprime`, and the norm identity in `ℤ[i]`: `E4.aurif_norms`.
-/

namespace E4

open Nat Finset

/-- **Lemma 4.2 (Fermat numbers).** `F_s = 2^{2^s} + 1`.
(i) if `b - a = 2^s u` with `u` odd then `F_s ∣ 2^a + 2^b`;
(ii) every prime `γ ∣ F_s` has `ord_γ(2) = 2^{s+1}` and `γ ≡ 1 (mod 2^{s+1})`;
(iii) `∏_{s<m} F_s = 2^{2^m} - 1`. -/
theorem fermat_lemma (s : ℕ) :
    (∀ a u : ℕ, Odd u → fermatNumber s ∣ 2 ^ a + 2 ^ (a + 2 ^ s * u)) ∧
    (∀ γ : ℕ, γ.Prime → γ ∣ fermatNumber s →
      orderOf (2 : ZMod γ) = 2 ^ (s + 1) ∧ γ % 2 ^ (s + 1) = 1) ∧
    (∀ m : ℕ, ∏ k ∈ range m, fermatNumber k = 2 ^ (2 ^ m) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a u hu
    have h1 : 2 ^ a + 2 ^ (a + 2 ^ s * u) = 2 ^ a * ((2 ^ (2 ^ s)) ^ u + 1 ^ u) := by
      rw [pow_add, ← pow_mul, one_pow]; ring
    rw [h1, fermatNumber]
    exact Dvd.dvd.mul_left (hu.nat_add_dvd_pow_add_pow _ _) _
  · intro γ hγ hdvd
    have hγ2 : γ ≠ 2 := by
      intro h; rw [h] at hdvd
      exact (Nat.not_even_iff_odd.2 (odd_fermatNumber s)) (even_iff_two_dvd.2 hdvd)
    have : Fact γ.Prime := ⟨hγ⟩
    have ha1 : (2 : ZMod γ) ^ (2 ^ s) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      have := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s) + 1) γ).mpr (by rwa [fermatNumber] at hdvd)
      push_cast at this; exact this
    have ha0 : (2 : ZMod γ) ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero s two_ne_zero), zero_eq_neg] at ha1
      exact one_ne_zero ha1
    have hord : orderOf (2 : ZMod γ) = 2 ^ (s + 1) := by
      have : Fact (2 < γ) := ⟨lt_of_le_of_ne hγ.two_le hγ2.symm⟩
      apply orderOf_eq_prime_pow
      · rw [ha1]; exact ZMod.neg_one_ne_one
      · rw [pow_succ, pow_mul, ha1, neg_one_sq]
    refine ⟨hord, ?_⟩
    have hdvd' := ZMod.orderOf_dvd_card_sub_one ha0
    rw [hord] at hdvd'
    have h1 : 1 ≤ γ := hγ.one_le
    have h2 : 1 < 2 ^ (s + 1) := Nat.one_lt_two_pow (by omega)
    obtain ⟨k, hk⟩ := hdvd'
    have : γ = 2 ^ (s + 1) * k + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · intro m
    rw [prod_fermatNumber, fermatNumber]
    have := Nat.one_le_two_pow (n := 2 ^ m)
    omega

/-- the Aurifeuillian halves `A^∓_m = 2^m ∓ 2^{(m+1)/2} + 1`, `m = 2j + 1` -/
def aurifMinus (j : ℕ) : ℕ := 2 ^ (2 * j + 1) + 1 - 2 ^ (j + 1)
def aurifPlus (j : ℕ) : ℕ := 2 ^ (2 * j + 1) + 2 ^ (j + 1) + 1

/-- **Lemma 4.5, halves identity**: `A^-_m A^+_m = 2^{2m} + 1` for odd `m = 2j+1` -/
theorem aurif_halves (j : ℕ) : aurifMinus j * aurifPlus j = 2 ^ (2 * (2 * j + 1)) + 1 := by
  unfold aurifMinus aurifPlus
  have h1 : 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) + 1 := by
    have : 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  zify [h1]
  have e1 : (2 : ℤ) ^ (2 * (2 * j + 1)) = (2 ^ (2 * j + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
  have e2 : ((2 : ℤ) ^ (j + 1)) ^ 2 = 2 * 2 ^ (2 * j + 1) := by
    rw [← pow_mul, show (j + 1) * 2 = (2 * j + 1) + 1 by ring, pow_succ]; ring
  rw [e1]; nlinarith [e2]

/-- **Lemma 4.5, coprimality**: the two halves are coprime -/
theorem aurif_coprime (j : ℕ) : Nat.Coprime (aurifMinus j) (aurifPlus j) := by
  unfold aurifMinus aurifPlus
  set A := 2 ^ (2 * j + 1)
  set B := 2 ^ (j + 1)
  have hBA : B ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hevA : Even A := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hevB : Even B := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  -- `d ∣` both halves divides their difference `2B = 2^{j+2}` and is odd
  set d := Nat.gcd (A + 1 - B) (A + B + 1)
  have hd1 : d ∣ A + 1 - B := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ A + B + 1 := Nat.gcd_dvd_right _ _
  have hdiff : d ∣ 2 ^ (j + 2) := by
    have : (A + B + 1) - (A + 1 - B) = 2 ^ (j + 2) := by
      have : 2 ^ (j + 2) = 2 * B := by rw [pow_succ]; ring
      omega
    rw [← this]; exact Nat.dvd_sub hd2 hd1
  have hodd : Odd (A + B + 1) := by
    obtain ⟨a, ha⟩ := hevA; obtain ⟨b, hb⟩ := hevB
    exact ⟨a + b, by omega⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdiff
  rcases i with _ | i
  · simpa using hdi
  · exfalso
    have : 2 ∣ d := by rw [hdi, pow_succ]; exact Dvd.intro_left _ rfl
    have h2 : 2 ∣ A + B + 1 := this.trans hd2
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

lemma gauss_pow_re_im (j : ℕ) :
    |((⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1)).re| = 2 ^ j ∧
      |((⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1)).im| = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (⟨1, 1⟩ : GaussianInt) ^ (2 * (j + 1) + 1) =
        (⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1) * ⟨0, 2⟩ := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add]
      congr 1
    rw [e]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp; rw [h2, pow_succ]
    · simp; rw [h1, pow_succ]

/-- **Lemma 4.5, the norms**: with `g = 1 + i`, `{N(1 - g^m), N(1 - (-g)^m)} = {A^-_m, A^+_m}`,
`m = 2j + 1`. -/
theorem aurif_norms (j : ℕ) :
    ((Zsqrtd.norm (1 - (⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1)) = aurifMinus j ∧
      Zsqrtd.norm (1 - (-(⟨1, 1⟩ : GaussianInt)) ^ (2 * j + 1)) = aurifPlus j) ∨
     (Zsqrtd.norm (1 - (⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1)) = aurifPlus j ∧
      Zsqrtd.norm (1 - (-(⟨1, 1⟩ : GaussianInt)) ^ (2 * j + 1)) = aurifMinus j)) := by
  set z := (⟨1, 1⟩ : GaussianInt) ^ (2 * j + 1) with hz
  obtain ⟨hre, him⟩ := gauss_pow_re_im j
  rw [← hz] at hre him
  have hneg : (-(⟨1, 1⟩ : GaussianInt)) ^ (2 * j + 1) = -z := by
    rw [hz, Odd.neg_pow ⟨j, rfl⟩]
  rw [hneg]
  have hBA : 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) + 1 := by
    have : 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : ((aurifMinus j : ℕ) : ℤ) = 2 ^ (2 * j + 1) + 1 - 2 ^ (j + 1) := by
    unfold aurifMinus; push_cast [hBA]; ring
  have hP : ((aurifPlus j : ℕ) : ℤ) = 2 ^ (2 * j + 1) + 2 ^ (j + 1) + 1 := by
    unfold aurifPlus; push_cast; ring
  rw [hM, hP]
  have him2 : z.im * z.im = 2 ^ (2 * j) := by
    have := sq_abs z.im; rw [him] at this; rw [← sq, ← this, ← pow_mul]; ring_nf
  have hre2 : z.re * z.re = 2 ^ (2 * j) := by
    have := sq_abs z.re; rw [hre] at this; rw [← sq, ← this, ← pow_mul]; ring_nf
  have hn1 : Zsqrtd.norm (1 - z) = 1 - 2 * z.re + 2 ^ (2 * j + 1) := by
    rw [Zsqrtd.norm_def]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one]
    rw [pow_succ]; nlinarith [him2, hre2]
  have hn2 : Zsqrtd.norm (1 - -z) = 1 + 2 * z.re + 2 ^ (2 * j + 1) := by
    rw [Zsqrtd.norm_def]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
      Zsqrtd.re_neg, Zsqrtd.im_neg]
    rw [pow_succ]; nlinarith [him2, hre2]
  rw [hn1, hn2]
  rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 ^ j) |>.1 hre with h | h
  · left; rw [h]; constructor <;> ring
  · right; rw [h]; constructor <;> ring

end E4
