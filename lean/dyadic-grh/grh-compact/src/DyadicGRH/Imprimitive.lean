module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Induction of dyadic Dirichlet characters

At positive powers of two the nonunits are the same on integer arguments, so
induction from one such level to another preserves every coefficient, including
those at even indices.
-/

public section

namespace DyadicGRH

/-- A change between positive dyadic levels preserves every integer coefficient. -/
theorem changeLevel_two_pow_apply_int {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hjk : 2 ^ j ∣ 2 ^ k) (χ : DirichletCharacter ℂ (2 ^ j)) (a : ℤ) :
    χ.changeLevel hjk a = χ a := by
  have hr : IsCoprime a ((2 ^ k : ℕ) : ℤ) ↔ IsCoprime a ((2 ^ j : ℕ) : ℤ) := by
    simp only [Int.natCast_pow, Int.cast_ofNat_Int, IsCoprime.pow_right_iff hj,
      IsCoprime.pow_right_iff hk]
  by_cases ha : IsCoprime a ((2 ^ k : ℕ) : ℤ)
  · exact χ.changeLevel_eq_cast_of_dvd' hjk ha
  · rw [(DirichletCharacter.apply_eq_zero_iff _ a).2 ha,
      (DirichletCharacter.apply_eq_zero_iff _ a).2 (mt hr.mpr ha)]

/-- The natural-number specialization, for Dirichlet series and prime sums. -/
theorem changeLevel_two_pow_apply_nat {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (hjk : 2 ^ j ∣ 2 ^ k) (χ : DirichletCharacter ℂ (2 ^ j)) (a : ℕ) :
    χ.changeLevel hjk a = χ a := by
  simpa using changeLevel_two_pow_apply_int hj hk hjk χ (a : ℤ)

/-- A nonprincipal dyadic character is induced from a nonprincipal primitive dyadic character
of positive conductor exponent. Its coefficients agree at every natural-number argument. -/
theorem exists_primitive_two_pow_of_ne_one {k : ℕ}
    (χ : DirichletCharacter ℂ (2 ^ k)) (hχ : χ ≠ 1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ χ.conductor = 2 ^ j ∧
      ∃ (χ₀ : DirichletCharacter ℂ (2 ^ j)) (h : 2 ^ j ∣ 2 ^ k),
        χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀.changeLevel h = χ ∧
          ∀ a : ℕ, χ a = χ₀ a := by
  let _ : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp χ.conductor_dvd_level
  have hj₀ : 0 < j := by
    by_contra! hj₀
    have hjz : j = 0 := Nat.eq_zero_of_le_zero hj₀
    exact hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (by simpa [hjz] using hj))
  have lift_primitive (d : ℕ) (hd : χ.conductor = d) :
      ∃ (χ₀ : DirichletCharacter ℂ d) (h : d ∣ 2 ^ k),
        χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀.changeLevel h = χ := by
    subst d
    refine ⟨χ.primitiveCharacter, χ.conductor_dvd_level, χ.primitiveCharacter_isPrimitive, ?_,
      χ.changeLevel_primitiveCharacter⟩
    intro h₀
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h₀, DirichletCharacter.changeLevel_one]
  obtain ⟨χ₀, h, hprim, hne, hind⟩ := lift_primitive _ hj
  refine ⟨j, hj₀, hjk, hj, χ₀, h, hprim, hne, hind, fun a ↦ ?_⟩
  rw [← hind]
  exact changeLevel_two_pow_apply_nat hj₀ (hj₀.trans_le hjk) h χ₀ a

open Finset ArithmeticFunction

/-- The even-indexed part of the von Mangoldt sum consists exactly of the powers of two.
The sum over all divisors of the largest admissible power of two is the same sum, since the
extra divisor `1` has zero weight. -/
private theorem sum_even_vonMangoldt (N : ℕ) (hN : N ≠ 0) :
    ∑ a ∈ (Ioc 0 N).filter (fun a ↦ 2 ∣ a), vonMangoldt a =
      Real.log ((2 ^ Nat.log 2 N : ℕ) : ℝ) := by
  let P : ℕ := 2 ^ Nat.log 2 N
  have hP : P ≠ 0 := pow_ne_zero _ (by decide)
  have hPN : P ≤ N := Nat.pow_log_le_self 2 hN
  calc
    _ = ∑ a ∈ P.divisors.filter (fun a ↦ 2 ∣ a), vonMangoldt a := by
      symm
      refine sum_subset (fun a ha ↦ ?_) (fun a ha hmiss ↦ ?_)
      · obtain ⟨haP, ha2⟩ := mem_filter.mp ha
        have had := (Nat.mem_divisors.mp haP).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hP),
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) had).trans hPN⟩, ha2⟩
      · by_contra hMangoldt
        obtain ⟨p, e, hp, he, rfl⟩ :=
          (isPrimePow_nat_iff a).mp (vonMangoldt_ne_zero_iff.mp hMangoldt)
        obtain ⟨haN, h2⟩ := mem_filter.mp ha
        have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Nat.prime_two.dvd_of_dvd_pow h2)
        subst p
        have heN := Nat.le_log_of_pow_le (by decide : 1 < 2) (mem_Ioc.mp haN).2
        exact hmiss (mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨pow_dvd_pow 2 heN, hP⟩, h2⟩)
    _ = ∑ a ∈ P.divisors, vonMangoldt a := by
      refine sum_subset (fun _ ha ↦ (mem_filter.mp ha).1) (fun a ha hmiss ↦ ?_)
      obtain ⟨e, _, hae⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.mem_divisors.mp ha).1
      rw [hae]
      have he : e = 0 := by
        by_contra hne
        exact hmiss (mem_filter.mpr ⟨ha, hae ▸ dvd_pow_self 2 hne⟩)
      simp [he]
    _ = _ := vonMangoldt_sum

/-- At positive dyadic level the principal twist omits precisely the powers-of-two
contribution to the von Mangoldt sum. -/
theorem principal_two_pow_psi_eq {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ a ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ (2 ^ k)) a * (vonMangoldt a : ℂ)) =
      (Chebyshev.psi x : ℂ) - (Real.log ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) : ℂ) := by
  have hN : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt <| (Nat.le_floor_iff' Nat.one_ne_zero).mpr
    (by simpa only [Nat.cast_one] using hx)
  have he := sum_even_vonMangoldt ⌊x⌋₊ hN
  have hcoeff (a : ℕ) : (1 : DirichletCharacter ℂ (2 ^ k)) a =
      if 2 ∣ a then 0 else 1 := by
    have hu := ZMod.isUnit_natCast_iff_not_dvd_pow (a := a) Nat.prime_two hk
    by_cases ha : 2 ∣ a
    · rw [ite_eq_left ha]
      exact MulChar.map_nonunit _ (not_not.mpr ha ∘ hu.mp)
    · rw [ite_eq_right ha]
      exact MulChar.one_apply (hu.mpr ha)
  simp_rw [hcoeff]
  rw [Chebyshev.psi, ← he, Complex.ofReal_sum, Complex.ofReal_sum, sum_filter]
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun a _ ↦ ?_)
  by_cases ha : 2 ∣ a <;> simp [ha]

/-- The size of the prime-two correction is at most `log x`. -/
theorem principal_two_pow_psi_error_le {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    ‖(∑ a ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ (2 ^ k)) a * (vonMangoldt a : ℂ)) -
      (Chebyshev.psi x : ℂ)‖ ≤ Real.log x := by
  rw [principal_two_pow_psi_eq hk hx, sub_sub_cancel_left, norm_neg, Complex.norm_real]
  have hN : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt <| (Nat.le_floor_iff' Nat.one_ne_zero).mpr
    (by simpa only [Nat.cast_one] using hx)
  have h₁ : (1 : ℝ) ≤ ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
  have h₂ : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
    calc
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN
      _ ≤ x := Nat.floor_le (zero_le_one.trans hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₁)]
  exact Real.log_le_log (zero_lt_one.trans_le h₁) h₂

end DyadicGRH
