import Mathlib

/-!
# Stepanov's method, part 1: Hasse derivatives of `X^n (1 − X)^m`

Over any commutative ring:
* `hasse_one_sub`: `D^{(i)}(1 − X)` is `1 − X`, `−1`, `0` for `i = 0`, `1`, `≥ 2`;
* `hasse_one_sub_pow`: `D^{(k)}(1 − X)^m = C(m,k)(−1)^k (1 − X)^{m−k}`;
* `hasse_key`: `X^j (1 − X)^j D^{(j)}(X^{a+s}(1 − X)^r) = X^s (1 − X)^r g` with
  `g = Σ_{i ≤ j} C(a+s, i) C(r, j−i) (−1)^{j−i} X^{a+j−i} (1 − X)^i` (`gpoly`), `deg g ≤ a + j`.
Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Stepanov

variable {R : Type*} [CommRing R]

theorem hasse_one_sub (i : ℕ) :
    hasseDeriv i (1 - X : R[X]) = if i = 0 then 1 - X else if i = 1 then -1 else 0 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i
    · simp [hasseDeriv_zero']
    · simp [hasseDeriv_one']
  · rw [if_neg (by omega), if_neg (by omega), map_sub, hasseDeriv_apply_one i (by omega),
      hasseDeriv_X (R := R) i (show 1 < i by omega), sub_zero]

theorem hasse_one_sub_pow : ∀ (m k : ℕ),
    hasseDeriv k ((1 - X : R[X]) ^ m) = C (((m.choose k : ℕ) : R) * (-1) ^ k) * (1 - X) ^ (m - k)
  | 0, k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hasseDeriv_zero']
    · rw [pow_zero, hasseDeriv_apply_one k hk, Nat.choose_eq_zero_of_lt hk]; simp
  | m + 1, k => by
    rw [pow_succ', hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hasseDeriv_zero']; ring
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ i ∈ range k', hasseDeriv (i + 1 + 1) (1 - X : R[X]) *
        hasseDeriv (k' + 1 - (i + 1 + 1)) ((1 - X) ^ m) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hasse_one_sub, if_neg (by omega), if_neg (by omega), zero_mul]
    rw [hrest, zero_add, hasse_one_sub, hasse_one_sub, if_neg (by omega), if_pos rfl, if_pos rfl,
      Nat.sub_zero, show k' + 1 - (0 + 1) = k' by omega, hasse_one_sub_pow m k',
      hasse_one_sub_pow m (k' + 1)]
    -- compare with `C(m+1, k'+1) (−1)^{k'+1} (1−X)^{m−k'}`
    rw [Nat.choose_succ_succ', show m + 1 - (k' + 1) = m - k' by omega]
    rcases Nat.lt_or_ge m (k' + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt]
      rcases Nat.lt_or_ge m k' with hlt' | hge'
      · rw [Nat.choose_eq_zero_of_lt hlt']; simp
      · have : m = k' := by omega
        subst this
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, map_zero, zero_add,
          Nat.cast_add, Nat.choose_self, Nat.cast_one, map_mul, map_pow, map_neg, map_one, map_add,
          add_zero, mul_zero]
        ring
    · have e1 : m - k' = (m - (k' + 1)) + 1 := by omega
      rw [e1, pow_succ]
      push_cast
      simp only [map_mul, map_add, map_pow, map_neg, map_one]
      ring

/-- `D^{(i)} X^n = C(n,i) X^{n−i}`. -/
theorem hasse_X_pow (n i : ℕ) : hasseDeriv i (X ^ n : R[X]) = C ((n.choose i : ℕ) : R) * X ^ (n - i) := by
  rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial, mul_one]

/-- The polynomial `g` of the key identity. -/
noncomputable def gpoly (a s r j : ℕ) : R[X] :=
  ∑ i ∈ range (j + 1), C ((((a + s).choose i * r.choose (j - i) : ℕ) : R) * (-1) ^ (j - i)) *
    X ^ (a + j - i) * (1 - X) ^ i

theorem gpoly_natDegree (a s r j : ℕ) : (gpoly a s r j : R[X]).natDegree ≤ a + j := by
  unfold gpoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
  calc (C ((((a + s).choose i * r.choose (j - i) : ℕ) : R) * (-1) ^ (j - i)) * X ^ (a + j - i) *
        (1 - X : R[X]) ^ i).natDegree
      ≤ (C ((((a + s).choose i * r.choose (j - i) : ℕ) : R) * (-1) ^ (j - i)) * X ^ (a + j - i)).natDegree +
          ((1 - X : R[X]) ^ i).natDegree := natDegree_mul_le
    _ ≤ (a + j - i) + i := by
        gcongr
        · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
        · calc ((1 - X : R[X]) ^ i).natDegree ≤ i * (1 - X : R[X]).natDegree := natDegree_pow_le
            _ ≤ i * 1 := by
                gcongr
                exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
            _ = i := mul_one i
    _ = a + j := by omega

/-- **The key identity.** -/
theorem hasse_key (a s r j : ℕ) :
    (X : R[X]) ^ j * (1 - X) ^ j * hasseDeriv j (X ^ (a + s) * (1 - X) ^ r) =
      X ^ s * (1 - X) ^ r * gpoly a s r j := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, gpoly,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
  simp only
  rw [hasse_X_pow, hasse_one_sub_pow]
  by_cases h1 : i ≤ a + s
  · by_cases h2 : j - i ≤ r
    · have e1 : X ^ j * X ^ (a + s - i) = (X : R[X]) ^ s * X ^ (a + j - i) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have e2 : (1 - X : R[X]) ^ j * (1 - X) ^ (r - (j - i)) = (1 - X) ^ r * (1 - X) ^ i := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simp only [Nat.cast_mul, C_mul]
      calc (X : R[X]) ^ j * (1 - X) ^ j * (C (((a + s).choose i : ℕ) : R) * X ^ (a + s - i) *
            (C ((r.choose (j - i) : ℕ) : R) * C ((-1 : R) ^ (j - i)) * (1 - X) ^ (r - (j - i))))
          = C (((a + s).choose i : ℕ) : R) * C ((r.choose (j - i) : ℕ) : R) * C ((-1 : R) ^ (j - i)) *
              (X ^ j * X ^ (a + s - i)) * ((1 - X) ^ j * (1 - X) ^ (r - (j - i))) := by ring
        _ = _ := by rw [e1, e2]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : r < j - i)]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : a + s < i)]; simp

end Erdos10.E2.Stepanov
