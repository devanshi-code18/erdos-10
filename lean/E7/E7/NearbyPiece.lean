import Mathlib

/-!
# E7 / Theorem `thm:cong-nearby` (9.11): first piece (the moment-to-count step)

`many_large`: if `R ≥ 0` on a finite set `I` with `Σ_I R ≥ A > 0` and `Σ_I R² ≤ B`, then
`#{n ∈ I : R(n) ≥ A/(2|I|)} ≥ A²/(4B)` — the paper's "Conclusion" step (with `A ≍ XΛ`, `B ≪ X(Λ+Λ²)`,
`|I| ≍ X`, this is `≫ XΛ/(1+Λ)` integers with `R(n) ≫ Λ`).
`shift_sep`: distinct shifts that are multiples of `2^e` give primes `n − s` at least `2^e` apart.
-/

open Finset BigOperators

namespace E7.Nearby

theorem many_large {ι : Type*} (I : Finset ι) (R : ι → ℝ) (hR : ∀ n ∈ I, 0 ≤ R n) (A B : ℝ) (hA : 0 < A)
    (h1 : A ≤ ∑ n ∈ I, R n) (h2 : ∑ n ∈ I, R n ^ 2 ≤ B) :
    A ^ 2 / (4 * B) ≤ ((I.filter (fun n => A / (2 * I.card) ≤ R n)).card : ℝ) := by
  classical
  have hIne : I.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at h1; linarith
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hIne
  set c := A / (2 * I.card)
  set T := I.filter (fun n => c ≤ R n)
  have hsmall : ∑ n ∈ I.filter (fun n => ¬ c ≤ R n), R n ≤ A / 2 := by
    calc ∑ n ∈ I.filter (fun n => ¬ c ≤ R n), R n ≤ ∑ _n ∈ I.filter (fun n => ¬ c ≤ R n), c :=
          sum_le_sum (fun n hn => (not_le.mp (mem_filter.mp hn).2).le)
      _ ≤ ∑ _n ∈ I, c := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = A / 2 := by rw [sum_const, nsmul_eq_mul]; simp only [c]; field_simp
  have hbig : A / 2 ≤ ∑ n ∈ T, R n := by
    have := sum_filter_add_sum_filter_not I (fun n => c ≤ R n) R
    linarith
  have hCS : (∑ n ∈ T, R n) ^ 2 ≤ T.card * ∑ n ∈ T, R n ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hT2 : ∑ n ∈ T, R n ^ 2 ≤ B :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) h2
  have hB : 0 < B := by
    have : 0 < (A / 2) ^ 2 := by positivity
    have h0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    nlinarith [sum_nonneg (fun n (_ : n ∈ T) => sq_nonneg (R n))]
  rw [div_le_iff₀ (by positivity)]
  have h3 : (A / 2) ^ 2 ≤ (∑ n ∈ T, R n) ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
  have h4 : (T.card : ℝ) * ∑ n ∈ T, R n ^ 2 ≤ T.card * B := mul_le_mul_of_nonneg_left hT2 (Nat.cast_nonneg _)
  nlinarith

/-- distinct shifts that are multiples of `2^e` are at least `2^e` apart -/
theorem shift_sep (e s s' : ℕ) (hs : 2 ^ e ∣ s) (hs' : 2 ^ e ∣ s') (hne : s ≠ s') :
    2 ^ e ≤ Int.natAbs ((s : ℤ) - s') := by
  have hd : (2 ^ e : ℤ) ∣ (s : ℤ) - s' := dvd_sub (by exact_mod_cast hs) (by exact_mod_cast hs')
  have h0 : (s : ℤ) - s' ≠ 0 := by omega
  have := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_pow] at this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h0) this

end E7.Nearby
