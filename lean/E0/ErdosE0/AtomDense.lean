import ErdosE0.TwoPrime

/-!
# Lemma 9.1 (subgroup atom lemma): statement, and the dense case from BGK

Paper v22, Lemma 9.1 (`lem:atom`): for every fixed `A > 2` there are an even `K_A` and a constant
`C_A` such that for every odd prime `p`, every subgroup `H ≤ 𝔽_p^*` of size `d ≥ 2`, every even
`K ≥ K_A` and independent `X_1, …, X_K` with `X_i` uniform on a coset `x_i H`, for every `c`:
`Pr(X_1 + ⋯ + X_K = c) ≤ 1/p + C_A d^{-A}`, and if `p ≥ d^{2A+2}` the term `1/p` may be omitted.

`Pr(X_1 + ⋯ + X_K = c) = cnt H x c / d^K` (see `Fourier.lean`).

This file: the statement `AtomLemma`, and the dense case `p < d^{2A+2}` from BGK (`atom_dense`).
The sparse case (sum-product flattening) is in `AtomSparse.lean`.
-/

namespace Erdos10.E0

open Finset

/-- The conclusion of **Lemma 9.1** for one value of `A`. -/
def AtomBound (A : ℝ) : Prop :=
  ∃ KA : ℕ, Even KA ∧ ∃ CA : ℝ, ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 →
    ∀ H : Subgroup (ZMod p)ˣ, 2 ≤ Nat.card H →
      ∀ K : ℕ, KA ≤ K → Even K → ∀ (x : Fin K → (ZMod p)ˣ) (c : ZMod p),
        (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
            1 / p + CA * (Nat.card H : ℝ) ^ (-A) ∧
          ((Nat.card H : ℝ) ^ (2 * A + 2) ≤ p →
            (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
              CA * (Nat.card H : ℝ) ^ (-A))

/-- **Lemma 9.1** (subgroup atom lemma): `AtomBound A` for every `A > 2`. -/
def AtomLemma : Prop := ∀ A : ℝ, 2 < A → AtomBound A

theorem card_le_prime (p : ℕ) [NeZero p] (hp : p.Prime) (H : Subgroup (ZMod p)ˣ) :
    (Nat.card H : ℝ) ≤ p := by
  have h1 : Nat.card H ≤ Nat.card (ZMod p)ˣ := Subgroup.card_le_card_group H
  have h2 := card_units_lt p hp
  exact_mod_cast (h1.trans h2.le)

theorem muHat_pow_antitone (H : Subgroup (ZMod p)ˣ) [NeZero p] (t : ZMod p) {K₀ K : ℕ}
    (h : K₀ ≤ K) : muHat H t ^ K ≤ muHat H t ^ K₀ :=
  pow_le_pow_of_le_one (muHat_nonneg H t) (muHat_le_one H t) h

/-- **Lemma 9.1, dense case** (`p < d^{2A+2}`), from BGK: there are `K₀` and `C₀` with
`Pr(∑ X_i = c) ≤ 1/p + C₀ d^{-A}` for every `K ≥ K₀` (any parity). -/
theorem atom_dense (hBGK : BGK) (A : ℝ) (hA : 0 < A) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
      ∀ H : Subgroup (ZMod p)ˣ, (p : ℝ) < (Nat.card H : ℝ) ^ (2 * A + 2) →
        ∀ K : ℕ, K₀ ≤ K → ∀ (x : Fin K → (ZMod p)ˣ) (c : ZMod p),
          (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
            1 / p + C₀ * (Nat.card H : ℝ) ^ (-A) := by
  obtain ⟨η, hη, C, hC⟩ := hBGK (1 / (2 * A + 2)) (by positivity)
  set C' := max C 1
  refine ⟨⌈A / η⌉₊ + 1, Nat.succ_pos _, C' ^ (⌈A / η⌉₊ + 1), by positivity, ?_⟩
  intro p _ hp H hdense K hK x c
  set K₀ := ⌈A / η⌉₊ + 1
  set d : ℝ := (Nat.card H : ℝ) with hd_def
  have hd1 : (1 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast Nat.card_pos (α := H)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hdp : d ≤ p := card_le_prime p hp H
  -- d ≥ p^{1/(2A+2)}
  have hdense' : (p : ℝ) ^ (1 / (2 * A + 2)) ≤ d := by
    have h := Real.rpow_le_rpow (by linarith) hdense.le (show 0 ≤ 1 / (2 * A + 2) by positivity)
    rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel (by positivity), Real.rpow_one] at h
  -- pointwise bound on the Fourier coefficients
  have hcoef : ∀ t ∈ (Finset.univ.erase (0 : ZMod p)), muHat H t ≤ C' * (p : ℝ) ^ (-η) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.1 ht).1
    have := hC p hp H hdense' t ht0
    unfold muHat
    rw [div_le_iff₀ (by linarith)]
    calc ‖expSum H t‖ ≤ C * d * (p : ℝ) ^ (-η) := this
      _ ≤ C' * d * (p : ℝ) ^ (-η) := by gcongr; exact le_max_left _ _
      _ = C' * (p : ℝ) ^ (-η) * d := by ring
  have hηK : A ≤ η * K₀ := by
    have h1 : A / η ≤ ⌈A / η⌉₊ := Nat.le_ceil _
    have h2 : (⌈A / η⌉₊ : ℝ) ≤ K₀ := by simp [K₀]
    rw [div_le_iff₀ hη] at h1
    nlinarith
  have hpow : ((p : ℝ) ^ (-η)) ^ K₀ ≤ d ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (p : ℝ) ^ (-η * K₀) ≤ (p : ℝ) ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ d ^ (-A) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
          apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          exact Real.rpow_le_rpow (by linarith) hdp hA.le
  refine (prob_le_moment H (by omega) x c).trans ?_
  gcongr 1 / p + ?_
  have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) ≤ p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    exact_mod_cast Nat.sub_le p 1
  calc (1 / p) * ∑ t ∈ univ.erase (0 : ZMod p), muHat H t ^ K
      ≤ (1 / p) * ∑ t ∈ univ.erase (0 : ZMod p), (C' * (p : ℝ) ^ (-η)) ^ K₀ := by
        gcongr with t ht
        refine (muHat_pow_antitone H t hK).trans ?_
        exact pow_le_pow_left₀ (muHat_nonneg H t) (hcoef t ht) K₀
    _ ≤ (1 / p) * (p * (C' * (p : ℝ) ^ (-η)) ^ K₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = C' ^ K₀ * ((p : ℝ) ^ (-η)) ^ K₀ := by field_simp; ring
    _ ≤ C' ^ K₀ * d ^ (-A) := by gcongr

end Erdos10.E0
