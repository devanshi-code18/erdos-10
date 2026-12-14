import E6.SignedSeed
import E6.SignedDiagonal
import E6.SignedSingularAverage
import E6.SignedPrimePNT
import E6.SignedPrimeWindow
import E6.SignedParseval
import E6.PRWindowTuples

/-!
# From the trimmed length `bitLength X` to the exact length `Lx 10 X` (prime window, `k = 10`)

`prWindow_length_transfer`: if `∫ |S|²|z|^{20} ≤ (A+ε)X` at the trimmed length, then the exact
prime-only representation count `Σ_{n ∈ targets X} R'(n)² ≤ (A+ε) X N²`, `N = (Lx 10 X)^{10}`.

* `B X` = odd primes in `(X/2, 2X]`; on the targets the exact count is the coefficient of
  `S_B G_{Lx}^{10}` and the trimmed one that of `S_B G_{bL}^{10}` = `S_W G_{bL}^{10}`.
* Coefficient Parseval for the difference `S_B (z_f^{10} − z_s^{10})`, with
  `‖z_f − z_s‖ ≤ δ = 2(Lx − bL)/Lx`, `δ² log X ≤ 64`, and `‖u^{10} − v^{10}‖ ≤ 10‖u − v‖ max(‖u‖, ‖v‖)`.
* `∫|S_B|² ≪ X log X` (Chebyshev) and `∫|S_B z_s|² ≪ X` (`B ⊆ W(X) ∪ W(X/2)`, `onePower_total` at both
  scales, `bitLength X − bitLength (X/2) ≤ 1`).
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Topology Classical

noncomputable section

namespace PRW

/-! ### Dyadic sums -/

lemma dyadic_sub_le {L L' : ℕ} (hLL : L' ≤ L) (hL : 0 < L) (α : ℝ) :
    ‖dyadic L α - dyadic L' α‖ ≤ 2 * ((L : ℝ) - L') / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rcases Nat.eq_zero_or_pos L' with h0 | hpos
  · subst h0
    have : dyadic 0 α = 0 := by simp [dyadic]
    rw [this, sub_zero]
    refine (norm_dyadic_le L α).trans ?_
    rw [Nat.cast_zero, sub_zero, le_div_iff₀ hLr]; linarith
  · have hL'r : (0 : ℝ) < L' := by exact_mod_cast hpos
    set e : ℕ → ℂ := fun i => phase ((2 ^ (i + 1) : ℕ) * α) with he
    have hen : ∀ i, ‖e i‖ = 1 := fun i => by
      simp only [he, phase]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 ^ (i + 1) : ℕ) : ℝ) * α : ℝ) =
        ((2 * Real.pi * (((2 ^ (i + 1) : ℕ) : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsplit : ∑ i ∈ range L, e i = ∑ i ∈ range L', e i + ∑ i ∈ Ico L' L, e i :=
      (Finset.sum_range_add_sum_Ico e hLL).symm
    have hdL : dyadic L α = (∑ i ∈ range L, e i) / (L : ℂ) := rfl
    have hdL' : dyadic L' α = (∑ i ∈ range L', e i) / (L' : ℂ) := rfl
    have hn1 : ‖∑ i ∈ range L', e i‖ ≤ L' := by
      refine (norm_sum_le _ _).trans ?_
      simp [hen]
    have hn2 : ‖∑ i ∈ Ico L' L, e i‖ ≤ (L : ℝ) - L' := by
      refine (norm_sum_le _ _).trans ?_
      simp only [hen, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hLL]
    have e1 : dyadic L α - dyadic L' α =
        ((1 / (L : ℂ)) - 1 / (L' : ℂ)) * ∑ i ∈ range L', e i + (1 / (L : ℂ)) * ∑ i ∈ Ico L' L, e i := by
      rw [hdL, hdL', hsplit]; ring
    rw [e1]
    have hc1 : ‖(1 / (L : ℂ)) - 1 / (L' : ℂ)‖ = 1 / (L' : ℝ) - 1 / L := by
      have : (1 / (L : ℂ)) - 1 / (L' : ℂ) = (((1 / (L : ℝ)) - 1 / L' : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos, neg_sub]
      have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
      rw [sub_nonpos]; exact one_div_le_one_div_of_le hL'r this
    have hc2 : ‖(1 / (L : ℂ))‖ = 1 / (L : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    calc ‖((1 / (L : ℂ)) - 1 / (L' : ℂ)) * ∑ i ∈ range L', e i + (1 / (L : ℂ)) * ∑ i ∈ Ico L' L, e i‖
        ≤ ‖(1 / (L : ℂ)) - 1 / (L' : ℂ)‖ * ‖∑ i ∈ range L', e i‖ +
            ‖(1 / (L : ℂ))‖ * ‖∑ i ∈ Ico L' L, e i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (1 / (L' : ℝ) - 1 / L) * L' + 1 / (L : ℝ) * ((L : ℝ) - L') := by
          rw [hc1, hc2]
          have h0 : 0 ≤ 1 / (L' : ℝ) - 1 / L := by
            have : (L' : ℝ) ≤ L := by exact_mod_cast hLL
            rw [sub_nonneg]; exact one_div_le_one_div_of_le hL'r this
          gcongr
      _ = 2 * ((L : ℝ) - L') / L := by field_simp; ring

/-- `‖u^{10} − v^{10}‖ ≤ 10 ‖u − v‖ max(‖u‖, ‖v‖)` on the unit disk -/
lemma norm_pow10_sub_le (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u ^ 10 - v ^ 10‖ ≤ 10 * ‖u - v‖ * max ‖u‖ ‖v‖ := by
  have h := (Commute.all u v).geom_sum₂_mul 10
  rw [← h, norm_mul, mul_comm]
  set m := max ‖u‖ ‖v‖ with hm
  have hm0 : 0 ≤ m := le_trans (norm_nonneg u) (le_max_left _ _)
  have hm1 : m ≤ 1 := max_le hu hv
  have hsum : ‖∑ i ∈ range 10, u ^ i * v ^ (10 - 1 - i)‖ ≤ 10 * m := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ range 10, ‖u ^ i * v ^ (10 - 1 - i)‖ ≤ m := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow]
      have h1 : ‖u‖ ^ i ≤ m ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) i
      have h2 : ‖v‖ ^ (10 - 1 - i) ≤ m ^ (10 - 1 - i) := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      have h3 : m ^ i * m ^ (10 - 1 - i) = m ^ 9 := by rw [← pow_add]; congr 1; omega
      have h4 : m ^ 9 ≤ m := by
        calc m ^ 9 = m * m ^ 8 := by ring
          _ ≤ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hm0 hm1) hm0
          _ = m := mul_one m
      calc ‖u‖ ^ i * ‖v‖ ^ (10 - 1 - i) ≤ m ^ i * m ^ (10 - 1 - i) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ m := by rw [h3]; exact h4
    calc ∑ i ∈ range 10, ‖u ^ i * v ^ (10 - 1 - i)‖ ≤ ∑ i ∈ range 10, m := Finset.sum_le_sum hterm
      _ = 10 * m := by simp
  calc ‖u - v‖ * ‖∑ i ∈ range 10, u ^ i * v ^ (10 - 1 - i)‖ ≤ ‖u - v‖ * (10 * m) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 10 * ‖u - v‖ * m := by ring

/-- the pointwise perturbation bound -/
lemma pow10_sq_le (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {δ : ℝ} (hδ : ‖u - v‖ ≤ δ) :
    ‖u ^ 10 - v ^ 10‖ ^ 2 ≤ 200 * δ ^ 2 * (‖v‖ ^ 2 + δ ^ 2) := by
  have h := norm_pow10_sub_le u v hu hv
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hmax : max ‖u‖ ‖v‖ ≤ ‖v‖ + δ := by
    apply max_le _ (by linarith)
    have := norm_sub_norm_le u v
    linarith
  have h2 : ‖u ^ 10 - v ^ 10‖ ≤ 10 * δ * (‖v‖ + δ) := by
    refine h.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hδ (by norm_num)) hmax (le_max_of_le_left (norm_nonneg _))
      (by positivity)
  have h3 : 0 ≤ ‖u ^ 10 - v ^ 10‖ := norm_nonneg _
  calc ‖u ^ 10 - v ^ 10‖ ^ 2 ≤ (10 * δ * (‖v‖ + δ)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = 100 * δ ^ 2 * (‖v‖ + δ) ^ 2 := by ring
    _ ≤ 100 * δ ^ 2 * (2 * (‖v‖ ^ 2 + δ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (‖v‖ - δ)]
    _ = 200 * δ ^ 2 * (‖v‖ ^ 2 + δ ^ 2) := by ring

/-! ### Lengths -/

lemma bitLength_half_le {X : ℝ} (hX : 4 ≤ X) : bitLength (X / 2) ≤ bitLength X := by
  unfold bitLength
  apply Nat.floor_le_floor
  have hl : Real.logb 2 (X / 2) = Real.logb 2 X - 1 := by
    rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have h2 : 2 ≤ Real.logb 2 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  rw [hl]
  have : Real.sqrt (Real.logb 2 X) - 1 ≤ Real.sqrt (Real.logb 2 X - 1) := by
    have h0 : 0 ≤ Real.logb 2 X - 1 := by linarith
    rcases le_or_gt (Real.sqrt (Real.logb 2 X) - 1) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt h.le h0]
      have hs := Real.sq_sqrt (show 0 ≤ Real.logb 2 X by linarith)
      have hs1 : 1 ≤ Real.sqrt (Real.logb 2 X) := by
        rw [Real.one_le_sqrt]; linarith
      nlinarith
  linarith

lemma bitLength_le_half_succ {X : ℝ} (hX : 4 ≤ X) : bitLength X ≤ bitLength (X / 2) + 1 := by
  unfold bitLength
  have hl : Real.logb 2 (X / 2) = Real.logb 2 X - 1 := by
    rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have h2 : 2 ≤ Real.logb 2 X := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  rw [hl]
  have hmono : Real.sqrt (Real.logb 2 X - 1) ≤ Real.sqrt (Real.logb 2 X) := Real.sqrt_le_sqrt (by linarith)
  have hge : Real.logb 2 X - Real.sqrt (Real.logb 2 X) - 1 ≤
      Real.logb 2 X - 1 - Real.sqrt (Real.logb 2 X - 1) := by linarith
  have hpos : 0 ≤ Real.logb 2 X - 1 - Real.sqrt (Real.logb 2 X - 1) := by
    have h0 : 0 ≤ Real.logb 2 X - 1 := by linarith
    have : Real.sqrt (Real.logb 2 X - 1) ≤ Real.logb 2 X - 1 := by
      rw [Real.sqrt_le_left h0]; nlinarith
    linarith
  have h3 := Nat.floor_le_floor (R := ℝ) hge
  have h4 : ⌊Real.logb 2 X - Real.sqrt (Real.logb 2 X) - 1⌋₊ + 1 =
      ⌊Real.logb 2 X - Real.sqrt (Real.logb 2 X)⌋₊ ∨
      ⌊Real.logb 2 X - Real.sqrt (Real.logb 2 X)⌋₊ = 0 := by
    rcases le_or_gt 1 (Real.logb 2 X - Real.sqrt (Real.logb 2 X)) with h | h
    · left
      rw [show Real.logb 2 X - Real.sqrt (Real.logb 2 X) - 1 =
        (Real.logb 2 X - Real.sqrt (Real.logb 2 X)) - 1 by ring, Nat.floor_sub_one]
      have : 1 ≤ ⌊Real.logb 2 X - Real.sqrt (Real.logb 2 X)⌋₊ := Nat.le_floor (by simpa using h)
      omega
    · right
      exact Nat.floor_eq_zero.2 h
  omega

/-! ### Coefficients and Parseval -/

/-- `Σ_{a ∈ [L]^{10}} Σ_{p ∈ A} [p + s(a) = n] log p` -/
def cf (A : Finset ℕ) (L : ℕ) (n : ℕ) : ℝ :=
  ∑ a : Fin 10 → Fin L, ∑ p ∈ A, if p + sa a = n then Real.log (p : ℝ) else 0

lemma coeff_fam (A : Finset ℕ) (L : ℕ) (c : ℝ) (n : ℕ) :
    coeff (A ×ˢ (univ : Finset (Fin 10 → Fin L))) (fun i => c * Real.log (i.1 : ℝ))
      (fun i => i.1 + sa i.2) n = c * cf A L n := by
  unfold coeff cf
  rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma spec_fam (A : Finset ℕ) (L : ℕ) (c : ℝ) (α : ℝ) :
    ∑ i ∈ A ×ˢ (univ : Finset (Fin 10 → Fin L)), ((c * Real.log (i.1 : ℝ) : ℝ) : ℂ) *
        phase (((i.1 + sa i.2 : ℕ) : ℝ) * α) =
      (c : ℂ) * primeSpectrum A α * ∑ a : Fin 10 → Fin L, phase ((sa a : ℝ) * α) := by
  unfold primeSpectrum
  rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [phase_eq_ex]
  rw [Nat.cast_add, add_mul, ex_add]
  push_cast; ring

lemma spec_fam_dyadic (A : Finset ℕ) {L : ℕ} (hL : 0 < L) (α : ℝ) :
    ∑ i ∈ A ×ˢ (univ : Finset (Fin 10 → Fin L)), ((1 / (L : ℝ) ^ 10 * Real.log (i.1 : ℝ) : ℝ) : ℂ) *
        phase (((i.1 + sa i.2 : ℕ) : ℝ) * α) = primeSpectrum A α * dyadic L α ^ 10 := by
  rw [spec_fam, dyadic_pow]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  simp only [mul_comm α]

lemma cont_PS (A : Finset ℕ) : Continuous (primeSpectrum A) := by
  unfold primeSpectrum
  simp only [phase_eq_ex]
  exact continuous_finsetSum _ (fun p _ => continuous_const.mul (Erdos10.Uncond.continuous_ex _))

/-- **Parseval at one length.** -/
lemma parseval_one (A : Finset ℕ) {L : ℕ} (hL : 0 < L) (T : Finset ℕ) :
    ∑ n ∈ T, (cf A L n / (L : ℝ) ^ 10) ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ (2 * 10) := by
  have h := coeff_parseval_le (A ×ˢ (univ : Finset (Fin 10 → Fin L)))
    (fun i => 1 / (L : ℝ) ^ 10 * Real.log (i.1 : ℝ)) (fun i => i.1 + sa i.2) T
  simp only [coeff_fam, spec_fam_dyadic A hL] at h
  rw [Erdos10.Uncond.intervalIntegral_eq_Icc] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun n _ => ?_; ring
  · congr 1; funext α; rw [norm_mul, mul_pow, norm_pow, ← pow_mul]

/-- **Parseval for the difference of two lengths.** -/
lemma parseval_diff (A : Finset ℕ) {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L') (T : Finset ℕ) :
    ∑ n ∈ T, (cf A L n / (L : ℝ) ^ 10 - cf A L' n / (L' : ℝ) ^ 10) ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ 10 - dyadic L' α ^ 10‖ ^ 2 := by
  set I₁ := A ×ˢ (univ : Finset (Fin 10 → Fin L))
  set I₂ := A ×ˢ (univ : Finset (Fin 10 → Fin L'))
  set w : (ℕ × (Fin 10 → Fin L)) ⊕ (ℕ × (Fin 10 → Fin L')) → ℝ :=
    Sum.elim (fun i => 1 / (L : ℝ) ^ 10 * Real.log (i.1 : ℝ))
      (fun i => (-(1 / (L' : ℝ) ^ 10)) * Real.log (i.1 : ℝ))
  set ν : (ℕ × (Fin 10 → Fin L)) ⊕ (ℕ × (Fin 10 → Fin L')) → ℕ :=
    Sum.elim (fun i => i.1 + sa i.2) (fun i => i.1 + sa i.2)
  have h := coeff_parseval_le (I₁.disjSum I₂) w ν T
  have hc : ∀ n, coeff (I₁.disjSum I₂) w ν n = cf A L n / (L : ℝ) ^ 10 - cf A L' n / (L' : ℝ) ^ 10 := by
    intro n
    have e : coeff (I₁.disjSum I₂) w ν n = coeff I₁ (fun i => 1 / (L : ℝ) ^ 10 * Real.log (i.1 : ℝ))
        (fun i => i.1 + sa i.2) n + coeff I₂ (fun i => (-(1 / (L' : ℝ) ^ 10)) * Real.log (i.1 : ℝ))
        (fun i => i.1 + sa i.2) n := by
      unfold coeff; rw [Finset.sum_disjSum]; rfl
    rw [e, coeff_fam, coeff_fam]; ring
  have hs : ∀ α, ∑ i ∈ I₁.disjSum I₂, (w i : ℂ) * phase ((ν i : ℝ) * α) =
      primeSpectrum A α * (dyadic L α ^ 10 - dyadic L' α ^ 10) := by
    intro α
    rw [Finset.sum_disjSum]
    have e2 : ∑ i ∈ I₂, (w (Sum.inr i) : ℂ) * phase ((ν (Sum.inr i) : ℝ) * α) =
        -(primeSpectrum A α * dyadic L' α ^ 10) := by
      have := spec_fam A L' (-(1 / (L' : ℝ) ^ 10)) α
      simp only [w, ν, Sum.elim_inr]
      rw [this, dyadic_pow]
      have hL'' : (L' : ℂ) ≠ 0 := by exact_mod_cast hL'.ne'
      push_cast; field_simp
      simp only [mul_comm α]
    have e1 : ∑ i ∈ I₁, (w (Sum.inl i) : ℂ) * phase ((ν (Sum.inl i) : ℝ) * α) =
        primeSpectrum A α * dyadic L α ^ 10 := by
      simp only [w, ν, Sum.elim_inl]
      exact spec_fam_dyadic A hL α
    rw [e1, e2]; ring
  simp only [hc, hs] at h
  rw [Erdos10.Uncond.intervalIntegral_eq_Icc] at h
  refine h.trans (le_of_eq ?_)
  congr 1; funext α; rw [norm_mul, mul_pow]

/-! ### Identification of the coefficients -/

lemma cf_eq_of (A : Finset ℕ) (L n : ℕ)
    (h : ∀ a : Fin 10 → Fin L, sa a ≤ n ∧ ((n - sa a) ∈ A ↔ (n - sa a).Prime)) :
    cf A L n = ∑ a : Fin 10 → Fin L, if (n - sa a).Prime then Real.log ((n - sa a : ℕ) : ℝ) else 0 := by
  unfold cf
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hle, hiff⟩ := h a
  have e : ∀ p ∈ A, (if p + sa a = n then Real.log (p : ℝ) else 0) =
      (if p = n - sa a then Real.log (p : ℝ) else 0) := by
    intro p _
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases hm : n - sa a ∈ A
  · rw [if_pos hm, if_pos (hiff.1 hm)]
  · rw [if_neg hm, if_neg (fun hp => hm (hiff.2 hp))]

/-- odd primes in `(X/2, 2X]` -/
def Bset (X : ℝ) : Finset ℕ := (allPrimes ⌊2 * X⌋₊).filter (fun p => Odd p ∧ X / 2 < (p : ℝ))

lemma mem_Bset {X : ℝ} (hX : 0 ≤ X) {p : ℕ} : p ∈ Bset X ↔ p.Prime ∧ Odd p ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ 2 * X := by
  unfold Bset allPrimes
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [Nat.lt_succ_iff, Nat.le_floor_iff (by linarith)]
  tauto

lemma mem_W {X : ℝ} (hX : 0 ≤ X) {p : ℕ} : p ∈ inputPrimes .window X ↔
    p.Prime ∧ Odd p ∧ X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 2 * X := by
  rw [inputPrimes_window]
  unfold allPrimes
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [Nat.lt_succ_iff, Nat.le_floor_iff (by linarith)]
  tauto

lemma sub_odd {n s : ℕ} (hn : Odd n) (hs : Even s) (hle : s ≤ n) : Odd (n - s) := by
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨m, rfl⟩ := hn
  exact ⟨m - k, by omega⟩

/-- the exact count is the `B`-coefficient at the exact length -/
lemma RPsum_eq_cf {X : ℝ} (hX : 40 ≤ X) {n : ℕ} (hn : n ∈ targets X) :
    RPsum (tupleShifts 10 X) n = cf (Bset X) (Lx 10 X) n := by
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨hn1, hn2, hno⟩ := (mem_prWindow_targets hX0).1 hn
  rw [RPsum_tupleShifts_eq, cf_eq_of]
  intro a
  have hs := tupleShift_le_quarter (k := 10) (by norm_num) (by norm_num; linarith) a
  have hle : sa a ≤ n := by
    have : (sa a : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨hle, ⟨fun h => ((mem_Bset hX0).1 h).1, fun hp => (mem_Bset hX0).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
  · rw [Nat.cast_sub hle]; linarith
  · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
    linarith

lemma sa_le_short (L : ℕ) (a : Fin 10 → Fin L) : (sa a : ℝ) ≤ 10 * ((2 ^ L : ℕ) : ℝ) := by
  have := sa_le a
  exact_mod_cast this

/-- the trimmed counts on the targets agree for `B` and for the window primes -/
lemma cf_B_eq_W {X : ℝ} (hX : 0 ≤ X) (hsmall : 10 * ((2 ^ bitLength X : ℕ) : ℝ) ≤ X / 2)
    {n : ℕ} (hn : n ∈ targets X) :
    cf (Bset X) (bitLength X) n = cf (inputPrimes .window X) (bitLength X) n := by
  obtain ⟨hn1, hn2, hno⟩ := (mem_prWindow_targets hX).1 hn
  have hcond : ∀ a : Fin 10 → Fin (bitLength X), sa a ≤ n ∧ (n : ℝ) - sa a > X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) := by
    intro a
    have hs := sa_le_short (bitLength X) a
    have hle : sa a ≤ n := by
      have : (sa a : ℝ) ≤ n := by linarith
      exact_mod_cast this
    exact ⟨hle, by linarith⟩
  rw [cf_eq_of, cf_eq_of]
  · intro a
    obtain ⟨hle, hgt⟩ := hcond a
    refine ⟨hle, ⟨fun h => ((mem_W hX).1 h).1, fun hp => (mem_W hX).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
    · rw [Nat.cast_sub hle]; linarith
    · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
      linarith
  · intro a
    obtain ⟨hle, hgt⟩ := hcond a
    refine ⟨hle, ⟨fun h => ((mem_Bset hX).1 h).1, fun hp => (mem_Bset hX).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
    · rw [Nat.cast_sub hle]; linarith
    · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
      linarith

/-! ### Integrals -/

lemma integral_PS_sq (A : Finset ℕ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 = ∑ p ∈ A, Real.log (p : ℝ) ^ 2 := by
  have h := Erdos10.Uncond.parseval A (fun p => Real.log (p : ℝ)) (fun p => (p : ℤ))
  rw [Erdos10.Uncond.intervalIntegral_eq_Icc] at h
  have e : ∀ α, primeSpectrum A α = ∑ p ∈ A, ((Real.log (p : ℝ) : ℝ) : ℂ) * ex (((p : ℤ) : ℝ) * α) := by
    intro α; unfold primeSpectrum; simp [phase_eq_ex]
  simp only [e]
  rw [h]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [sq]
  · intro q _ hq
    rw [if_neg]; exact fun h => hq (by exact_mod_cast h.symm)

lemma sum_log_sq_le {A : Finset ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hA : A ⊆ allPrimes ⌊Y⌋₊) :
    ∑ p ∈ A, Real.log (p : ℝ) ^ 2 ≤ 2 * Y * Real.log Y := by
  have hmem : ∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ Y := by
    intro p hp
    have := hA hp
    unfold allPrimes at this
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by linarith)] at this
    exact ⟨this.2, this.1⟩
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h1 : ∑ p ∈ A, Real.log (p : ℝ) ^ 2 ≤ Real.log Y * ∑ p ∈ A, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hmem p hp).1.pos
    have hl : Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log hp0 (hmem p hp).2
    have hl0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    rw [sq]; exact mul_le_mul_of_nonneg_right hl hl0
  have h2 : ∑ p ∈ A, Real.log (p : ℝ) ≤ Chebyshev.theta Y := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc]
      have := hA hp
      unfold allPrimes at this
      rw [Finset.mem_filter, Finset.mem_range] at this
      exact ⟨⟨(hmem p hp).1.pos, Nat.lt_succ_iff.1 this.1⟩, (hmem p hp).1⟩
    · intro p _ _; exact Real.log_natCast_nonneg p
  have h3 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ Y by linarith)
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  calc ∑ p ∈ A, Real.log (p : ℝ) ^ 2 ≤ Real.log Y * ∑ p ∈ A, Real.log (p : ℝ) := h1
    _ ≤ Real.log Y * (2 * Y) := by
        apply mul_le_mul_of_nonneg_left _ hlogY
        nlinarith
    _ = 2 * Y * Real.log Y := by ring

lemma integrable_cont {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Set.Icc (0 : ℝ) 1) :=
  hf.integrableOn_Icc

lemma cont_SZ (A : Finset ℕ) (L : ℕ) :
    Continuous fun α => ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2 :=
  ((cont_PS A).norm.pow 2).mul ((cont_dyadic L).norm.pow 2)

lemma wPair_mono {A A' : Finset ℕ} (h : A ⊆ A') (k : ℕ) : wPair A k ≤ wPair A' k := by
  unfold wPair
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.product_subset_product h h)
  · intro pp _ _; exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma integral_mono_set {A A' : Finset ℕ} (h : A ⊆ A') (L : ℕ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A' α‖ ^ 2 * ‖dyadic L α‖ ^ 2 := by
  rw [integral_one_power, integral_one_power]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg h
    intro p _ _; exact sq_nonneg _
  · apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    exact wPair_mono h _

lemma integral_union_le (A A' : Finset ℕ) (L : ℕ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (A ∪ A') α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2) +
        2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A' α‖ ^ 2 * ‖dyadic L α‖ ^ 2) := by
  have hu : A ∪ A' = A ∪ (A' \ A) := (Finset.union_sdiff_self_eq_union).symm
  have hd : Disjoint A (A' \ A) := Finset.disjoint_sdiff
  have hsum : ∀ α, primeSpectrum (A ∪ A') α = primeSpectrum A α + primeSpectrum (A' \ A) α := by
    intro α; unfold primeSpectrum; rw [hu, Finset.sum_union hd]
  have hpt : ∀ α, ‖primeSpectrum (A ∪ A') α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2) +
        2 * (‖primeSpectrum (A' \ A) α‖ ^ 2 * ‖dyadic L α‖ ^ 2) := by
    intro α
    rw [hsum]
    have h1 : ‖primeSpectrum A α + primeSpectrum (A' \ A) α‖ ^ 2 ≤
        2 * ‖primeSpectrum A α‖ ^ 2 + 2 * ‖primeSpectrum (A' \ A) α‖ ^ 2 := by
      have := norm_add_le (primeSpectrum A α) (primeSpectrum (A' \ A) α)
      nlinarith [norm_nonneg (primeSpectrum A α + primeSpectrum (A' \ A) α),
        sq_nonneg (‖primeSpectrum A α‖ - ‖primeSpectrum (A' \ A) α‖)]
    have h2 : 0 ≤ ‖dyadic L α‖ ^ 2 := sq_nonneg _
    nlinarith
  have i1 : IntegrableOn (fun α => 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    integrable_cont (continuous_const.mul (cont_SZ A L))
  have i2 : IntegrableOn (fun α => 2 * (‖primeSpectrum (A' \ A) α‖ ^ 2 * ‖dyadic L α‖ ^ 2))
      (Set.Icc (0 : ℝ) 1) := integrable_cont (continuous_const.mul (cont_SZ (A' \ A) L))
  have hI : ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (A ∪ A') α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, (2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2) +
        2 * (‖primeSpectrum (A' \ A) α‖ ^ 2 * ‖dyadic L α‖ ^ 2)) :=
    setIntegral_mono (integrable_cont (cont_SZ _ _)) (i1.add i2) hpt
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hI
  have hm := integral_mono_set (Finset.sdiff_subset (s := A') (t := A)) L
  exact hI.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) _)

lemma integral_switch (A : Finset ℕ) (L L' : ℕ) {δ : ℝ}
    (hδ : ∀ α, ‖dyadic L α - dyadic L' α‖ ≤ δ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        2 * δ ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2) := by
  have hpt : ∀ α, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) + 2 * δ ^ 2 * ‖primeSpectrum A α‖ ^ 2 := by
    intro α
    have h1 : ‖dyadic L α‖ ≤ ‖dyadic L' α‖ + δ := by
      have := norm_sub_norm_le (dyadic L α) (dyadic L' α); linarith [hδ α]
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ α)
    have h2 : ‖dyadic L α‖ ^ 2 ≤ 2 * ‖dyadic L' α‖ ^ 2 + 2 * δ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖dyadic L' α‖ - δ)]
    have h3 : 0 ≤ ‖primeSpectrum A α‖ ^ 2 := sq_nonneg _
    nlinarith
  have hc1 := cont_SZ A L'
  have hc2 : Continuous fun α => ‖primeSpectrum A α‖ ^ 2 := (cont_PS A).norm.pow 2
  have i1 : IntegrableOn (fun α => 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    integrable_cont (continuous_const.mul hc1)
  have i2 : IntegrableOn (fun α => 2 * δ ^ 2 * ‖primeSpectrum A α‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    integrable_cont (continuous_const.mul hc2)
  have hI : ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, (2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        2 * δ ^ 2 * ‖primeSpectrum A α‖ ^ 2) :=
    setIntegral_mono (integrable_cont (cont_SZ A L)) (i1.add i2) hpt
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hI
  exact hI

lemma integral_diff_le (A : Finset ℕ) (L L' : ℕ) {δ : ℝ}
    (hδ : ∀ α, ‖dyadic L α - dyadic L' α‖ ≤ δ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ 10 - dyadic L' α ^ 10‖ ^ 2 ≤
      200 * δ ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        200 * δ ^ 4 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2) := by
  have hpt : ∀ α, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ 10 - dyadic L' α ^ 10‖ ^ 2 ≤
      200 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) + 200 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2 := by
    intro α
    have h := pow10_sq_le (dyadic L α) (dyadic L' α) (norm_dyadic_le _ _) (norm_dyadic_le _ _) (hδ α)
    have h3 : 0 ≤ ‖primeSpectrum A α‖ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left h h3
    nlinarith
  have hc0 : Continuous fun α => ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ 10 - dyadic L' α ^ 10‖ ^ 2 :=
    ((cont_PS A).norm.pow 2).mul ((((cont_dyadic L).pow 10).sub ((cont_dyadic L').pow 10)).norm.pow 2)
  have hc1 := cont_SZ A L'
  have hc2 : Continuous fun α => ‖primeSpectrum A α‖ ^ 2 := (cont_PS A).norm.pow 2
  have i1 : IntegrableOn (fun α => 200 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2))
      (Set.Icc (0 : ℝ) 1) := integrable_cont (continuous_const.mul hc1)
  have i2 : IntegrableOn (fun α => 200 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    integrable_cont (continuous_const.mul hc2)
  have hI : ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ 10 - dyadic L' α ^ 10‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, (200 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        200 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2) :=
    setIntegral_mono (integrable_cont hc0) (i1.add i2) hpt
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hI
  exact hI

/-! ### Length facts -/

lemma Lx_bounds {X : ℝ} (hX : 0 < X) (hℓ : 7 ≤ Real.logb 2 X) :
    Real.logb 2 X - 7 ≤ (Lx 10 X : ℝ) ∧ (Lx 10 X : ℝ) ≤ Real.logb 2 X - 5 := by
  have h40a : 5 < Real.logb 2 40 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have h40b : Real.logb 2 40 < 6 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have e : Real.logb 2 (X / (4 * ((10 : ℕ) : ℝ))) = Real.logb 2 X - Real.logb 2 40 := by
    rw [Real.logb_div hX.ne' (by norm_num)]; norm_num
  unfold Lx
  rw [e]
  have h0 : 0 ≤ Real.logb 2 X - Real.logb 2 40 := by linarith
  constructor
  · have := Nat.lt_floor_add_one (Real.logb 2 X - Real.logb 2 40); linarith
  · have := Nat.floor_le h0; linarith

/-- `δ = 2 (Lx − bL)/Lx` -/
def dl (X : ℝ) : ℝ := 2 * ((Lx 10 X : ℝ) - bitLength X) / Lx 10 X

set_option maxHeartbeats 1600000 in
lemma facts {X : ℝ} (hX : 0 < X) (hℓ : 100 ≤ Real.logb 2 X) :
    0 < bitLength X ∧ bitLength X ≤ Lx 10 X ∧ 0 < Lx 10 X ∧ Real.logb 2 X / 2 ≤ (bitLength X : ℝ) ∧
      dl X ^ 2 ≤ 16 / Real.logb 2 X ∧ 10 * ((2 ^ bitLength X : ℕ) : ℝ) ≤ X / 2 := by
  set ℓ := Real.logb 2 X with hℓdef
  have hs10 : 10 ≤ Real.sqrt ℓ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hss : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
  have hsl : 10 * Real.sqrt ℓ ≤ ℓ := by nlinarith
  have hb1 := bitLength_gt X
  have hb2 := bitLength_le X (by rw [← hℓdef]; linarith)
  rw [← hℓdef] at hb1 hb2
  obtain ⟨hL1, hL2⟩ := Lx_bounds hX (by linarith)
  rw [← hℓdef] at hL1 hL2
  have hbpos : (0 : ℝ) < bitLength X := by linarith
  have hbLx : (bitLength X : ℝ) ≤ Lx 10 X := by linarith
  have hLxpos : (0 : ℝ) < Lx 10 X := by linarith
  refine ⟨by exact_mod_cast hbpos, by exact_mod_cast hbLx, by exact_mod_cast hLxpos, by linarith, ?_, ?_⟩
  · have hdiff : (Lx 10 X : ℝ) - bitLength X ≤ Real.sqrt ℓ := by linarith
    have hdiff0 : 0 ≤ (Lx 10 X : ℝ) - bitLength X := by linarith
    have hLxh : ℓ / 2 ≤ (Lx 10 X : ℝ) := by linarith
    have hd0 : 0 ≤ dl X := by unfold dl; positivity
    have hd1 : dl X ≤ 4 * Real.sqrt ℓ / ℓ := by
      unfold dl
      rw [div_le_div_iff₀ hLxpos (by linarith)]
      have h1 : 2 * ((Lx 10 X : ℝ) - bitLength X) * ℓ ≤ 2 * Real.sqrt ℓ * ℓ := by
        have := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ ℓ by linarith); nlinarith
      have h2 : 2 * Real.sqrt ℓ * ℓ ≤ 4 * Real.sqrt ℓ * (Lx 10 X : ℝ) := by nlinarith
      linarith
    calc dl X ^ 2 ≤ (4 * Real.sqrt ℓ / ℓ) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
      _ = 16 * (Real.sqrt ℓ * Real.sqrt ℓ) / (ℓ * ℓ) := by ring
      _ = 16 / ℓ := by rw [hss]; field_simp
  · have e1 : ((2 ^ bitLength X : ℕ) : ℝ) = (2 : ℝ) ^ ((bitLength X : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; ring
    have e2 : (2 : ℝ) ^ ((bitLength X : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ - Real.sqrt ℓ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hb2
    have e3 : (2 : ℝ) ^ (ℓ - Real.sqrt ℓ) = X / (2 : ℝ) ^ Real.sqrt ℓ := by
      rw [Real.rpow_sub (by norm_num), hℓdef, Real.rpow_logb (by norm_num) (by norm_num) hX]
    have e4 : (2 : ℝ) ^ (10 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt ℓ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs10
    have e5 : (1024 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt ℓ := by
      have : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
      linarith
    have e6 : X / (2 : ℝ) ^ Real.sqrt ℓ ≤ X / 1024 := div_le_div_of_nonneg_left hX.le (by norm_num) e5
    rw [e1]
    linarith

lemma eventually_big (M : ℝ) : ∀ᶠ X : ℝ in atTop, 0 < X ∧ M ≤ Real.logb 2 X := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).eventually_ge_atTop M] with X h1 h2
  exact ⟨h1, h2⟩

lemma B_sub {X : ℝ} (hX : 0 < X) : Bset X ⊆ inputPrimes .window X ∪ inputPrimes .window (X / 2) := by
  intro p hp
  obtain ⟨hpr, hodd, h1, h2⟩ := (mem_Bset hX.le).1 hp
  rw [Finset.mem_union]
  by_cases hc : X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) < (p : ℝ)
  · left; exact (mem_W hX.le).2 ⟨hpr, hodd, hc, h2⟩
  · right
    push_neg at hc
    have h0 : (0 : ℝ) ≤ 10 * ((2 ^ bitLength (X / 2) : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 10 * ((2 ^ bitLength X : ℕ) : ℝ) := by positivity
    refine (mem_W (by linarith)).2 ⟨hpr, hodd, by linarith, by linarith⟩

lemma W_sub (X : ℝ) : inputPrimes .window (X / 2) ⊆ allPrimes ⌊X⌋₊ := by
  have h := inputPrime_subset .window (X / 2)
  simp only at h
  rwa [show 2 * (X / 2) = X by ring] at h

lemma Bset_sub (X : ℝ) : Bset X ⊆ allPrimes ⌊2 * X⌋₊ := Finset.filter_subset _ _

lemma sq_mix (x y η : ℝ) (hη : 0 < η) : x ^ 2 ≤ (1 + η) * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 := by
  have h : 2 * y * (x - y) ≤ η * y ^ 2 + (x - y) ^ 2 / η := by
    rw [← sub_nonneg]
    have : η * y ^ 2 + (x - y) ^ 2 / η - 2 * y * (x - y) = (η * y - (x - y)) ^ 2 / η := by
      field_simp; ring
    rw [this]; positivity
  have e : (1 + 1 / η) * (x - y) ^ 2 = (x - y) ^ 2 + (x - y) ^ 2 / η := by field_simp
  nlinarith

end PRW

open PRW in
set_option maxHeartbeats 3200000 in
/-- **Prime-only transfer from the trimmed length `bitLength X` to the exact length `Lx 10 X`.** -/
theorem prWindow_length_transfer {A : ℝ} (hA : 0 ≤ A) (hAdd : DyadicGRH.SignedAdditiveGRH)
    (hS : SelbergWindowInput)
    (hshort : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (∫ α in unitInterval, monomialDensity .window X 10 α) ≤ (A + ε) * X) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ targets X, RPsum (tupleShifts 10 X) n ^ 2) ≤
        (A + ε) * X * ((tupleShifts 10 X).length : ℝ) ^ 2 := by
  intro ε hε
  have hPNT := primeNumber_of_primeAdditive (primeAdditiveEstimate_of_grh .prefix hAdd)
  have hdiag := normalized_diagonal .window (log_diagonal_of_pnt .window hPNT)
  have hone := onePower_total .window singularAverageConstant singularAverageConstant_nonneg
    eventually_bitLength_pos (pair_bound_window hS) singularAverageInput_exact hdiag
  set K0 := pairFactor .window * singularAverageConstant + Real.log 2 + 1 with hK0
  have hK0pos : 0 ≤ K0 := by
    have := singularAverageConstant_nonneg
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hK0]; norm_num [pairFactor]; positivity
  have hone1 := hone 1 one_pos
  have hhalf : Tendsto (fun X : ℝ => X / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hone2 := hhalf.eventually hone1
  set η := min 1 (ε / (4 * (A + ε + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (4 * (A + ε + 1)) := min_le_right _ _
  set K1 := 4 * K0 + 1 with hK1
  set η' := ε * η / 8 with hη'def
  have hη'0 : 0 < η' := by positivity
  set M : ℝ := max 1000 ((3200 * K1 + 409600) / η') with hM
  filter_upwards [hshort (ε / 4) (by positivity), hone1, hone2, eventually_big M] with X hsh h1 h2 hbig
  obtain ⟨hX0, hℓM⟩ := hbig
  set ℓ := Real.logb 2 X with hℓdef
  have hℓ1000 : 1000 ≤ ℓ := le_trans (le_max_left _ _) hℓM
  have hℓK : (3200 * K1 + 409600) / η' ≤ ℓ := le_trans (le_max_right _ _) hℓM
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨hbpos, hbLx, hLxpos, hbhalf, hdl, hsmall⟩ := facts hX0 (by linarith)
  set Ls := bitLength X with hLs
  set Lf := Lx 10 X with hLf
  set Ls2 := bitLength (X / 2) with hLs2
  have hX4 : 4 ≤ X := by
    by_contra hlt; push_neg at hlt
    have : ℓ ≤ Real.logb 2 4 := Real.logb_le_logb_of_le (by norm_num) hX0 hlt.le
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hX40 : 40 ≤ X := by
    by_contra hlt; push_neg at hlt
    have : ℓ ≤ Real.logb 2 40 := Real.logb_le_logb_of_le (by norm_num) hX0 hlt.le
    have h40 : Real.logb 2 40 < 6 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
    linarith
  have hLs2le : Ls2 ≤ Ls := bitLength_half_le hX4
  have hLs2ge : Ls ≤ Ls2 + 1 := bitLength_le_half_succ hX4
  have hLsr : (0 : ℝ) < Ls := by exact_mod_cast hbpos
  -- logs
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogX : Real.log X = ℓ * Real.log 2 := by
    rw [hℓdef, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlogX1 : Real.log X ≤ ℓ := by
    rw [hlogX]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog2X : Real.log (2 * X) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hX0.ne']; linarith
  -- the B-energy with the trimmed `z`
  have hIW : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2) ≤
      K0 * X := h1
  have hIW2 : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2 *
      ‖dyadic Ls2 α‖ ^ 2) ≤ K0 * (X / 2) := h2
  have hsw : ∀ α, ‖dyadic Ls α - dyadic Ls2 α‖ ≤ 2 / (Ls : ℝ) := by
    intro α
    refine (dyadic_sub_le hLs2le hbpos α).trans ?_
    rw [div_le_div_iff_of_pos_right hLsr]
    have : (Ls : ℝ) ≤ Ls2 + 1 := by exact_mod_cast hLs2ge
    linarith
  have hSW2 : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2) ≤
      2 * X * Real.log X := by
    rw [integral_PS_sq]; exact sum_log_sq_le (by linarith) (W_sub X)
  have hIB : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2) ≤ K1 * X := by
    have a1 := integral_mono_set (B_sub hX0) Ls
    have a2 := integral_union_le (inputPrimes .window X) (inputPrimes .window (X / 2)) Ls
    have a3 := integral_switch (inputPrimes .window (X / 2)) Ls Ls2 hsw
    have a4 : 32 * Real.log X ≤ (Ls : ℝ) ^ 2 := by nlinarith
    have a5 : 2 * (2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X)) ≤ X := by
      have e : 2 * (2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X)) = 32 * Real.log X * X / (Ls : ℝ) ^ 2 := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    have a6 : 2 * (2 / (Ls : ℝ)) ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1,
        ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2) ≤ 2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hSW2 (by positivity)
    rw [hK1]; nlinarith
  -- the perturbation integral
  have hdy : ∀ α, ‖dyadic Lf α - dyadic Ls α‖ ≤ dl X := fun α => dyadic_sub_le hbLx hLxpos α
  have hSB : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2) ≤ 8 * X * ℓ := by
    rw [integral_PS_sq]
    refine (sum_log_sq_le (by linarith) (Bset_sub X)).trans ?_
    nlinarith
  have hD : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 *
      ‖dyadic Lf α ^ 10 - dyadic Ls α ^ 10‖ ^ 2) ≤ η' * X := by
    refine (integral_diff_le (Bset X) Lf Ls hdy).trans ?_
    have hd2 : 0 ≤ dl X ^ 2 := sq_nonneg _
    have hd4 : dl X ^ 4 ≤ (16 / ℓ) ^ 2 := by
      rw [show dl X ^ 4 = (dl X ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ hd2 hdl 2
    have hIB0 : 0 ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun α _ => by positivity)
    have hSB0 : 0 ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun α _ => by positivity)
    have t1 : 200 * dl X ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2) ≤
        200 * (16 / ℓ) * (K1 * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdl (by norm_num)) hIB (hIB0) (by positivity)
    have t2 : 200 * dl X ^ 4 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2) ≤
        200 * (16 / ℓ) ^ 2 * (8 * X * ℓ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd4 (by norm_num)) hSB hSB0 (by positivity)
    have t3 : 200 * (16 / ℓ) * (K1 * X) + 200 * (16 / ℓ) ^ 2 * (8 * X * ℓ) =
        (3200 * K1 + 409600) / ℓ * X := by field_simp; ring
    have t4 : (3200 * K1 + 409600) / ℓ ≤ η' := by
      rw [div_le_iff₀ hℓ0]; rw [div_le_iff₀ hη'0] at hℓK; linarith
    have t5 : (3200 * K1 + 409600) / ℓ * X ≤ η' * X := mul_le_mul_of_nonneg_right t4 hX0.le
    linarith
  -- coefficients
  have hT1 : ∑ n ∈ targets X, (cf (Bset X) Lf n / (Lf : ℝ) ^ 10 - cf (Bset X) Ls n / (Ls : ℝ) ^ 10) ^ 2 ≤
      η' * X := (parseval_diff (Bset X) hLxpos hbpos (targets X)).trans hD
  have hT2 : ∑ n ∈ targets X, (cf (Bset X) Ls n / (Ls : ℝ) ^ 10) ^ 2 ≤ (A + ε / 4) * X := by
    have e : ∀ n ∈ targets X, (cf (Bset X) Ls n / (Ls : ℝ) ^ 10) ^ 2 =
        (cf (inputPrimes .window X) Ls n / (Ls : ℝ) ^ 10) ^ 2 := by
      intro n hn; rw [cf_B_eq_W hX0.le hsmall hn]
    rw [Finset.sum_congr rfl e]
    exact (parseval_one (inputPrimes .window X) hbpos (targets X)).trans hsh
  have hmix : ∑ n ∈ targets X, (cf (Bset X) Lf n / (Lf : ℝ) ^ 10) ^ 2 ≤
      (1 + η) * ∑ n ∈ targets X, (cf (Bset X) Ls n / (Ls : ℝ) ^ 10) ^ 2 +
        (1 + 1 / η) * ∑ n ∈ targets X,
          (cf (Bset X) Lf n / (Lf : ℝ) ^ 10 - cf (Bset X) Ls n / (Ls : ℝ) ^ 10) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => sq_mix _ _ η hη0
  have hnum : (1 + η) * ((A + ε / 4) * X) + (1 + 1 / η) * (η' * X) ≤ (A + ε) * X := by
    have c1 : η * (A + ε / 4) ≤ ε / 4 := by
      have hpos : 0 < A + ε + 1 := by linarith
      have e : ε / (4 * (A + ε + 1)) * (A + ε + 1) = ε / 4 := by field_simp
      calc η * (A + ε / 4) ≤ η * (A + ε + 1) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
        _ ≤ ε / (4 * (A + ε + 1)) * (A + ε + 1) := mul_le_mul_of_nonneg_right hη2 hpos.le
        _ = ε / 4 := e
    have c2 : (1 + 1 / η) * η' ≤ ε / 4 := by
      have e : (1 + 1 / η) * η' = ε * η / 8 + ε / 8 := by rw [hη'def]; field_simp
      rw [e]; nlinarith
    have : (1 + η) * (A + ε / 4) + (1 + 1 / η) * η' ≤ A + ε := by nlinarith
    nlinarith
  have hfinal : ∑ n ∈ targets X, (cf (Bset X) Lf n / (Lf : ℝ) ^ 10) ^ 2 ≤ (A + ε) * X := by
    have := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 1 + η by linarith)
    have := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 1 + 1 / η by positivity)
    linarith
  -- back to the exact count
  have hLfr : (0 : ℝ) < Lf := by exact_mod_cast hLxpos
  have hRP : ∀ n ∈ targets X, RPsum (tupleShifts 10 X) n ^ 2 =
      (Lf : ℝ) ^ 20 * (cf (Bset X) Lf n / (Lf : ℝ) ^ 10) ^ 2 := by
    intro n hn
    rw [RPsum_eq_cf hX40 hn, ← hLf]
    field_simp
  rw [Finset.sum_congr rfl hRP, ← Finset.mul_sum, tupleShifts_length]
  push_cast
  rw [← pow_mul]
  calc (Lf : ℝ) ^ 20 * ∑ n ∈ targets X, (cf (Bset X) Lf n / (Lf : ℝ) ^ 10) ^ 2 ≤
      (Lf : ℝ) ^ 20 * ((A + ε) * X) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = (A + ε) * X * (Lf : ℝ) ^ (10 * 2) := by ring

end

end Erdos10.Explicit.Signed
