import E6.Variance

/-!
# The variance identity for an arbitrary exponent box `[0, T)^K` (no period condition)

`E_r D = 1` and `E_r D² - 1 = Σ_{e | P, e > 1} c_e Σ_{supp ξ = e} |ψ_{e,T}(ξ)|^{2K}` with
`ψ_{e,T}(ξ) = T^{-1} Σ_{j<T} e(ξ 2^j / e)`. With `T` a period of `2` mod `P`, `ψ_{e,T} = φ_e`
(Theorem 8.11). Used for the box law `a ∈ [0, H)^K` of Corollary 8.13.
-/

open Finset
open scoped Classical

namespace Erdos10.Variance

/-- `ψ_{e,T}(ξ) = T^{-1} Σ_{j<T} e(ξ 2^j / e)`. -/
noncomputable def phiT (e T : ℕ) (ξ : ZMod e) : ℂ := (T : ℂ)⁻¹ * ∑ j ∈ range T, ee e (ξ * 2 ^ j)

lemma inner_avgT {e : ℕ} [NeZero e] (K T : ℕ) (hT : 0 < T) (ξ : ZMod e) :
    (((T : ℂ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
      ee e (ξ * (shift e a - shift e a')) = ((‖phiT e T ξ‖ ^ (2 * K) : ℝ) : ℂ) := by
  simp only [ee_mul_sub]
  rw [← Finset.sum_mul_sum, ← map_sum, sum_ee_shift]
  set z := ∑ j ∈ range T, ee e (ξ * 2 ^ j)
  have : ((T : ℂ) ^ K)⁻¹ ^ 2 * (z ^ K * (starRingEnd ℂ) (z ^ K)) =
      ((T : ℂ)⁻¹ * z) ^ K * (starRingEnd ℂ) (((T : ℂ)⁻¹ * z) ^ K) := by
    rw [map_pow, map_pow, map_mul, map_inv₀, Complex.conj_natCast]; ring
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  push_cast; rw [phiT]; ring

lemma term_oneT (K T : ℕ) (hT : 0 < T) :
    cc 1 * ∑ m ∈ (range 1).filter (fun m => Nat.Coprime m 1), ‖phiT 1 T (m : ZMod 1)‖ ^ (2 * K) = 1 := by
  have : phiT 1 T 0 = 1 := by
    rw [phiT]
    have h0 : ∀ j, ee 1 ((0 : ZMod 1) * 2 ^ j) = 1 := by intro j; simp [ee]
    simp only [h0, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  simp [cc, this]

lemma phiT_eq_phi {e : ℕ} [NeZero e] (T : ℕ) (hT : 0 < T) (h2 : (2 : ZMod e) ^ T = 1) (ξ : ZMod e) :
    phiT e T ξ = phi e ξ := avg_eq_phi T hT h2 ξ

section Box

variable (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)]

/-- **Variance identity for the box law** (exponents uniform in `[0, T)^K`, any `T > 0`). -/
theorem box_variance (hodd : ∀ q ∈ Q, q ≠ 2) (K T : ℕ) (hT : 0 < T) :
    ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r = 1 ∧
    ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 - 1 =
      ∑ e ∈ (PP Q).divisors.filter (1 < ·),
        cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e T (m : ZMod e)‖ ^ (2 * K) := by
  have hV := VV_pos Q hodd
  have hP : (0 : ℝ) < PP Q := by exact_mod_cast Nat.pos_of_ne_zero (PP_ne_zero Q)
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  constructor
  · -- `E D = 1`
    have hcount : ∀ a : Fin K → Fin T,
        ((univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card : ℝ) =
          (PP Q : ℝ) * VV Q := by
      intro a
      have h1 : (univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card =
          (univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a) ∧
            IsUnit (r - shift (PP Q) a)).card := by simp
      rw [h1, card_shifted_pair, sub_self, count_pair]
      simp only [ZMod.cast_zero, if_true, PP, VV]
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (hQ.out q hq).ne_zero
      field_simp
    have hsum : ∑ r : ZMod (PP Q), Dens Q K T r =
        (VV Q)⁻¹ * (((T : ℝ) ^ K)⁻¹ * ∑ a : Fin K → Fin T,
          ((univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card : ℝ)) := by
      simp only [Dens, ← Finset.mul_sum, card_filter_eq_sum]
      congr 2
      rw [Finset.sum_comm]
    rw [hsum]
    simp only [hcount, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    exact div_self (by rw [← Nat.cast_prod]; exact hP.ne')
  · -- the variance identity, first as a complex identity over all divisors
    have key : ((((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 : ℝ) : ℂ) =
        ∑ e ∈ (PP Q).divisors, (cc e : ℂ) *
          ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            ((‖phiT e T (m : ZMod e)‖ ^ (2 * K) : ℝ) : ℂ) := by
      have hreal : ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 =
          (((T : ℝ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
            ((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹) ^ 2 *
              ((univ.filter fun r : ZMod (PP Q) =>
                IsUnit r ∧ IsUnit (r + (shift (PP Q) a - shift (PP Q) a'))).card : ℝ) := by
        simp only [Dens, mul_pow, ← Finset.mul_sum, sum_sq_count]
        ring
      rw [hreal, Complex.ofReal_mul]
      simp only [Complex.ofReal_sum]
      simp only [pair_identity Q hodd]
      have hcomm : ∀ (F : (Fin K → Fin T) → (Fin K → Fin T) → ℕ → ℕ → ℂ),
          ∑ a, ∑ a', ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            F a a' e m =
          ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            ∑ a, ∑ a', F a a' e m := by
        intro F
        calc _ = ∑ a, ∑ e ∈ (PP Q).divisors, ∑ a', ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
              F a a' e m := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ a, ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ∑ a',
              F a a' e m :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))
          _ = ∑ e ∈ (PP Q).divisors, ∑ a, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ∑ a',
              F a a' e m := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
      simp only [sumUnits, Finset.mul_sum]
      rw [hcomm]
      refine Finset.sum_congr rfl (fun e he => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      haveI : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
      have hed : e ∣ PP Q := Nat.dvd_of_mem_divisors he
      rw [← inner_avgT K T hT (m : ZMod e)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
      rw [ZMod.cast_sub hed, shift_cast hed, shift_cast hed]
      push_cast
      ring
    have key' : ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 =
        ∑ e ∈ (PP Q).divisors, cc e *
          ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e T (m : ZMod e)‖ ^ (2 * K) := by
      apply Complex.ofReal_injective
      rw [key]; push_cast; rfl
    rw [key', ← Finset.sum_filter_add_sum_filter_not _ (fun e => 1 < e)]
    have h1 : (PP Q).divisors.filter (fun e => ¬ 1 < e) = {1} := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, mem_singleton, not_lt]
      constructor
      · rintro ⟨⟨hd, hne⟩, hle⟩
        have : 0 < e := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hne)
        omega
      · rintro rfl; exact ⟨⟨one_dvd _, PP_ne_zero Q⟩, le_rfl⟩
    rw [h1, sum_singleton, term_oneT K T hT]
    ring

end Box

end Erdos10.Variance
