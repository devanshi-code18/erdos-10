import E3.MSnatWeight

/-!
# Theorem 10.31 (MS♮), box-law clauses, from the pieces

`msnat_of_pieces : MSnatOfPieces`.
-/

namespace E3

namespace MS

open Finset Real

lemma Z1_bounds (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) (H : ℕ) (hH : Real.exp 8 ≤ H) :
    2 ≤ Z1 c' H ∧ Z1 c' H ≤ (H : ℝ) ^ (1 / 4 : ℝ) := by
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hH
  have hL8 : 8 ≤ Real.log H := by rw [← Real.exp_le_exp, Real.exp_log hHpos]; exact hH
  have hL1 : 1 ≤ Real.log H := by linarith
  have hLc : 1 ≤ Real.log H ^ c' := Real.one_le_rpow hL1 hc'.le
  constructor
  · unfold Z1
    have := Real.add_one_le_exp (Real.log H ^ c')
    linarith
  · unfold Z1
    rw [Real.rpow_def_of_pos hHpos]
    apply Real.exp_le_exp.2
    have h1 : Real.log H ^ c' ≤ Real.log H ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hc'3.le
    have h2 : Real.log H ^ (1 / 3 : ℝ) ≤ Real.log H * (1 / 4) := by
      have h3 : (8 : ℝ) ^ (2 / 3 : ℝ) ≤ Real.log H ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hL8 (by norm_num)
      have h4 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have h5 : Real.log H = Real.log H ^ (1 / 3 : ℝ) * Real.log H ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h6 : 0 ≤ Real.log H ^ (1 / 3 : ℝ) := by positivity
      rw [h4] at h3
      nlinarith
    linarith

lemma NJ_pos (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime) : 0 < NJ J :=
  Finset.prod_pos (fun p hp => by exact_mod_cast (hJ p hp).pos)

lemma NJ_le (J : Finset ℕ) (r : ℕ) (A₁ : ℝ) (H : ℕ) (hA : 1 ≤ A₁ * H) (hJr : J.card ≤ r)
    (hJ : ∀ p ∈ J, (p : ℝ) ≤ A₁ * H) (hJ0 : ∀ p ∈ J, 0 ≤ (p : ℝ)) : NJ J ≤ (A₁ * H) ^ r := by
  unfold NJ
  calc ∏ p ∈ J, (p : ℝ) ≤ ∏ _p ∈ J, (A₁ * H) := Finset.prod_le_prod₀ hJ0 hJ
    _ = (A₁ * H) ^ J.card := Finset.prod_const _
    _ ≤ (A₁ * H) ^ r := pow_le_pow_right₀ hA hJr

end MS

end E3

namespace E3

namespace MS

open Finset Real

lemma lcmOrd_singleton (q : ℕ) : lcmOrd {q} = ord2 q := by
  unfold lcmOrd; rw [Finset.lcm_singleton, normalize_eq]

lemma pS_singleton (q : ℕ) : pS {q} = 1 / (q : ℝ) := by unfold pS; rw [Finset.prod_singleton]

lemma pS_nonneg (S : Finset ℕ) : 0 ≤ pS S := Finset.prod_nonneg (fun q _ => by positivity)

/-- Combining (5) and transport: the termwise estimate for an independent prefix. -/
lemma ind_term (box cplx U0p p s X D Zi Cc Ce e₀ : ℝ) (hp : 0 ≤ p) (hs : 0 ≤ s) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hZ : 0 ≤ Zi) (hCc : 0 ≤ Cc) (hCe : 0 ≤ Ce)
    (h1 : |cplx - U0p| ≤ Cc * p * (s * D + Zi)) (h2 : |box - cplx| ≤ Ce * p * (X + s * D + Zi) + e₀) :
    |box - U0p| ≤ (Cc + Ce) * (X + D + Zi) * (p * (1 + s)) + e₀ := by
  have f1 := mul_nonneg hp hX
  have f2 := mul_nonneg hp hD
  have f3 := mul_nonneg hp hZ
  have f4 := mul_nonneg (mul_nonneg hp hs) hX
  have f5 := mul_nonneg (mul_nonneg hp hs) hZ
  have h3 : |box - U0p| ≤ |box - cplx| + |cplx - U0p| := by
    have := abs_sub_le box cplx U0p; linarith
  have h4 : Ce * p * (X + s * D + Zi) ≤ Ce * ((X + D + Zi) * (p * (1 + s))) := by
    have : p * (X + s * D + Zi) ≤ (X + D + Zi) * (p * (1 + s)) := by nlinarith [f1, f2, f3, f4, f5]
    calc Ce * p * (X + s * D + Zi) = Ce * (p * (X + s * D + Zi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hCe
  have h5 : Cc * p * (s * D + Zi) ≤ Cc * ((X + D + Zi) * (p * (1 + s))) := by
    have : p * (s * D + Zi) ≤ (X + D + Zi) * (p * (1 + s)) := by nlinarith [f1, f2, f3, f4, f5]
    calc Cc * p * (s * D + Zi) = Cc * (p * (s * D + Zi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hCc
  have e : (Cc + Ce) * (X + D + Zi) * (p * (1 + s)) = Cc * ((X + D + Zi) * (p * (1 + s))) + Ce * ((X + D + Zi) * (p * (1 + s))) := by ring
  linarith

lemma ind_term_mixed (d N p s X D Zi Ce e₀ : ℝ) (hN : 0 < N) (hp : 0 ≤ p) (hs : 0 ≤ s) (hX : 0 ≤ X)
    (hD : 0 ≤ D) (hZ : 0 ≤ Zi) (hCe : 0 ≤ Ce) (Cc : ℝ) (hCc : 0 ≤ Cc)
    (h : |d| ≤ (Ce * p * (X + s * D + Zi) + e₀) / N) :
    |d| ≤ ((Cc + Ce) * (X + D + Zi) * (p * (1 + s)) + e₀) / N := by
  have f1 := mul_nonneg hp hX
  have f2 := mul_nonneg hp hD
  have f3 := mul_nonneg hp hZ
  have f4 := mul_nonneg (mul_nonneg hp hs) hX
  have f5 := mul_nonneg (mul_nonneg hp hs) hZ
  refine le_trans h (div_le_div_of_nonneg_right ?_ hN.le)
  have : p * (X + s * D + Zi) ≤ (X + D + Zi) * (p * (1 + s)) := by nlinarith [f1, f2, f3, f4, f5]
  have h2 : Ce * p * (X + s * D + Zi) ≤ Ce * ((X + D + Zi) * (p * (1 + s))) := by
    calc Ce * p * (X + s * D + Zi) = Ce * (p * (X + s * D + Zi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hCe
  have h3 : 0 ≤ Cc * ((X + D + Zi) * (p * (1 + s))) := by positivity
  nlinarith

end MS

end E3
