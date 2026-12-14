import E7.MaskC5

/-!
# E7 / masked primes (c), part 6: the `η_k` lower bound from the `M₂` test

Every `n ∈ M₂` (odd, in the shrunk interval, within `r − k − 2` of a centre) is an exception, and so are all its
neighbours `n − 2^a + 2^b` with `a ≠ b < e − 6` (`|I| = 2^e`), which stay in `I` and within `r − k` of the same
centre. Hence the numerator of `η_k` is `≥ (e−6)(e−7)|M₂|`, while `|E_k| ≤ x`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

variable (k : ℕ)

lemma sum_offdiag (K : ℕ) (c : ℝ) :
    ∑ a ∈ range K, ∑ b ∈ range K, (if a = b then (0 : ℝ) else c) = K * (K - 1) * c := by
  have e : ∀ a ∈ range K, ∑ b ∈ range K, (if a = b then (0 : ℝ) else c) = (K - 1) * c := by
    intro a ha
    have : ∀ b, (if a = b then (0 : ℝ) else c) = c - (if a = b then c else 0) := by
      intro b; split_ifs <;> ring
    simp_rw [this]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq, if_pos ha]; ring
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]; ring

open Classical in
/-- **the `η_k` bound**, given the `M₂` test -/
theorem eta_bound (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (x : ℕ)
    (hj : j1 k ≤ jX k x) (hN : Nm (mX k x) ≤ x) (hnext : x < Nm (mX k x) * 2 ^ (k + 3))
    (hr : k + 2 < rm (mX k x)) (hL : k + 3 ≤ Lm (mX k x)) (hlog : 40 * (2 * k + 11) ≤ Nat.log 2 x)
    (hE2 : cM2 k w * x ≤ (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2))
    (htest : ω ∉ testC2 k w x) :
    1 / 5 * w / 2 ^ (3 * k + 7) * Real.exp (-(14 * ((k : ℝ) + 2))) ≤ etak (Eset (Psurv ω) k x) x := by
  set E := Eset (Psurv ω) k x
  set L := Nat.log 2 x
  set S₂ := (Tp k x).filter (fun n => innerR (mX k x) (rm (mX k x) - k - 2) (ω (mX k x)) n)
  set E₂ := ((Tp k x).card : ℝ) * pIn w (mX k x) (rm (mX k x) - k - 2)
  have hc := cM2_pos k w hw0
  -- the test
  unfold testC2 at htest
  simp only [Set.mem_setOf_eq, not_le] at htest
  have hG : (9 / 10 : ℝ) * E₂ ≤ S₂.card := by
    have h := (abs_lt.mp htest).1
    have e : GT (mX k x) (rm (mX k x) - k - 2) (Tp k x) (ω (mX k x)) = (S₂.card : ℝ) := rfl
    rw [e] at h; simp only [E₂] at h ⊢; linarith
  have hxr : (0 : ℝ) < x := by
    have : 0 < x := lt_of_lt_of_le (by unfold Nm; positivity) hN
    exact_mod_cast this
  have hE₂ : 0 < E₂ := lt_of_lt_of_le (by positivity) hE2
  -- the numbers
  have hLmj : (k + 3) * jX k x ≤ Lm (mX k x) := Lm_ge k (jX k x)
  have hj' : 128 * (k + 1) ≤ jX k x := hj
  have hLbig : k + 10 ≤ Lm (mX k x) := by nlinarith
  obtain ⟨Lv, hLv⟩ : ∃ Lv, Lm (mX k x) = Lv := ⟨_, rfl⟩
  rw [hLv] at hLbig hL
  have hNv : Nm (mX k x) = 2 ^ Lv := by unfold Nm; rw [hLv]
  have hP : Nm (mX k x) / 2 ^ (k + 2) = 2 ^ (Lv - (k + 2)) := by rw [hNv, Nat.pow_div (by omega) (by norm_num)]
  have hIc : (Itop (mX k x)).card = 2 ^ (Lv - (k + 2)) := by rw [card_Itop]; exact hP
  set K := Lv - (k + 2) - 6 with hKdef
  have hdl : dl k x = 2 ^ K := by
    unfold dl; rw [hP, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.pow_div (by omega) (by norm_num)]
  have hAend : Aend k x = 2 ^ Lv - 2 ^ (Lv - (k + 2)) := by unfold Aend; rw [hNv, ← hP, hNv]
  have hPD : 2 ^ (Lv - (k + 2)) = 64 * 2 ^ K := by
    rw [show Lv - (k + 2) = K + 6 by omega, pow_add]; ring
  have hPN : 2 ^ (Lv - (k + 2)) ≤ 2 ^ Lv := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx0 : 0 < x := lt_of_lt_of_le (by rw [hNv]; positivity) hN
  have hLm : Lv ≤ L := by
    simp only [L]; rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; rw [← hNv]; exact hN
  have hLe : L ≤ Lv + k + 2 := by
    have : L < Lv + (k + 3) := by
      simp only [L]
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_add, ← hNv]; exact hnext
    omega
  have hKL : K ≤ L + 1 := by omega
  have hK1 : 1 ≤ K := by omega
  -- membership in `E`
  have hsub : Mset ω k x ⊆ E := Mset_sub_Eset ω k x hk (by unfold j1 at hj; omega) hN
    (le_trans (by omega : k ≤ k + 2) hr.le) (by rw [hLv]; exact hL)
  have hρ : rm (mX k x) - k - 2 + 2 = rm (mX k x) - k := by omega
  have hmemM : ∀ n ∈ S₂, ∀ a b : ℕ, a < K → b < K →
      n ∈ E ∧ 2 ^ a ≤ n ∧ n - 2 ^ a + 2 ^ b ∈ E := by
    intro n hn a b ha hb
    rw [mem_filter] at hn
    obtain ⟨hnT, c, hc1, hcB⟩ := hn
    unfold Tp at hnT; rw [mem_filter, mem_Ico, hAend, hdl, hNv] at hnT
    obtain ⟨⟨hn1, hn2⟩, _⟩ := hnT
    have hpa : 2 ^ a < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) ha
    have hpb : 2 ^ b < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hb
    have hLa : a < Lm (mX k x) := by rw [hLv]; omega
    have hLb : b < Lm (mX k x) := by rw [hLv]; omega
    have hbnd : 2 ^ a ≤ n ∧ 2 ^ Lv - 2 ^ (Lv - (k + 2)) ≤ n ∧ n < 2 ^ Lv ∧
        2 ^ Lv - 2 ^ (Lv - (k + 2)) ≤ n - 2 ^ a + 2 ^ b ∧ n - 2 ^ a + 2 ^ b < 2 ^ Lv := by
      generalize 2 ^ a = A2 at *
      generalize 2 ^ b = B2 at *
      generalize 2 ^ K = D at *
      generalize 2 ^ (Lv - (k + 2)) = P at *
      generalize 2 ^ Lv = Nn at *
      omega
    obtain ⟨h2a, hI1, hI2, hI3, hI4⟩ := hbnd
    refine ⟨hsub ?_, h2a, hsub ?_⟩
    · show n ∈ (Itop (mX k x)).filter (fun n => innerR (mX k x) (rm (mX k x) - k) (ω (mX k x)) n)
      rw [mem_filter, Itop_eq, mem_Ico, hAend, hNv]
      exact ⟨⟨hI1, hI2⟩, c, hc1, B_mono _ _ (by omega) hcB⟩
    · show n - 2 ^ a + 2 ^ b ∈ (Itop (mX k x)).filter (fun n => innerR (mX k x) (rm (mX k x) - k) (ω (mX k x)) n)
      rw [mem_filter, Itop_eq, mem_Ico, hAend, hNv]
      refine ⟨⟨hI3, hI4⟩, c, hc1, ?_⟩
      have hnb := neighbour (Nm (mX k x)) (Lm (mX k x)) (rm (mX k x) - k - 2) a b hLa hLb c (n : ZMod (Nm (mX k x))) hcB
      rw [hρ] at hnb
      have ecast : (((n - 2 ^ a + 2 ^ b : ℕ)) : ZMod (Nm (mX k x))) = (n : ZMod (Nm (mX k x))) - 2 ^ a + 2 ^ b := by
        rw [Nat.cast_add, Nat.cast_sub h2a]; push_cast; ring
      rw [ecast]; exact hnb
  -- numerator
  have hnn : ∀ a b, 0 ≤ (if a = b then (0 : ℝ) else (((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card : ℝ)) := by
    intro a b; split_ifs <;> positivity
  have hnum : (K : ℝ) * (K - 1) * S₂.card ≤
      ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
        (if a = b then 0 else (((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card : ℝ)) := by
    rw [← sum_offdiag K]
    calc ∑ a ∈ range K, ∑ b ∈ range K, (if a = b then (0 : ℝ) else S₂.card)
        ≤ ∑ a ∈ range K, ∑ b ∈ range K,
            (if a = b then 0 else (((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card : ℝ)) := by
          apply sum_le_sum; intro a ha; apply sum_le_sum; intro b hb
          rw [mem_range] at ha hb
          split_ifs with hab
          · exact le_rfl
          · have hle : S₂.card ≤ ((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card := by
              apply card_le_card_of_injOn (fun n => (n, n - 2 ^ a + 2 ^ b))
              · intro n hn
                rw [mem_coe] at hn
                obtain ⟨h1, h2, h3⟩ := hmemM n hn a b ha hb
                rw [mem_coe, mem_filter, mem_product]
                refine ⟨⟨h1, h3⟩, ?_⟩
                show (n : ℤ) - ((n - 2 ^ a + 2 ^ b : ℕ) : ℤ) = 2 ^ a - 2 ^ b
                have : ((n - 2 ^ a + 2 ^ b : ℕ) : ℤ) = (n : ℤ) - 2 ^ a + 2 ^ b := by
                  rw [Nat.cast_add, Nat.cast_sub h2]; push_cast; ring
                rw [this]; ring
              · intro n _ n' _ h; simpa using congrArg Prod.fst h
            exact_mod_cast hle
      _ ≤ ∑ a ∈ range (L + 1), ∑ b ∈ range K,
            (if a = b then 0 else (((E ×ˢ E).filter (fun nn => (nn.1 : ℤ) - nn.2 = 2 ^ a - 2 ^ b)).card : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hKL) (fun a _ _ => sum_nonneg (fun b _ => hnn a b))
      _ ≤ _ := by
          apply sum_le_sum; intro a _
          exact sum_le_sum_of_subset_of_nonneg (range_mono hKL) (fun b _ _ => hnn a b)
  -- denominator
  have hS₂pos : 0 < S₂.card := by
    have : (0 : ℝ) < S₂.card := lt_of_lt_of_le (by positivity) hG
    exact_mod_cast this
  have hEpos : 0 < E.card := by
    obtain ⟨n, hn⟩ := card_pos.mp hS₂pos
    exact card_pos.mpr ⟨n, (hmemM n hn 0 0 (by omega) (by omega)).1⟩
  have hEx : (E.card : ℝ) ≤ x := by
    have : E.card ≤ x := by
      calc E.card ≤ (Icc 2 x).card := card_filter_le _ _
        _ ≤ x := by simp
    exact_mod_cast this
  -- `K(K−1) ≥ 0.9 L²`
  have hKr : (K : ℝ) * (K - 1) ≥ 9 / 10 * (L : ℝ) ^ 2 := by
    have hnat : 39 * L ≤ 40 * (K - 1) := by omega
    have h1 : (39 : ℝ) * L ≤ 40 * ((K : ℝ) - 1) := by
      have : ((39 * L : ℕ) : ℝ) ≤ ((40 * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hK1] at this; push_cast at this; exact this
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      linarith
    nlinarith
  -- combine
  unfold etak
  have hEr : (0 : ℝ) < E.card := by exact_mod_cast hEpos
  have hLpos : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hnum
  have hcm : cM2 k w = (12 / 25) * (1 / 2 ^ (2 * k + 5)) * (4 / 5 * (w / 2 ^ (k + 1) * Real.exp (-(14 * ((k : ℝ) + 2))))) := by
    unfold cM2 muk; push_cast; ring
  have htarget : 1 / 5 * w / 2 ^ (3 * k + 7) * Real.exp (-(14 * ((k : ℝ) + 2))) ≤ 81 / 100 * cM2 k w := by
    rw [hcm]
    have e1 : (2 : ℝ) ^ (3 * k + 7) = 2 * (2 ^ (2 * k + 5) * 2 ^ (k + 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    rw [e1]
    have hpos : 0 < (2 : ℝ) ^ (2 * k + 5) * 2 ^ (k + 1) := by positivity
    have hE : 0 < Real.exp (-(14 * ((k : ℝ) + 2))) := Real.exp_pos _
    field_simp
    nlinarith [mul_pos (mul_pos hw0 hE) hpos]
  have hcx : 81 / 100 * cM2 k w * ((L : ℝ) ^ 2 * E.card) ≤ (K : ℝ) * (K - 1) * S₂.card := by
    have h1 : 81 / 100 * cM2 k w * ((L : ℝ) ^ 2 * E.card) ≤ 81 / 100 * cM2 k w * ((L : ℝ) ^ 2 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEx (by positivity)) (by positivity)
    have h2 : (81 / 100 * cM2 k w * x) * (L : ℝ) ^ 2 ≤ (9 / 10 * E₂) * (9 / 10 * (L : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (L : ℝ)]
    have h3 : (9 / 10 * E₂) * (9 / 10 * (L : ℝ) ^ 2) ≤ S₂.card * ((K : ℝ) * (K - 1)) :=
      mul_le_mul hG hKr (by positivity) (by positivity)
    nlinarith
  calc 1 / 5 * w / 2 ^ (3 * k + 7) * Real.exp (-(14 * ((k : ℝ) + 2))) * ((L : ℝ) ^ 2 * E.card)
      ≤ 81 / 100 * cM2 k w * ((L : ℝ) ^ 2 * E.card) := mul_le_mul_of_nonneg_right htarget (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := hcx

end E7.Mask
