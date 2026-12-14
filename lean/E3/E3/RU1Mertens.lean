import E3.RU1Sieve

/-!
# Theorem R, U1: Mertens-type bounds used with the sieve

From Mertens' second theorem (`E3.mertens2`, proved):
- `msum_Ico_le`: `∑_{w₁ ≤ p < w} 1/p ≤ log(log w/log w₁) + K/log w₁`;
- `mprod_inv_le`: `∏_{w₁ ≤ p < w} (1 − 1/p)^{-1} ≤ (log w/log w₁) exp(K/log w₁)`;
- `mprod_le`: `∏_{p < w} (1 − 1/p) ≤ K_V/log w`.
-/

namespace E3

namespace R

open Finset Real

/-- Primes in `[w₁, w)`. -/
noncomputable def primesIco (w₁ w : ℝ) : Finset ℕ :=
  (Finset.range (⌊w⌋₊ + 1)).filter (fun p => p.Prime ∧ w₁ ≤ (p : ℝ) ∧ (p : ℝ) < w)

lemma mem_primesIco {w₁ w : ℝ} {p : ℕ} (hw₁ : 0 ≤ w₁) :
    p ∈ primesIco w₁ w ↔ p.Prime ∧ w₁ ≤ (p : ℝ) ∧ (p : ℝ) < w := by
  unfold primesIco
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    have : p ≤ ⌊w⌋₊ := Nat.le_floor h3.le
    omega

lemma sum_union_le' (A B : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ A ∪ B, f p ≤ ∑ p ∈ A, f p + ∑ p ∈ B, f p := by
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ p ∈ A ∩ B, f p := Finset.sum_nonneg (fun p _ => hf p)
  linarith

/-- `S(x) = ∑_{p ≤ x} 1/p`. -/
noncomputable def Smert (x : ℝ) : ℝ := ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p

lemma neg_log_one_sub_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
  linarith

lemma exp_le_one_add (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) : Real.exp t ≤ 1 + t * Real.exp T := by
  have h := Real.add_one_le_exp (-t)
  have h2 : Real.exp t * (1 - t) ≤ 1 := by
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  have h3 : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 htT
  nlinarith [Real.exp_pos t]

section

variable (Bm Cm : ℝ)
  (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
include hM

lemma msum_Ico_le (w₁ w : ℝ) (hw₁ : 2 ≤ w₁) (hw : w₁ ≤ w) :
    ∑ p ∈ primesIco w₁ w, (1 : ℝ) / p ≤ Real.log (Real.log w / Real.log w₁) + (2 * |Cm| + 1) / Real.log w₁ := by
  have hl₁ : 0 < Real.log w₁ := Real.log_pos (by linarith)
  have hl : Real.log w₁ ≤ Real.log w := Real.log_le_log (by linarith) hw
  -- split: primes in (w₁, w] plus possibly w₁
  set A := (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime with hA
  set B := (Finset.range (⌊w₁⌋₊ + 1)).filter Nat.Prime with hB
  have hBA : B ⊆ A := by
    intro p hp; rw [hB, Finset.mem_filter, Finset.mem_range] at hp
    rw [hA, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := Nat.floor_le_floor hw; omega, hp.2⟩
  have hsub : primesIco w₁ w ⊆ (A \ B) ∪ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁) := by
    intro p hp
    rw [mem_primesIco (by linarith)] at hp
    rcases eq_or_lt_of_le hp.2.1 with h | h
    · apply Finset.mem_union_right
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have : p ≤ ⌊w₁⌋₊ := Nat.le_floor h.symm.le; omega, h.symm⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_sdiff, hA, hB, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨by have : p ≤ ⌊w⌋₊ := Nat.le_floor hp.2.2.le; omega, hp.1⟩, fun h2 => ?_⟩
      have : (p : ℝ) ≤ ⌊w₁⌋₊ := by exact_mod_cast (show p ≤ ⌊w₁⌋₊ by omega)
      linarith [Nat.floor_le (show 0 ≤ w₁ by linarith)]
  have hnn : ∀ p : ℕ, (0 : ℝ) ≤ 1 / p := fun p => by positivity
  have h1 : ∑ p ∈ primesIco w₁ w, (1 : ℝ) / p ≤ ∑ p ∈ (A \ B) ∪ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
  have h2 : ∑ p ∈ (A \ B) ∪ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / p
      ≤ ∑ p ∈ A \ B, (1 : ℝ) / p + ∑ p ∈ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / p :=
    sum_union_le' _ _ _ (fun p => hnn p)
  have h3 : ∑ p ∈ A \ B, (1 : ℝ) / p = Smert w - Smert w₁ := by
    rw [Finset.sum_sdiff_eq_sub hBA]; rfl
  have h4 : ∑ p ∈ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / p ≤ 1 / w₁ := by
    have hcard : ((Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact_mod_cast ha.2.trans hb.2.symm
    calc ∑ p ∈ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / p
        = ∑ p ∈ (Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁), (1 : ℝ) / w₁ :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2])
      _ = ((Finset.range (⌊w₁⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w₁)).card * (1 / w₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / w₁) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / w₁ := one_mul _
  have hMw := abs_le.1 (hM w (by linarith))
  have hMw₁ := abs_le.1 (hM w₁ hw₁)
  have hC1 : Cm / Real.log w ≤ |Cm| / Real.log w₁ := by
    calc Cm / Real.log w ≤ |Cm| / Real.log w := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |Cm| / Real.log w₁ := div_le_div_of_nonneg_left (abs_nonneg _) hl₁ hl
  have hC2 : Cm / Real.log w₁ ≤ |Cm| / Real.log w₁ := div_le_div_of_nonneg_right (le_abs_self _) hl₁.le
  have hlog : Real.log (Real.log w / Real.log w₁) = Real.log (Real.log w) - Real.log (Real.log w₁) :=
    Real.log_div (by linarith) hl₁.ne'
  have hw1 : 1 / w₁ ≤ 1 / Real.log w₁ := by
    apply one_div_le_one_div_of_le hl₁
    have := Real.log_le_sub_one_of_pos (show 0 < w₁ by linarith); linarith
  have e : (2 * |Cm| + 1) / Real.log w₁ = |Cm| / Real.log w₁ + |Cm| / Real.log w₁ + 1 / Real.log w₁ := by ring
  rw [hlog, e]
  linarith

lemma mprod_inv_le (w₁ w : ℝ) (hw₁ : 2 ≤ w₁) (hw : w₁ ≤ w) :
    ∏ p ∈ primesIco w₁ w, (1 - (1 : ℝ) / p)⁻¹
      ≤ (Real.log w / Real.log w₁) * Real.exp ((2 * |Cm| + 5) / Real.log w₁) := by
  have hl₁ : 0 < Real.log w₁ := Real.log_pos (by linarith)
  have hl : Real.log w₁ ≤ Real.log w := Real.log_le_log (by linarith) hw
  have hp2 : ∀ p ∈ primesIco w₁ w, (2 : ℝ) ≤ p := fun p hp =>
    by exact_mod_cast ((mem_primesIco (by linarith)).1 hp).1.two_le
  have hfac : ∀ p ∈ primesIco w₁ w, (1 - (1 : ℝ) / p)⁻¹ = Real.exp (-Real.log (1 - 1 / p)) := by
    intro p hp
    have : 0 < 1 - (1 : ℝ) / p := by
      have := hp2 p hp
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [Real.exp_neg, Real.exp_log this]
  rw [Finset.prod_congr rfl hfac, ← Real.exp_sum]
  have hsum : ∑ p ∈ primesIco w₁ w, -Real.log (1 - (1 : ℝ) / p)
      ≤ ∑ p ∈ primesIco w₁ w, ((1 : ℝ) / p + 2 * ((1 : ℝ) / p) ^ 2) :=
    Finset.sum_le_sum (fun p hp => neg_log_one_sub_le _ (by positivity)
      (by have := hp2 p hp; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsq : ∑ p ∈ primesIco w₁ w, ((1 : ℝ) / p) ^ 2 ≤ 2 / w₁ := by
    set N := ⌈w₁⌉₊ with hN
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) ≤ N := le_trans hw₁ (Nat.le_ceil _)
      exact_mod_cast this
    have hle : ∀ p ∈ primesIco w₁ w, N ≤ p := fun p hp =>
      Nat.ceil_le.2 ((mem_primesIco (by linarith)).1 hp).2.1
    have h1 : ∑ p ∈ primesIco w₁ w, ((1 : ℝ) / p) ^ 2
        ≤ ∑ p ∈ primesIco w₁ w, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      have := hp2 p hp
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    have h2 := E3.HU.sum_inv_mul_pred_le (primesIco w₁ w) N hN2 hle
    have h3 : 1 / ((N : ℝ) - 1) ≤ 2 / w₁ := by
      have hNw : w₁ ≤ N := Nat.le_ceil _
      have hNw' : (N : ℝ) < w₁ + 1 := Nat.ceil_lt_add_one (by linarith)
      have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  have hms := msum_Ico_le Bm Cm hM w₁ w hw₁ hw
  have hw1 : 1 / w₁ ≤ 1 / Real.log w₁ := by
    apply one_div_le_one_div_of_le hl₁
    have := Real.log_le_sub_one_of_pos (show 0 < w₁ by linarith); linarith
  have htot : ∑ p ∈ primesIco w₁ w, -Real.log (1 - (1 : ℝ) / p)
      ≤ Real.log (Real.log w / Real.log w₁) + (2 * |Cm| + 5) / Real.log w₁ := by
    have e : (2 * |Cm| + 5) / Real.log w₁ = (2 * |Cm| + 1) / Real.log w₁ + 4 * (1 / Real.log w₁) := by ring
    rw [e]
    have : 2 * (2 / w₁) ≤ 4 * (1 / Real.log w₁) := by
      have := hw1; rw [show 2 * (2 / w₁) = 4 * (1 / w₁) by ring]; linarith
    linarith
  calc Real.exp (∑ p ∈ primesIco w₁ w, -Real.log (1 - (1 : ℝ) / p))
      ≤ Real.exp (Real.log (Real.log w / Real.log w₁) + (2 * |Cm| + 5) / Real.log w₁) := Real.exp_le_exp.2 htot
    _ = (Real.log w / Real.log w₁) * Real.exp ((2 * |Cm| + 5) / Real.log w₁) := by
        rw [Real.exp_add, Real.exp_log (div_pos (by linarith) hl₁)]

lemma mprod_le (w : ℝ) (hw : 2 ≤ w) :
    ∏ p ∈ primesIco 0 w, (1 - (1 : ℝ) / p) ≤ Real.exp (-Bm + |Cm| / Real.log 2 + 1) / Real.log w := by
  have hl : 0 < Real.log w := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hp2 : ∀ p ∈ primesIco 0 w, (2 : ℝ) ≤ p := fun p hp =>
    by exact_mod_cast ((mem_primesIco le_rfl).1 hp).1.two_le
  have h1 : ∏ p ∈ primesIco 0 w, (1 - (1 : ℝ) / p) ≤ Real.exp (-∑ p ∈ primesIco 0 w, (1 : ℝ) / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp; have := hp2 p hp
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  -- ∑_{p < w} 1/p ≥ S(w) − 1/w
  have h2 : Smert w - 1 / w ≤ ∑ p ∈ primesIco 0 w, (1 : ℝ) / p := by
    unfold Smert
    have hsub : (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime ⊆
        primesIco 0 w ∪ (Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      have hpw : (p : ℝ) ≤ w := by
        have : (p : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast (show p ≤ ⌊w⌋₊ by omega)
        linarith [Nat.floor_le (show 0 ≤ w by linarith)]
      rcases eq_or_lt_of_le hpw with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hp.1, h⟩)
      · exact Finset.mem_union_left _ ((mem_primesIco le_rfl).2 ⟨hp.2, by positivity, h⟩)
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (by positivity : (0 : ℝ) ≤ 1 / p))
    have h4 := sum_union_le' (primesIco 0 w) ((Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w))
      (fun p => (1 : ℝ) / p) (fun p => by positivity)
    have h5 : ∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w), (1 : ℝ) / p ≤ 1 / w := by
      have hcard : ((Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact_mod_cast ha.2.trans hb.2.symm
      calc ∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w), (1 : ℝ) / p
          = ∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w), (1 : ℝ) / w :=
            Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2])
        _ = ((Finset.range (⌊w⌋₊ + 1)).filter (fun p : ℕ => (p : ℝ) = w)).card * (1 / w) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 / w) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 1 / w := one_mul _
    linarith
  have hMw := abs_le.1 (hM w hw)
  have hC : Cm / Real.log w ≤ |Cm| / Real.log 2 := by
    calc Cm / Real.log w ≤ |Cm| / Real.log w := div_le_div_of_nonneg_right (le_abs_self _) hl.le
      _ ≤ |Cm| / Real.log 2 := div_le_div_of_nonneg_left (abs_nonneg _) (Real.log_pos (by norm_num)) hl2
  have hw1 : 1 / w ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h6 : -∑ p ∈ primesIco 0 w, (1 : ℝ) / p ≤ -Real.log (Real.log w) + (-Bm + |Cm| / Real.log 2 + 1) := by
    linarith
  calc ∏ p ∈ primesIco 0 w, (1 - (1 : ℝ) / p) ≤ Real.exp (-∑ p ∈ primesIco 0 w, (1 : ℝ) / p) := h1
    _ ≤ Real.exp (-Real.log (Real.log w) + (-Bm + |Cm| / Real.log 2 + 1)) := Real.exp_le_exp.2 h6
    _ = Real.exp (-Bm + |Cm| / Real.log 2 + 1) / Real.log w := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log hl]; field_simp

end

end R

end E3
