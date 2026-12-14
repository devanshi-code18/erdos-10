import E3.MSnatAux

/-!
# Theorem 10.31 assembly: numerical lemmas
-/

namespace E3

namespace MS

open Finset Real

lemma log_le_two_sqrt' {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt hy.le]
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

lemma log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) = ε * Real.log x := Real.log_rpow hx0 ε
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  rw [le_div_iff₀ hε]
  nlinarith

/-- The error terms of the assembly are small against `1/log H`. -/
lemma small_terms (c' a δ : ℝ) (hc' : 0 < c') (ha : 0 < a) (ha2 : a < 1 / 2) (hδ : 0 < δ) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
      1 ≤ Real.log H ∧
      (Real.log H ^ (-8 : ℝ) + Delta H + 1 / Z1 c' H) * Real.log H ^ 2 * Real.log H ≤ δ ∧
      Real.log H ^ (-10 : ℝ) * Real.log H ≤ δ ∧
      (H : ℝ) ^ a * addErr a H * Real.log H ≤ δ := by
  set e := (1 - 2 * a) / 8 with he
  have he0 : 0 < e := by rw [he]; linarith
  set Lδ : ℝ := max (max 3 (6 / δ)) (max ((12 / c') ^ 2) (2 * |Real.log (3 / δ)| + 1)) with hLδ
  -- threshold on L^{c'}
  set L₀ : ℝ := max (Lδ ^ (1 / c')) Lδ with hL₀
  set Hδ : ℝ := (1 / (e * (δ / 2))) ^ (1 / e) with hHδ
  refine ⟨max (max (Real.exp L₀) Hδ) 3, fun H hH => ?_⟩
  have hH3 : (3 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := by linarith
  have hHL : Real.exp L₀ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHδ' : Hδ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  set L := Real.log H with hL
  have hLL₀ : L₀ ≤ L := by rw [hL, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHL
  have hLδ3 : 3 ≤ Lδ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLLδ : Lδ ≤ L := le_trans (le_max_right _ _) hLL₀
  have hL3 : 3 ≤ L := le_trans hLδ3 hLLδ
  have hLpos : 0 < L := by linarith
  have hL6 : 6 / δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLLδ
  have hLδL : δ * L ≥ 6 := by rw [div_le_iff₀ hδ] at hL6; linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · -- three terms, each ≤ δ/3
    have hT1 : L ^ (-8 : ℝ) * L ^ 2 * L ≤ δ / 3 := by
      have e1 : L ^ (-8 : ℝ) * L ^ 2 * L = L ^ (-5 : ℝ) := by
        rw [show (L ^ 2 : ℝ) = L ^ (2 : ℝ) by norm_cast, mul_assoc, ← Real.rpow_add_one hLpos.ne',
          ← Real.rpow_add hLpos]; norm_num
      rw [e1]
      have h1 : L ^ (-5 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_neg_one] at h1
      have h2 : L⁻¹ ≤ δ / 3 := by
        rw [inv_le_comm₀ hLpos (by positivity), inv_div]
        have : 3 / δ ≤ 6 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
        linarith
      linarith
    have hT2 : Delta H * L ^ 2 * L ≤ δ / 3 := by
      unfold Delta Ycut
      rw [← hL]
      have hlog : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
      have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hL20 : (0 : ℝ) < L ^ (20 : ℝ) := by positivity
      have e1 : L * (1 + Real.log L) / L ^ (20 : ℝ) * L ^ 2 * L = (1 + Real.log L) * (L ^ (4 : ℝ) / L ^ (20 : ℝ)) := by
        rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) by norm_cast]
        ring
      rw [e1, ← Real.rpow_sub hLpos, show (4 : ℝ) - 20 = -16 by norm_num]
      have h1 : L ^ (-16 : ℝ) ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hLpos.le]; norm_cast
      have h3 : (1 + Real.log L) * (L ^ 2)⁻¹ ≤ 2 / L := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hLpos]; nlinarith
      have h4 : (1 + Real.log L) * L ^ (-16 : ℝ) ≤ (1 + Real.log L) * L ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h5 : 2 / L ≤ δ / 3 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
      rw [h2] at h4
      linarith
    have hT3 : 1 / Z1 c' H * L ^ 2 * L ≤ δ / 3 := by
      unfold Z1
      rw [← hL]
      set y := L ^ c' with hy
      have hy0 : 0 < y := by positivity
      have hyLδ : Lδ ≤ y := by
        have h1 : Lδ ^ (1 / c') ≤ L := le_trans (le_max_left _ _) hLL₀
        have h2 : (Lδ ^ (1 / c')) ^ c' ≤ L ^ c' := Real.rpow_le_rpow (by positivity) h1 hc'.le
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hc'.ne', Real.rpow_one] at h2
        exact h2
      have hy12 : (12 / c') ^ 2 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hyLδ
      have hylog : 2 * |Real.log (3 / δ)| + 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hyLδ
      -- 3 log L + log(3/δ) ≤ y
      have hlogL : Real.log L = Real.log y / c' := by
        rw [hy, Real.log_rpow hLpos]; field_simp
      have hsq : 12 / c' ≤ Real.sqrt y := by
        rw [show 12 / c' = Real.sqrt ((12 / c') ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt hy12
      have hsy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
      have hlogy := log_le_two_sqrt' hy0
      have h3 : 3 * Real.log L ≤ y / 2 := by
        rw [hlogL]
        have : Real.log y / c' ≤ 2 * Real.sqrt y / c' := div_le_div_of_nonneg_right hlogy hc'.le
        have h4 : 2 * Real.sqrt y / c' * 12 ≤ Real.sqrt y * Real.sqrt y * 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hc']
          have : 12 ≤ c' * Real.sqrt y := by rw [div_le_iff₀ hc'] at hsq; linarith
          nlinarith [Real.sqrt_nonneg y]
        nlinarith
      have h5 : Real.log (3 / δ) ≤ y / 2 := by have := le_abs_self (Real.log (3 / δ)); linarith
      have h6 : 3 * Real.log L + Real.log (3 / δ) ≤ y := by linarith
      have h7 : L ^ 3 * (3 / δ) ≤ Real.exp y := by
        rw [← Real.exp_log (show 0 < L ^ 3 * (3 / δ) by positivity)]
        apply Real.exp_le_exp.2
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; linarith
      have e1 : 1 / Real.exp y * L ^ 2 * L = L ^ 3 / Real.exp y := by ring
      rw [e1, div_le_iff₀ (Real.exp_pos _)]
      have h8 := mul_le_mul_of_nonneg_right h7 (le_of_lt (show (0 : ℝ) < δ / 3 by positivity))
      have e2 : L ^ 3 * (3 / δ) * (δ / 3) = L ^ 3 := by field_simp
      linarith
    have e : (L ^ (-8 : ℝ) + Delta H + 1 / Z1 c' H) * L ^ 2 * L
        = L ^ (-8 : ℝ) * L ^ 2 * L + Delta H * L ^ 2 * L + 1 / Z1 c' H * L ^ 2 * L := by ring
    rw [e]; linarith
  · have e1 : L ^ (-10 : ℝ) * L = L ^ (-9 : ℝ) := by
      rw [← Real.rpow_add_one hLpos.ne']; norm_num
    rw [e1]
    have h1 : L ^ (-9 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : L⁻¹ ≤ δ := by rw [inv_le_comm₀ hLpos hδ, inv_eq_one_div, div_le_iff₀ hδ]; linarith
    linarith
  · unfold addErr
    have hH1 : (1 : ℝ) ≤ H := by linarith
    have e1 : (H : ℝ) ^ a * (H : ℝ) ^ (-a - (1 - 2 * a) / 4) = (H : ℝ) ^ (-(2 * e)) := by
      rw [← Real.rpow_add hHpos, he]; ring_nf
    rw [e1]
    have h1 : L ≤ (H : ℝ) ^ e / e := log_le_rpow_div hH1 he0
    have h2 : (H : ℝ) ^ (-(2 * e)) * L ≤ (H : ℝ) ^ (-(2 * e)) * ((H : ℝ) ^ e / e) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : (H : ℝ) ^ (-(2 * e)) * ((H : ℝ) ^ e / e) = (H : ℝ) ^ (-e) / e := by
      rw [mul_div_assoc', ← Real.rpow_add hHpos]; ring_nf
    rw [e2] at h2
    have h3 : (H : ℝ) ^ (-e) / e ≤ δ / 2 := by
      rw [div_le_iff₀ he0, Real.rpow_neg hHpos.le]
      have h4 : 1 / (e * (δ / 2)) ≤ (H : ℝ) ^ e := by
        have := Real.rpow_le_rpow (by positivity) hHδ' he0.le
        rw [hHδ, ← Real.rpow_mul (by positivity), one_div_mul_cancel he0.ne', Real.rpow_one] at this
        exact this
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc ((δ / 2) * e)⁻¹ = 1 / (e * (δ / 2)) := by rw [mul_comm]; exact inv_eq_one_div _
        _ ≤ _ := h4
    linarith

/-- `Π = V(P₀ ∪ Q) ≥ e^{-(B+|C|+3)}/log H` when all orders are below `H^{1/4}`. -/
lemma Vprod_lower_H (S : Finset ℕ) (H : ℕ) (hH : 64 ≤ H) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ = Real.exp (-(Classical.choose mertens2 + |Classical.choose (Classical.choose_spec mertens2)| + 3)) ∧
      c₀ / Real.log H ≤ Vprod S := by
  set Bm := Classical.choose mertens2
  set Cm := Classical.choose (Classical.choose_spec mertens2)
  have hM := Classical.choose_spec (Classical.choose_spec mertens2)
  refine ⟨Real.exp (-(Bm + |Cm| + 3)), Real.exp_pos _, rfl, ?_⟩
  have hHR : (64 : ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < H := by linarith
  set Z := (H : ℝ) ^ (1 / 4 : ℝ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hcard : ((S.filter (fun p : ℕ => (H : ℝ) < (p : ℝ))).card : ℝ) ≤ (Z + 1) ^ 2 := by
    have hsub : S.filter (fun p : ℕ => (H : ℝ) < (p : ℝ)) ⊆ S.filter (fun p => ord2 p ≤ ⌊Z⌋₊) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, Nat.le_floor (hS p hp.1).2.2⟩
    have h1 := card_le_card hsub
    have h2 := card_ord_le_le S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) ⌊Z⌋₊
    have h3 : ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤ Z + 1 := by push_cast; linarith [Nat.floor_le hZ0]
    have h4 : ((S.filter (fun p : ℕ => (H : ℝ) < (p : ℝ))).card : ℝ) ≤ ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h1.trans h2
    exact h4.trans (pow_le_pow_left₀ (by positivity) h3 2)
  have h1 := Pi_ge Bm Cm hM S (H : ℝ) ((Z + 1) ^ 2) (by linarith) (fun p hp => (hS p hp).1) hcard
  -- 2 (Z+1)²/H ≤ 1
  have hZ4 : Z ^ 4 = H := by
    rw [hZ, ← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
  have hZ2 : 2 ≤ Z := by
    have : (2 : ℝ) ^ 4 ≤ Z ^ 4 := by rw [hZ4]; linarith
    by_contra h; push_neg at h
    have : Z ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h hZ0 (by norm_num)
    linarith
  have h2 : 2 * (Z + 1) ^ 2 / (H : ℝ) ≤ 1 := by
    rw [div_le_one hHpos, ← hZ4]
    nlinarith [sq_nonneg Z, sq_nonneg (Z - 2)]
  have h3 : Real.exp (-(Bm + |Cm| + 3)) / Real.log H
      = Real.exp (-(Real.log (Real.log H) + Bm + |Cm| + 3)) := by
    have hlog : 0 < Real.log H := Real.log_pos (by linarith)
    rw [show -(Real.log (Real.log H) + Bm + |Cm| + 3) = -(Bm + |Cm| + 3) - Real.log (Real.log H) by ring,
      Real.exp_sub, Real.exp_log hlog]
  rw [h3]
  refine le_trans (Real.exp_le_exp.2 ?_) h1
  linarith

end MS

end E3
