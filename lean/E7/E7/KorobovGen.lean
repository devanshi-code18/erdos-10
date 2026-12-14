import E7.Korobov

/-!
# E7: Korobov's bound for an arbitrary unit ratio

Used in Lemma 10.15 (`lem:barriers-pairs`): "apply Lemma 10.10 to each `S_r` (ratio `g` of order
`d''`; the orbit argument works for any generator)". Same proof as `E7.Korobov.korobov`, with the
base `2` replaced by any `β` coprime to `m`.
-/

open Finset Complex BigOperators E7.Char
open E7.Korobov (completion_le)

namespace E7.KorobovGen

/-- `T = ord_m(β)` -/
noncomputable def ordB (m β : ℕ) : ℕ := orderOf (β : ZMod m)

lemma isUnit_base {m β : ℕ} (hβ : Nat.Coprime β m) : IsUnit (β : ZMod m) :=
  ⟨ZMod.unitOfCoprime β hβ, by simp⟩

lemma ordB_pos {m β : ℕ} (hm : 0 < m) (hβ : Nat.Coprime β m) : 0 < ordB m β := by
  have hm0 : m ≠ 0 := hm.ne'
  haveI : NeZero m := ⟨hm0⟩
  obtain ⟨u, hu⟩ := isUnit_base hβ
  unfold ordB
  rw [← hu, orderOf_units]
  exact orderOf_pos u

lemma base_pow_ordB (m β : ℕ) : (β : ZMod m) ^ ordB m β = 1 := pow_orderOf_eq_one _

/-- `m ∣ c·2^y(2^T − 1)` -/
lemma dvd_base_pow_ordB (m β : ℕ) : (m : ℤ) ∣ (β : ℤ) ^ ordB m β - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [base_pow_ordB, sub_self]

/-- `2^y ≡ 2^{y'} (mod m)` with `y, y' < T` forces `y = y'` -/
lemma pow_inj {m β : ℕ} (hβ : Nat.Coprime β m) {y y' : ℕ} (hy : y < ordB m β) (hy' : y' < ordB m β)
    (h : (m : ℤ) ∣ (β : ℤ) ^ y - (β : ℤ) ^ y') : y = y' := by
  have h1 : ((β : ZMod m)) ^ y = (β : ZMod m) ^ y' := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr h
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨u, hu⟩ := isUnit_base hβ
  have hu' : orderOf u = ordB m β := by unfold ordB; rw [← hu, orderOf_units]
  have h2 : u ^ y = u ^ y' := by
    apply Units.ext; push_cast; rw [hu]; exact h1
  have h3 := (pow_eq_pow_iff_modEq).mp h2
  rw [hu'] at h3
  exact Nat.ModEq.eq_of_lt_of_lt h3 hy hy'

/-- the terms are `T`-periodic -/
lemma term_periodic (m β : ℕ) (t : ℤ) (x : ℝ) (a : ℕ) :
    ee (t * (β:ℤ) ^ (a + ordB m β) / m + x) = ee (t * (β:ℤ) ^ a / m + x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, div_zero]
  obtain ⟨k, hk⟩ := dvd_base_pow_ordB m β
  have e : (t : ℝ) * (β:ℤ) ^ (a + ordB m β) / m + x = (t * (β:ℤ) ^ a / m + x) + ((t * (β:ℤ) ^ a * k : ℤ) : ℝ) := by
    have hk' : ((β:ℤ):ℝ) ^ ordB m β = 1 + m * k := by
      have : (((β:ℤ) ^ ordB m β - 1 : ℤ) : ℝ) = ((m * k : ℤ) : ℝ) := by rw [hk]
      push_cast at this ⊢; linarith
    push_cast at hk' ⊢
    rw [pow_add, hk']
    field_simp
    ring
  rw [e, ee_add_int]

/-- periodic shift: `Σ_{y<T} F(y+z) = Σ_{y<T} F(y)` for `T`-periodic `F` -/
lemma sum_shift (F : ℕ → ℂ) (T : ℕ) (hF : ∀ y, F (y + T) = F y) :
    ∀ z, ∑ y ∈ range T, F (y + z) = ∑ y ∈ range T, F y := by
  intro z
  induction z with
  | zero => simp
  | succ z ih =>
    have h1 : ∑ y ∈ range T, F (y + (z + 1)) = ∑ y ∈ range T, F ((y + 1) + z) := by
      apply Finset.sum_congr rfl; intro y _; congr 1; ring
    have key : ∑ y ∈ range T, F ((y + 1) + z) = ∑ y ∈ range T, F (y + z) := by
      have h2 := Finset.sum_range_succ' (fun y => F (y + z)) T
      have h3 := Finset.sum_range_succ (fun y => F (y + z)) T
      have h4 : F (T + z) = F (0 + z) := by rw [zero_add, add_comm, hF z]
      rw [h4] at h3
      exact add_right_cancel (h2.symm.trans h3)
    rw [h1, key, ih]

/-- `S_h(b) = Σ_{y<T} e(b2^y/m + hy/T)` -/
noncomputable def S (m β : ℕ) (b : ℤ) (h : ℕ) : ℂ :=
  ∑ y ∈ range (ordB m β), ee (b * (β:ℤ) ^ y / m + h * y / ordB m β)

/-- `S_h` depends on `b` modulo `m` -/
lemma S_mod (m β : ℕ) (b : ℤ) (h : ℕ) : S m β b h = S m β (b % m) h := by
  unfold S
  apply Finset.sum_congr rfl
  intro y _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have e : (b : ℝ) * (β:ℤ) ^ y / m + h * y / ordB m β =
      ((b % m : ℤ) : ℝ) * (β:ℤ) ^ y / m + h * y / ordB m β + ((b / m * (β:ℤ) ^ y : ℤ) : ℝ) := by
    have hb : (b : ℝ) = ((b % m : ℤ) : ℝ) + m * ((b / m : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv b m
      exact_mod_cast this.symm
    rw [hb]
    push_cast
    field_simp
    ring
  rw [e, ee_add_int]

/-- the rotation identity `S_h(t2^z) = e(−hz/T)·S_h(t)` -/
lemma S_rot (m β : ℕ) (hT : 0 < ordB m β) (t : ℤ) (h z : ℕ) :
    S m β (t * (β:ℤ) ^ z) h = ee (-(h * z / ordB m β)) * S m β t h := by
  set T := ordB m β
  set F : ℕ → ℂ := fun y => ee (t * (β:ℤ) ^ y / m + h * y / T)
  have hF : ∀ y, F (y + T) = F y := by
    intro y
    simp only [F]
    have e : (h : ℝ) * ((y + T : ℕ) : ℝ) / T = h * y / T + ((h : ℕ) : ℤ) := by
      push_cast; field_simp
    rw [e, ← add_assoc, ee_add_int, term_periodic]
  have hR : S m β t h = ∑ y ∈ range T, F y := rfl
  rw [hR, ← sum_shift F T hF z, Finset.mul_sum]
  unfold S
  apply Finset.sum_congr rfl
  intro y _
  simp only [F]
  rw [← ee_add]
  congr 1
  have hT' : (ordB m β : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp
  ring

/-- Parseval over `b mod m`: `Σ_{b<m} |S_h(b)|² = mT` -/
lemma sum_normSq (m β : ℕ) (hm : 0 < m) (hβ : Nat.Coprime β m) (h : ℕ) :
    ∑ b ∈ range m, ‖S m β b h‖ ^ 2 = m * ordB m β := by
  have hm0 : 0 < m := hm
  set T := ordB m β
  have hT := ordB_pos hm hβ
  -- work in ℂ
  have key : ∑ b ∈ range m, ((‖S m β b h‖ ^ 2 : ℝ) : ℂ) = (m * T : ℂ) := by
    have e1 : ∀ b : ℕ, ((‖S m β b h‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ range T, ∑ y' ∈ range T,
          ee (h * ((y : ℝ) - y') / T) * ee ((b : ℝ) * (((β:ℤ) ^ y - (β:ℤ) ^ y' : ℤ) : ℝ) / m) := by
      intro b
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold S
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro y' _
      rw [← ee_neg, ← ee_add, ← ee_add]
      congr 1
      push_cast
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ y ∈ range T, ∑ b ∈ range m, ∑ y' ∈ range T,
        ee (h * ((y : ℝ) - y') / T) * ee ((b : ℝ) * (((β:ℤ) ^ y - (β:ℤ) ^ y' : ℤ) : ℝ) / m) = m := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_eq_single y]
      · rw [sum_ee_int m hm0, if_pos (by simp)]
        simp [ee_zero]
      · intro y' hy' hne
        rw [sum_ee_int m hm0, if_neg, mul_zero]
        intro hd
        exact hne (pow_inj hβ (mem_range.mp hy') (mem_range.mp hy) (by
          have := dvd_neg.mpr hd; simpa using this))
      · intro h'; exact absurd hy h'
    rw [Finset.sum_congr rfl e2]
    simp [mul_comm]
  have : ((∑ b ∈ range m, ‖S m β b h‖ ^ 2 : ℝ) : ℂ) = ((m * T : ℝ) : ℂ) := by
    push_cast at key ⊢; exact key
  exact_mod_cast this

/-- `|S_h(t)| ≤ √m` for `t` coprime to `m` -/
lemma norm_S_le (m β : ℕ) (hm : 0 < m) (hβ : Nat.Coprime β m) (t : ℤ) (ht : IsCoprime t m) (h : ℕ) :
    ‖S m β t h‖ ≤ Real.sqrt m := by
  have hm0 : 0 < m := hm
  set T := ordB m β
  have hT := ordB_pos hm hβ
  -- the map z ↦ (t 2^z) mod m is injective on range T
  set φ : ℕ → ℕ := fun z => ((t * (β:ℤ) ^ z) % m).toNat
  have hφm : ∀ z, φ z < m := by
    intro z
    have h1 := Int.emod_nonneg (t * (β:ℤ) ^ z) (by exact_mod_cast hm0.ne' : (m : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (t * (β:ℤ) ^ z) (by exact_mod_cast hm0 : (0 : ℤ) < m)
    simp only [φ]; omega
  have hφcast : ∀ z, ((φ z : ℕ) : ℤ) = (t * (β:ℤ) ^ z) % m := by
    intro z
    have h1 := Int.emod_nonneg (t * (β:ℤ) ^ z) (by exact_mod_cast hm0.ne' : (m : ℤ) ≠ 0)
    simp only [φ]; omega
  have hinj : Set.InjOn φ (range T : Set ℕ) := by
    intro z hz z' hz' he
    have h1 : (t * (β:ℤ) ^ z) % m = (t * (β:ℤ) ^ z') % m := by rw [← hφcast, ← hφcast, he]
    have h2 : (m : ℤ) ∣ t * ((β:ℤ) ^ z - (β:ℤ) ^ z') := by
      rw [mul_sub]; exact Int.ModEq.dvd (show Int.ModEq m (t * (β:ℤ) ^ z') (t * (β:ℤ) ^ z) from h1.symm)
    have h3 : (m : ℤ) ∣ (β:ℤ) ^ z - (β:ℤ) ^ z' := (ht.symm.dvd_of_dvd_mul_left h2)
    exact pow_inj hβ (mem_range.mp hz) (mem_range.mp hz') h3
  -- T |S_h(t)|² ≤ Σ_b |S_h(b)|²
  have hsum : (T : ℝ) * ‖S m β t h‖ ^ 2 ≤ m * T := by
    rw [← sum_normSq m β hm hβ h]
    calc (T : ℝ) * ‖S m β t h‖ ^ 2 = ∑ z ∈ range T, ‖S m β (φ z) h‖ ^ 2 := by
          rw [Finset.sum_congr rfl (g := fun _ => ‖S m β t h‖ ^ 2)]
          · simp
          intro z _
          rw [hφcast, ← S_mod, S_rot m β hT, norm_mul, norm_ee, one_mul]
      _ = ∑ b ∈ (range T).image φ, ‖S m β b h‖ ^ 2 := by rw [Finset.sum_image hinj]
      _ ≤ ∑ b ∈ range m, ‖S m β b h‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            obtain ⟨z, _, rfl⟩ := mem_image.mp hb
            exact mem_range.mpr (hφm z)
          · intro b _ _; positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h2 : ‖S m β t h‖ ^ 2 ≤ m := by nlinarith
  rw [← Real.sqrt_sq (norm_nonneg (S m β t h))]
  exact Real.sqrt_le_sqrt h2

/-! ### completing the incomplete sum -/

/-- `Σ_{y<R} e(t2^y/m) = T^{−1} Σ_{h<T} S_h(t)·Σ_{y'<R} e(−hy'/T)` for `R ≤ T` -/
lemma incomplete_eq (m β : ℕ) (hm : 0 < m) (hβ : Nat.Coprime β m) (t : ℤ) (R : ℕ) (hR : R ≤ ordB m β) :
    ∑ y ∈ range R, ee (t * (β:ℤ) ^ y / m) =
      (1 / (ordB m β : ℂ)) * ∑ h ∈ range (ordB m β), S m β t h * ∑ y' ∈ range R, ee (-(h * y' / ordB m β)) := by
  set T := ordB m β
  have hT := ordB_pos hm hβ
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold S
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- swap to Σ_y Σ_y' Σ_h
  have e : ∀ y ∈ range T, ∑ h ∈ range T, ∑ y' ∈ range R,
      1 / (T : ℂ) * (ee (t * (β:ℤ) ^ y / m + h * y / T) * ee (-(h * y' / T))) =
      if y < R then ee (t * (β:ℤ) ^ y / m) else 0 := by
    intro y hy
    rw [Finset.sum_comm]
    have e3 : ∀ y' ∈ range R, ∑ h ∈ range T, 1 / (T : ℂ) * (ee (t * (β:ℤ) ^ y / m + h * y / T) * ee (-(h * y' / T))) =
        1 / (T : ℂ) * ee (t * (β:ℤ) ^ y / m) * ∑ h ∈ range T, ee ((h : ℝ) * ((y - y' : ℤ) : ℝ) / T) := by
      intro y' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [← ee_add, mul_assoc, ← ee_add]
      congr 2
      push_cast; ring
    rw [Finset.sum_congr rfl e3]
    simp_rw [sum_ee_int T hT]
    split_ifs with hyR
    · rw [Finset.sum_eq_single y]
      · rw [if_pos (by simp)]; field_simp
      · intro y' hy' hne
        rw [if_neg, mul_zero]
        intro hd
        have h1 := Int.eq_zero_of_abs_lt_dvd hd (by
          have := mem_range.mp hy; have := mem_range.mp hy'
          rw [abs_lt]; constructor <;> omega)
        exact hne (by omega)
      · intro h'; exact absurd (mem_range.mpr hyR) h'
    · apply Finset.sum_eq_zero
      intro y' hy'
      rw [if_neg, mul_zero]
      intro hd
      have h1 := Int.eq_zero_of_abs_lt_dvd hd (by
        have := mem_range.mp hy; have := mem_range.mp hy'
        rw [abs_lt]; constructor <;> omega)
      have := mem_range.mp hy'
      omega
  rw [Finset.sum_congr rfl e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr
  · ext y; simp only [mem_filter, mem_range]; omega
  · intro y _; rfl

/-- **Korobov's bound, any unit ratio** (the paper's "the orbit argument works for any generator"):
for `m ≥ 1`, `β` coprime to `m`, `t` coprime to `m`, `T = ord_m(β)`:
`|Σ_{a<N} e(tβ^a/m)| ≤ (⌊N/T⌋ + 1 + log T)·√m`. -/
theorem korobov_gen (m β : ℕ) (hm : 0 < m) (hβ : Nat.Coprime β m) (t : ℤ) (ht : IsCoprime t m) (N : ℕ) :
    ‖∑ a ∈ range N, ee (t * (β:ℤ) ^ a / m)‖ ≤ ((N / ordB m β : ℕ) + 1 + Real.log (ordB m β)) * Real.sqrt m := by
  set T := ordB m β
  have hT := ordB_pos hm hβ
  set f : ℕ → ℂ := fun a => ee (t * (β:ℤ) ^ a / m)
  have hf : ∀ a, f (a + T) = f a := by
    intro a; simp only [f]
    have := term_periodic m β t 0 a
    simpa using this
  -- period decomposition
  have hdec : ∀ q R : ℕ, ∑ a ∈ range (q * T + R), f a = q * ∑ y ∈ range T, f y + ∑ y ∈ range R, f y := by
    intro q R
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * T + R = T + (q * T + R) by ring, Finset.sum_range_add]
      have : ∑ x ∈ range (q * T + R), f (T + x) = ∑ x ∈ range (q * T + R), f x := by
        apply Finset.sum_congr rfl; intro x _; rw [add_comm, hf]
      rw [this, ih]; push_cast; ring
  have hN : N = (N / T) * T + N % T := (Nat.div_add_mod' N T).symm
  have hRlt : N % T < T := Nat.mod_lt N hT
  have hS0 : ∑ y ∈ range T, f y = S m β t 0 := by
    unfold S; apply Finset.sum_congr rfl; intro y _; simp [f]
  have hsplit : ∑ a ∈ range N, ee (t * (β:ℤ) ^ a / m) = ((N / T : ℕ) : ℂ) * S m β t 0 + ∑ y ∈ range (N % T), f y := by
    show ∑ a ∈ range N, f a = _
    conv_lhs => rw [hN]
    rw [hdec, hS0]
  rw [hsplit]
  -- the incomplete part
  have hinc : ‖∑ y ∈ range (N % T), f y‖ ≤ (1 + Real.log T) * Real.sqrt m := by
    rw [show ∑ y ∈ range (N % T), f y = ∑ y ∈ range (N % T), ee (t * (β:ℤ) ^ y / m) from rfl,
      incomplete_eq m β hm hβ t (N % T) hRlt.le]
    rw [norm_mul]
    have hTr : (0:ℝ) < T := by exact_mod_cast hT
    have h1 : ‖(1 / (T : ℂ))‖ = 1 / (T : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1]
    calc 1 / (T : ℝ) * ‖∑ h ∈ range T, S m β t h * ∑ y' ∈ range (N % T), ee (-(h * y' / T))‖
        ≤ 1 / (T : ℝ) * ∑ h ∈ range T, Real.sqrt m * ‖∑ y' ∈ range (N % T), ee (-(h * y' / T))‖ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_S_le m β hm hβ t ht h) (norm_nonneg _)
      _ = Real.sqrt m * (1 / (T : ℝ) * ∑ h ∈ range T, ‖∑ y' ∈ range (N % T), ee (-(h * y' / T))‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.sqrt m * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left (completion_le T (N % T) hT hRlt) (Real.sqrt_nonneg _)
      _ = (1 + Real.log T) * Real.sqrt m := by ring
  calc ‖((N / T : ℕ) : ℂ) * S m β t 0 + ∑ y ∈ range (N % T), f y‖
      ≤ ‖((N / T : ℕ) : ℂ) * S m β t 0‖ + ‖∑ y ∈ range (N % T), f y‖ := norm_add_le _ _
    _ ≤ (N / T : ℕ) * Real.sqrt m + (1 + Real.log T) * Real.sqrt m := by
        apply add_le_add _ hinc
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_S_le m β hm hβ t ht 0) (by positivity)
    _ = ((N / T : ℕ) + 1 + Real.log T) * Real.sqrt m := by ring

end E7.KorobovGen
