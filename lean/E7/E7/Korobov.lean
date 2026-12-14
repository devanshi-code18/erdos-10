import E7.Char

/-!
# E7 / Lemma 10.10 (`lem:barriers-korobov`): Korobov's bound for any modulus

Paper v23, Lemma 10.10 (first statement): for odd `m`, `gcd(t, m) = 1` and `T = ord_m(2)`,
`|Σ_{a<N} e(t2^a/m)| ≤ (⌊N/T⌋ + 1 + log T)·√m`.

Proof (paper): `S_h(t) = Σ_{y<T} e(t2^y/m + hy/T)`; replacing `t` by `t2^z` permutes the orbit and
changes only a phase, so `T|S_h(t)|² ≤ Σ_{b mod m}|S_h(b)|² = mT`; completing the incomplete sum
through the `T`-periodic expansion costs `⌊N/T⌋ + 1 + log T`.

Lean: `korobov`. Tier T1, kernel. (The "Consequently …" level-of-distribution corollary is in
`E7/KorobovLevel.lean`.)
-/

open Finset Complex BigOperators E7.Char

namespace E7.Korobov

/-- `T = ord_m(2)` -/
noncomputable def ordT (m : ℕ) : ℕ := orderOf (2 : ZMod m)

lemma isUnit_two {m : ℕ} (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have hc : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hm
  have := ZMod.unitOfCoprime 2 hc
  exact ⟨ZMod.unitOfCoprime 2 hc, by simp⟩

lemma ordT_pos {m : ℕ} (hm : Odd m) : 0 < ordT m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  haveI : NeZero m := ⟨hm0⟩
  obtain ⟨u, hu⟩ := isUnit_two hm
  unfold ordT
  rw [← hu, orderOf_units]
  exact orderOf_pos u

lemma two_pow_ordT (m : ℕ) : (2 : ZMod m) ^ ordT m = 1 := pow_orderOf_eq_one _

/-- `m ∣ c·2^y(2^T − 1)` -/
lemma dvd_two_pow_ordT (m : ℕ) : (m : ℤ) ∣ 2 ^ ordT m - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [two_pow_ordT, sub_self]

/-- `2^y ≡ 2^{y'} (mod m)` with `y, y' < T` forces `y = y'` -/
lemma pow_inj {m : ℕ} (hm : Odd m) {y y' : ℕ} (hy : y < ordT m) (hy' : y' < ordT m)
    (h : (m : ℤ) ∣ 2 ^ y - 2 ^ y') : y = y' := by
  have h1 : ((2 : ZMod m)) ^ y = 2 ^ y' := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr h
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨u, hu⟩ := isUnit_two hm
  have hu' : orderOf u = ordT m := by unfold ordT; rw [← hu, orderOf_units]
  have h2 : u ^ y = u ^ y' := by
    apply Units.ext; push_cast; rw [hu]; exact h1
  have h3 := (pow_eq_pow_iff_modEq).mp h2
  rw [hu'] at h3
  exact Nat.ModEq.eq_of_lt_of_lt h3 hy hy'

/-- the terms are `T`-periodic -/
lemma term_periodic (m : ℕ) (t : ℤ) (x : ℝ) (a : ℕ) :
    ee (t * 2 ^ (a + ordT m) / m + x) = ee (t * 2 ^ a / m + x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, div_zero]
  obtain ⟨k, hk⟩ := dvd_two_pow_ordT m
  have e : (t : ℝ) * 2 ^ (a + ordT m) / m + x = (t * 2 ^ a / m + x) + ((t * 2 ^ a * k : ℤ) : ℝ) := by
    have hk' : (2:ℝ) ^ ordT m = 1 + m * k := by
      have : ((2 ^ ordT m - 1 : ℤ) : ℝ) = ((m * k : ℤ) : ℝ) := by rw [hk]
      push_cast at this; linarith
    rw [pow_add, hk']
    push_cast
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
noncomputable def S (m : ℕ) (b : ℤ) (h : ℕ) : ℂ :=
  ∑ y ∈ range (ordT m), ee (b * 2 ^ y / m + h * y / ordT m)

/-- `S_h` depends on `b` modulo `m` -/
lemma S_mod (m : ℕ) (b : ℤ) (h : ℕ) : S m b h = S m (b % m) h := by
  unfold S
  apply Finset.sum_congr rfl
  intro y _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have e : (b : ℝ) * 2 ^ y / m + h * y / ordT m =
      ((b % m : ℤ) : ℝ) * 2 ^ y / m + h * y / ordT m + ((b / m * 2 ^ y : ℤ) : ℝ) := by
    have hb : (b : ℝ) = ((b % m : ℤ) : ℝ) + m * ((b / m : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv b m
      exact_mod_cast this.symm
    rw [hb]
    push_cast
    field_simp
    ring
  rw [e, ee_add_int]

/-- the rotation identity `S_h(t2^z) = e(−hz/T)·S_h(t)` -/
lemma S_rot (m : ℕ) (hT : 0 < ordT m) (t : ℤ) (h z : ℕ) :
    S m (t * 2 ^ z) h = ee (-(h * z / ordT m)) * S m t h := by
  set T := ordT m
  set F : ℕ → ℂ := fun y => ee (t * 2 ^ y / m + h * y / T)
  have hF : ∀ y, F (y + T) = F y := by
    intro y
    simp only [F]
    have e : (h : ℝ) * ((y + T : ℕ) : ℝ) / T = h * y / T + ((h : ℕ) : ℤ) := by
      push_cast; field_simp
    rw [e, ← add_assoc, ee_add_int, term_periodic]
  have hR : S m t h = ∑ y ∈ range T, F y := rfl
  rw [hR, ← sum_shift F T hF z, Finset.mul_sum]
  unfold S
  apply Finset.sum_congr rfl
  intro y _
  simp only [F]
  rw [← ee_add]
  congr 1
  have hT' : (ordT m : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp
  ring

/-- Parseval over `b mod m`: `Σ_{b<m} |S_h(b)|² = mT` -/
lemma sum_normSq (m : ℕ) (hm : Odd m) (h : ℕ) :
    ∑ b ∈ range m, ‖S m b h‖ ^ 2 = m * ordT m := by
  have hm0 : 0 < m := hm.pos
  set T := ordT m
  have hT := ordT_pos hm
  -- work in ℂ
  have key : ∑ b ∈ range m, ((‖S m b h‖ ^ 2 : ℝ) : ℂ) = (m * T : ℂ) := by
    have e1 : ∀ b : ℕ, ((‖S m b h‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ range T, ∑ y' ∈ range T,
          ee (h * ((y : ℝ) - y') / T) * ee ((b : ℝ) * ((2 ^ y - 2 ^ y' : ℤ) : ℝ) / m) := by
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
        ee (h * ((y : ℝ) - y') / T) * ee ((b : ℝ) * ((2 ^ y - 2 ^ y' : ℤ) : ℝ) / m) = m := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_eq_single y]
      · rw [sum_ee_int m hm0, if_pos (by simp)]
        simp [ee_zero]
      · intro y' hy' hne
        rw [sum_ee_int m hm0, if_neg, mul_zero]
        intro hd
        exact hne (pow_inj hm (mem_range.mp hy') (mem_range.mp hy) (by
          have := dvd_neg.mpr hd; simpa using this))
      · intro h'; exact absurd hy h'
    rw [Finset.sum_congr rfl e2]
    simp [mul_comm]
  have : ((∑ b ∈ range m, ‖S m b h‖ ^ 2 : ℝ) : ℂ) = ((m * T : ℝ) : ℂ) := by
    push_cast at key ⊢; exact key
  exact_mod_cast this

/-- `|S_h(t)| ≤ √m` for `t` coprime to `m` -/
lemma norm_S_le (m : ℕ) (hm : Odd m) (t : ℤ) (ht : IsCoprime t m) (h : ℕ) :
    ‖S m t h‖ ≤ Real.sqrt m := by
  have hm0 : 0 < m := hm.pos
  set T := ordT m
  have hT := ordT_pos hm
  -- the map z ↦ (t 2^z) mod m is injective on range T
  set φ : ℕ → ℕ := fun z => ((t * 2 ^ z) % m).toNat
  have hφm : ∀ z, φ z < m := by
    intro z
    have h1 := Int.emod_nonneg (t * 2 ^ z) (by exact_mod_cast hm0.ne' : (m : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (t * 2 ^ z) (by exact_mod_cast hm0 : (0 : ℤ) < m)
    simp only [φ]; omega
  have hφcast : ∀ z, ((φ z : ℕ) : ℤ) = (t * 2 ^ z) % m := by
    intro z
    have h1 := Int.emod_nonneg (t * 2 ^ z) (by exact_mod_cast hm0.ne' : (m : ℤ) ≠ 0)
    simp only [φ]; omega
  have hinj : Set.InjOn φ (range T : Set ℕ) := by
    intro z hz z' hz' he
    have h1 : (t * 2 ^ z) % m = (t * 2 ^ z') % m := by rw [← hφcast, ← hφcast, he]
    have h2 : (m : ℤ) ∣ t * (2 ^ z - 2 ^ z') := by
      rw [mul_sub]; exact Int.ModEq.dvd (show Int.ModEq m (t * 2 ^ z') (t * 2 ^ z) from h1.symm)
    have h3 : (m : ℤ) ∣ 2 ^ z - 2 ^ z' := (ht.symm.dvd_of_dvd_mul_left h2)
    exact pow_inj hm (mem_range.mp hz) (mem_range.mp hz') h3
  -- T |S_h(t)|² ≤ Σ_b |S_h(b)|²
  have hsum : (T : ℝ) * ‖S m t h‖ ^ 2 ≤ m * T := by
    rw [← sum_normSq m hm h]
    calc (T : ℝ) * ‖S m t h‖ ^ 2 = ∑ z ∈ range T, ‖S m (φ z) h‖ ^ 2 := by
          rw [Finset.sum_congr rfl (g := fun _ => ‖S m t h‖ ^ 2)]
          · simp
          intro z _
          rw [hφcast, ← S_mod, S_rot m hT, norm_mul, norm_ee, one_mul]
      _ = ∑ b ∈ (range T).image φ, ‖S m b h‖ ^ 2 := by rw [Finset.sum_image hinj]
      _ ≤ ∑ b ∈ range m, ‖S m b h‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            obtain ⟨z, _, rfl⟩ := mem_image.mp hb
            exact mem_range.mpr (hφm z)
          · intro b _ _; positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h2 : ‖S m t h‖ ^ 2 ≤ m := by nlinarith
  rw [← Real.sqrt_sq (norm_nonneg (S m t h))]
  exact Real.sqrt_le_sqrt h2

/-! ### completing the incomplete sum -/

/-- `Σ_{y<R} e(t2^y/m) = T^{−1} Σ_{h<T} S_h(t)·Σ_{y'<R} e(−hy'/T)` for `R ≤ T` -/
lemma incomplete_eq (m : ℕ) (hm : Odd m) (t : ℤ) (R : ℕ) (hR : R ≤ ordT m) :
    ∑ y ∈ range R, ee (t * 2 ^ y / m) =
      (1 / (ordT m : ℂ)) * ∑ h ∈ range (ordT m), S m t h * ∑ y' ∈ range R, ee (-(h * y' / ordT m)) := by
  set T := ordT m
  have hT := ordT_pos hm
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold S
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- swap to Σ_y Σ_y' Σ_h
  have e : ∀ y ∈ range T, ∑ h ∈ range T, ∑ y' ∈ range R,
      1 / (T : ℂ) * (ee (t * 2 ^ y / m + h * y / T) * ee (-(h * y' / T))) =
      if y < R then ee (t * 2 ^ y / m) else 0 := by
    intro y hy
    rw [Finset.sum_comm]
    have e3 : ∀ y' ∈ range R, ∑ h ∈ range T, 1 / (T : ℂ) * (ee (t * 2 ^ y / m + h * y / T) * ee (-(h * y' / T))) =
        1 / (T : ℂ) * ee (t * 2 ^ y / m) * ∑ h ∈ range T, ee ((h : ℝ) * ((y - y' : ℤ) : ℝ) / T) := by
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

/-- real harmonic numbers `Σ_{j=1}^{n} 1/j` -/
noncomputable def Hr (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, (1 : ℝ) / j

lemma Hr_succ (n : ℕ) : Hr (n + 1) = Hr n + 1 / (n + 1) := by
  unfold Hr
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

/-- `H_n ≤ log(2n+1)` -/
lemma Hr_le_log (n : ℕ) : Hr n ≤ Real.log (2 * n + 1) := by
  induction n with
  | zero => simp [Hr]
  | succ n ih =>
    rw [Hr_succ]
    have ha : (0:ℝ) < n + 1 / 2 := by positivity
    have hs := Real.hasSum_log_one_add_inv ha
    have h0 := le_hasSum hs 0 (fun j _ => by positivity)
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, pow_one] at h0
    have e1 : (2:ℝ) * (1 / (2 * (n + 1 / 2) + 1)) = 1 / (n + 1) := by field_simp; ring
    have e2 : Real.log (1 + (n + 1 / 2 : ℝ)⁻¹) = Real.log (2 * ((n + 1 : ℕ) : ℝ) + 1) - Real.log (2 * n + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; push_cast; field_simp; ring
    rw [mul_one, e1, e2] at h0
    linarith

/-- Jordan: `sin(πh/T) ≥ 2·min(h, T−h)/T` for `0 ≤ h ≤ T` -/
lemma sin_ge (T h : ℕ) (hT : 0 < T) (hh : h ≤ T) :
    2 * (min h (T - h) : ℕ) / (T : ℝ) ≤ Real.sin (Real.pi * (h / T)) := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  rcases le_total (2 * h) T with h2 | h2
  · rw [min_eq_left (by omega)]
    have hx0 : 0 ≤ Real.pi * (h / T) := by positivity
    have hx1 : Real.pi * (h / T) ≤ Real.pi / 2 := by
      rw [show Real.pi / 2 = Real.pi * (1 / 2) by ring]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [div_le_iff₀ hTr]; have : (2 * h : ℝ) ≤ T := by exact_mod_cast h2
      linarith
    have := Real.mul_le_sin hx0 hx1
    have e : 2 / Real.pi * (Real.pi * (h / T)) = 2 * h / T := by field_simp
    rw [e] at this; exact this
  · rw [min_eq_right (by omega)]
    have hs : Real.sin (Real.pi * (h / T)) = Real.sin (Real.pi * ((T - h : ℕ) / T)) := by
      rw [← Real.sin_pi_sub]
      congr 1
      push_cast [hh]
      field_simp
    rw [hs]
    have hx0 : 0 ≤ Real.pi * ((T - h : ℕ) / T) := by positivity
    have hx1 : Real.pi * ((T - h : ℕ) / T) ≤ Real.pi / 2 := by
      rw [show Real.pi / 2 = Real.pi * (1 / 2) by ring]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [div_le_iff₀ hTr]
      have : (2 * (T - h) : ℕ) ≤ T := by omega
      have : (2 * ((T - h : ℕ) : ℝ)) ≤ T := by exact_mod_cast this
      linarith
    have := Real.mul_le_sin hx0 hx1
    have e : 2 / Real.pi * (Real.pi * ((T - h : ℕ) / T)) = 2 * (T - h : ℕ) / T := by field_simp
    rw [e] at this; exact this

/-- `W(T) = Σ_{h=1}^{T−1} 1/(2 min(h, T−h)) ≤ H_{⌊T/2⌋}` -/
lemma W_le (T : ℕ) :
    ∑ h ∈ Icc 1 (T - 1), (1 : ℝ) / (2 * (min h (T - h) : ℕ)) ≤ Hr (T / 2) := by
  -- each term ≤ [2h ≤ T]/(2h) + [2(T−h) < T]/(2(T−h))
  have hterm : ∀ h ∈ Icc 1 (T - 1), (1 : ℝ) / (2 * (min h (T - h) : ℕ)) ≤
      (if 2 * h ≤ T then (1:ℝ) / (2 * h) else 0) + (if 2 * (T - h) < T then (1:ℝ) / (2 * (T - h : ℕ)) else 0) := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_Icc.mp hh
    by_cases hc : 2 * h ≤ T
    · rw [min_eq_left (by omega), if_pos hc, if_neg (by omega), add_zero]
    · rw [min_eq_right (by omega), if_neg hc, if_pos (by omega), zero_add]
  have hA : ∑ h ∈ Icc 1 (T - 1), (if 2 * h ≤ T then (1:ℝ) / (2 * h) else 0) ≤ Hr (T / 2) / 2 := by
    rw [← Finset.sum_filter]
    unfold Hr
    rw [Finset.sum_div]
    calc ∑ h ∈ (Icc 1 (T - 1)).filter (fun h => 2 * h ≤ T), (1:ℝ) / (2 * h)
        ≤ ∑ j ∈ Icc 1 (T / 2), (1:ℝ) / (2 * j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro h hh
            simp only [mem_filter, mem_Icc] at hh ⊢
            omega
          · intro h _ _; positivity
      _ = ∑ j ∈ Icc 1 (T / 2), (1:ℝ) / j / 2 := by
          apply Finset.sum_congr rfl; intro j _; field_simp
  have hB : ∑ h ∈ Icc 1 (T - 1), (if 2 * (T - h) < T then (1:ℝ) / (2 * (T - h : ℕ)) else 0) ≤
      Hr (T / 2) / 2 := by
    -- reflect `h ↦ T − h`
    have hr : ∑ h ∈ Icc 1 (T - 1), (if 2 * (T - h) < T then (1:ℝ) / (2 * (T - h : ℕ)) else 0) =
        ∑ j ∈ Icc 1 (T - 1), (if 2 * j < T then (1:ℝ) / (2 * j) else 0) := by
      apply Finset.sum_nbij' (fun h => T - h) (fun j => T - j)
      · intro h hh; simp only [mem_coe, mem_Icc] at hh ⊢; omega
      · intro j hj; simp only [mem_coe, mem_Icc] at hj ⊢; omega
      · intro h hh; simp only [mem_coe, mem_Icc] at hh; omega
      · intro j hj; simp only [mem_coe, mem_Icc] at hj; omega
      · intro h _; rfl
    rw [hr, ← Finset.sum_filter]
    unfold Hr
    rw [Finset.sum_div]
    calc ∑ j ∈ (Icc 1 (T - 1)).filter (fun j => 2 * j < T), (1:ℝ) / (2 * j)
        ≤ ∑ j ∈ Icc 1 (T / 2), (1:ℝ) / (2 * j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro h hh
            simp only [mem_filter, mem_Icc] at hh ⊢
            omega
          · intro h _ _; positivity
      _ = ∑ j ∈ Icc 1 (T / 2), (1:ℝ) / j / 2 := by
          apply Finset.sum_congr rfl; intro j _; field_simp
  calc _ ≤ ∑ h ∈ Icc 1 (T - 1), ((if 2 * h ≤ T then (1:ℝ) / (2 * h) else 0) +
        (if 2 * (T - h) < T then (1:ℝ) / (2 * (T - h : ℕ)) else 0)) := Finset.sum_le_sum hterm
    _ = _ := Finset.sum_add_distrib
    _ ≤ Hr (T / 2) / 2 + Hr (T / 2) / 2 := add_le_add hA hB
    _ = Hr (T / 2) := by ring

/-- `H_{⌊T/2⌋} ≤ log T + 1/T` -/
lemma Hr_half_le (T : ℕ) (hT : 0 < T) : Hr (T / 2) ≤ Real.log T + 1 / T := by
  have h1 := Hr_le_log (T / 2)
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  rcases Nat.even_or_odd T with ⟨n, hn⟩ | ⟨n, hn⟩
  · -- T = 2n: log(2n+1) ≤ log(2n) + 1/(2n)
    have hn' : T / 2 = n := by omega
    rw [hn'] at h1 ⊢
    have e : (2 * (n : ℝ) + 1) = T * (1 + 1 / T) := by
      have : (T : ℝ) = 2 * n := by exact_mod_cast (by omega : T = 2 * n)
      have hn0 : (n : ℝ) ≠ 0 := by
        have : n ≠ 0 := by omega
        exact_mod_cast this
      rw [this]; field_simp
    rw [e, Real.log_mul hTr.ne' (by positivity)] at h1
    have h2 : Real.log (1 + 1 / T) ≤ 1 / T := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / T by positivity)
      linarith
    linarith
  · have hn' : T / 2 = n := by omega
    rw [hn'] at h1 ⊢
    have e : (2 * (n : ℝ) + 1) = T := by exact_mod_cast (by omega : 2 * n + 1 = T)
    rw [e] at h1
    have : (0:ℝ) ≤ 1 / T := by positivity
    linarith

/-- the completion factor: `T^{−1} Σ_{h<T} |Σ_{y<R} e(−hy/T)| ≤ 1 + log T` for `R < T` -/
lemma completion_le (T R : ℕ) (hT : 0 < T) (hR : R < T) :
    (1 / (T : ℝ)) * ∑ h ∈ range T, ‖∑ y ∈ range R, ee (-(h * y / T))‖ ≤ 1 + Real.log T := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  -- split off h = 0
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hT]
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, Finset.sum_const, card_range,
    nsmul_eq_mul, mul_one, Complex.norm_natCast]
  -- the h ≥ 1 terms
  have hterm : ∀ h ∈ Ico 1 T, ‖∑ y ∈ range R, ee (-(h * y / T))‖ ≤ T / (2 * (min h (T - h) : ℕ)) := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_Ico.mp hh
    have hsin := sin_ge T h hT h2.le
    have hmin : 0 < min h (T - h) := by omega
    have hpos : 0 < Real.sin (Real.pi * (h / T)) := by
      have : (0:ℝ) < 2 * (min h (T - h) : ℕ) / T := by positivity
      linarith
    have e : ∀ y : ℕ, ee (-(h * y / T)) = ee ((-(h / T : ℝ)) * y) := by
      intro y; congr 1; ring
    simp_rw [e]
    have hs : Real.sin (Real.pi * (-(h / T : ℝ))) ≠ 0 := by
      rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hpos.ne'
    calc ‖∑ y ∈ range R, ee (-(h / T : ℝ) * y)‖ ≤ 1 / |Real.sin (Real.pi * (-(h / T : ℝ)))| :=
          norm_geom_ee_le _ hs R
      _ = 1 / Real.sin (Real.pi * (h / T)) := by
          rw [mul_neg, Real.sin_neg, abs_neg, abs_of_pos hpos]
      _ ≤ 1 / (2 * (min h (T - h) : ℕ) / T) := by
          apply one_div_le_one_div_of_le (by positivity) hsin
      _ = T / (2 * (min h (T - h) : ℕ)) := by field_simp
  have hsum : ∑ h ∈ Ico 1 T, ‖∑ y ∈ range R, ee (-(h * y / T))‖ ≤ T * (Real.log T + 1 / T) := by
    calc _ ≤ ∑ h ∈ Ico 1 T, (T : ℝ) / (2 * (min h (T - h) : ℕ)) := Finset.sum_le_sum hterm
      _ = T * ∑ h ∈ Icc 1 (T - 1), (1 : ℝ) / (2 * (min h (T - h) : ℕ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr
          · ext h; simp only [mem_Ico, mem_Icc]; omega
          · intro h _; field_simp
      _ ≤ T * (Real.log T + 1 / T) := by
          apply mul_le_mul_of_nonneg_left _ hTr.le
          exact (W_le T).trans (Hr_half_le T hT)
  have hR' : (R : ℝ) ≤ T - 1 := by
    have : (R : ℝ) + 1 ≤ T := by exact_mod_cast hR
    linarith
  simp only [zero_add]
  rw [mul_add]
  calc 1 / (T : ℝ) * R + 1 / (T : ℝ) * ∑ h ∈ Ico 1 T, ‖∑ y ∈ range R, ee (-(h * y / T))‖
      ≤ 1 / (T : ℝ) * (T - 1) + 1 / (T : ℝ) * (T * (Real.log T + 1 / T)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hR' (by positivity)
        · exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 + Real.log T := by field_simp; ring

/-! ### Korobov's bound -/

/-- **Lemma 10.10 (Korobov's bound for any modulus).** For odd `m`, `t` coprime to `m`,
`T = ord_m(2)` and every `N`: `|Σ_{a<N} e(t2^a/m)| ≤ (⌊N/T⌋ + 1 + log T)·√m`. -/
theorem korobov (m : ℕ) (hm : Odd m) (t : ℤ) (ht : IsCoprime t m) (N : ℕ) :
    ‖∑ a ∈ range N, ee (t * 2 ^ a / m)‖ ≤ ((N / ordT m : ℕ) + 1 + Real.log (ordT m)) * Real.sqrt m := by
  set T := ordT m
  have hT := ordT_pos hm
  set f : ℕ → ℂ := fun a => ee (t * 2 ^ a / m)
  have hf : ∀ a, f (a + T) = f a := by
    intro a; simp only [f]
    have := term_periodic m t 0 a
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
  have hS0 : ∑ y ∈ range T, f y = S m t 0 := by
    unfold S; apply Finset.sum_congr rfl; intro y _; simp [f]
  have hsplit : ∑ a ∈ range N, ee (t * 2 ^ a / m) = ((N / T : ℕ) : ℂ) * S m t 0 + ∑ y ∈ range (N % T), f y := by
    show ∑ a ∈ range N, f a = _
    conv_lhs => rw [hN]
    rw [hdec, hS0]
  rw [hsplit]
  -- the incomplete part
  have hinc : ‖∑ y ∈ range (N % T), f y‖ ≤ (1 + Real.log T) * Real.sqrt m := by
    rw [show ∑ y ∈ range (N % T), f y = ∑ y ∈ range (N % T), ee (t * 2 ^ y / m) from rfl,
      incomplete_eq m hm t (N % T) hRlt.le]
    rw [norm_mul]
    have hTr : (0:ℝ) < T := by exact_mod_cast hT
    have h1 : ‖(1 / (T : ℂ))‖ = 1 / (T : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1]
    calc 1 / (T : ℝ) * ‖∑ h ∈ range T, S m t h * ∑ y' ∈ range (N % T), ee (-(h * y' / T))‖
        ≤ 1 / (T : ℝ) * ∑ h ∈ range T, Real.sqrt m * ‖∑ y' ∈ range (N % T), ee (-(h * y' / T))‖ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_S_le m hm t ht h) (norm_nonneg _)
      _ = Real.sqrt m * (1 / (T : ℝ) * ∑ h ∈ range T, ‖∑ y' ∈ range (N % T), ee (-(h * y' / T))‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.sqrt m * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left (completion_le T (N % T) hT hRlt) (Real.sqrt_nonneg _)
      _ = (1 + Real.log T) * Real.sqrt m := by ring
  calc ‖((N / T : ℕ) : ℂ) * S m t 0 + ∑ y ∈ range (N % T), f y‖
      ≤ ‖((N / T : ℕ) : ℂ) * S m t 0‖ + ‖∑ y ∈ range (N % T), f y‖ := norm_add_le _ _
    _ ≤ (N / T : ℕ) * Real.sqrt m + (1 + Real.log T) * Real.sqrt m := by
        apply add_le_add _ hinc
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_S_le m hm t ht 0) (by positivity)
    _ = ((N / T : ℕ) + 1 + Real.log T) * Real.sqrt m := by ring

end E7.Korobov
