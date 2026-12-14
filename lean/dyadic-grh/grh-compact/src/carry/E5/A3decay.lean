import E5.A3final

/-!
# Theorem 6.14 (A‴): numerical rates and the decay of each term
-/

namespace E5

open Real Finset ArithmeticFunction

/-! ## Numerical facts -/

lemma lam32_pos : 0 < lam32 := by rw [lam32_val]; norm_num
lemma lam32_pow8 : lam32 ^ 8 < 2 := by rw [lam32_val]; norm_num
lemma lam1_pos : 0 < lam1 := by rw [lam1_val]; norm_num
lemma lam1_lt_two : lam1 < 2 := by rw [lam1_val]; norm_num

/-- `x^{a/b} < y` from `x^a < y^b` -/
lemma rpow_frac_lt (x y : ℝ) (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ a < y ^ b) :
    x ^ ((a : ℝ) / b) < y := by
  have e : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; field_simp; exact Real.rpow_natCast x a
  apply lt_of_pow_lt_pow_left₀ b hy
  rw [e]; exact h

lemma lt_rpow_frac (x y : ℝ) (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ b < x ^ a) :
    y < x ^ ((a : ℝ) / b) := by
  have e : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; field_simp; exact Real.rpow_natCast x a
  apply lt_of_pow_lt_pow_left₀ b (by positivity)
  rw [e]; exact h

noncomputable def μA : ℝ := lam32 ^ 4 / √2
noncomputable def μC : ℝ := lam32 ^ 2 * (2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))
noncomputable def μB1 : ℝ := (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) * lam1 / √2
noncomputable def μB2 : ℝ := (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) * lam1 / 2
noncomputable def ρT : ℝ := (2 : ℝ) ^ (-(9 / 10 : ℝ))
noncomputable def γP : ℝ := √2 * r4m Q3 ^ 2
noncomputable def ρ33 : ℝ := √2 * Q3

lemma μA_pos : 0 < μA := by unfold μA; have := lam32_pos; positivity
lemma μA_lt : μA < 1 := by
  unfold μA
  rw [div_lt_one (by positivity), Real.lt_sqrt (by have := lam32_pos; positivity)]
  rw [← pow_mul]; exact lam32_pow8

lemma two_pow_03 : (123 / 100 : ℝ) < (2 : ℝ) ^ ((3 : ℕ) / (10 : ℕ) : ℝ) :=
  lt_rpow_frac 2 _ 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma μC_pos : 0 < μC := by unfold μC; have := lam32_pos; positivity
lemma μC_lt : μC < 1 := by
  unfold μC
  have h1 : (2 : ℝ) ^ ((3 : ℕ) / (10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((97 / 100 : ℝ) * (8 / 25)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 := two_pow_03
  have h3 : lam32 ^ 2 < 123 / 100 := by rw [lam32_val]; norm_num
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

lemma μB1_pos : 0 < μB1 := by unfold μB1; have := lam1_pos; positivity
lemma μB1_lt : μB1 < 1 := by
  unfold μB1
  have h1 : (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) < 112 / 100 :=
    rpow_frac_lt 2 _ 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1 < 88443 / 100000 * √2 := by
    rw [lam1_val]
    have : (141421 / 100000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  have hs : 0 < √2 := by positivity
  rw [div_lt_one hs]
  have h0 : 0 ≤ (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) := by positivity
  have := lam1_pos
  nlinarith

lemma μB2_pos : 0 < μB2 := by unfold μB2; have := lam1_pos; positivity
lemma μB2_lt : μB2 < 1 := by
  unfold μB2
  have h1 : (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) < 159 / 100 :=
    rpow_frac_lt 2 _ 16 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1 < 2 / (159 / 100) := by rw [lam1_val]; norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) := by positivity
  have := lam1_pos
  rw [div_lt_one (by norm_num)]
  calc (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) * lam1 ≤ 159 / 100 * lam1 := by nlinarith
    _ < 159 / 100 * (2 / (159 / 100)) := by nlinarith
    _ = 2 := by norm_num

lemma ρT_pos : 0 < ρT := by unfold ρT; positivity
lemma ρT_lam : ρT * lam1 ^ 2 < 1 := by
  unfold ρT
  have h1 : (186 / 100 : ℝ) < (2 : ℝ) ^ ((9 : ℕ) / (10 : ℕ) : ℝ) :=
    lt_rpow_frac 2 _ 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1 ^ 2 < 186 / 100 := by rw [lam1_val]; norm_num
  rw [Real.rpow_neg (by norm_num), inv_mul_eq_div, div_lt_one (by positivity)]
  have : ((9 : ℕ) / (10 : ℕ) : ℝ) = 9 / 10 := by norm_num
  rw [this] at h1
  linarith

lemma γP_pos : 0 < γP := by unfold γP; have := r4m_pos Q3; positivity
lemma γP_lt : γP < 1 := by
  unfold γP; rw [r4m_sq]
  have hs : √2 < 3 / 2 := sqrt2_lt
  have h : 1 - 2 * Q3 * (1 - Q3) < 2 / 3 := by simp only [Q3]; norm_num
  have h0 : 0 < 1 - 2 * Q3 * (1 - Q3) := by simp only [Q3]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

lemma ρ33_pos : 0 < ρ33 := by unfold ρ33 Q3; positivity
lemma ρ33_lt : ρ33 < 1 := by unfold ρ33 Q3; nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- `x ≤ y` from `x^k ≤ y^k` (nonnegative) -/
lemma le_of_pow_le' {x y : ℝ} (k : ℕ) (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ k ≤ y ^ k) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy hk).1 h

lemma rpow_inv6 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (6 : ℝ))) ^ 6 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_inv3 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (3 : ℝ))) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **Term A decays.** -/
theorem TA_decay (κ C : ℝ) (G : Grid) (TA : ℝ) (hTA0 : 0 ≤ TA)
    (hTA : TA ^ 3 ≤ (κ * lam32 ^ G.L) ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1))))) :
    TA ≤ (G.N : ℝ) * (κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * 2 ^ 12) ^ (1 / (6 : ℝ)) *
      ((G.L : ℝ) + 1) ^ 3 * (μA ^ (1 / (6 : ℝ))) ^ G.L := by
  set L := G.L
  set K6 := κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * 2 ^ 12 with hK6def
  have hK6 : 0 ≤ K6 := by positivity
  set u : ℝ := (√2) ^ L
  set v : ℝ := (√2) ^ (2 * G.LD)
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hN : (G.N : ℝ) = u ^ 2 := by
    simp only [Grid.N, u]; push_cast; rw [← pow_mul, mul_comm, pow_mul, hs2]
  have hQD : (G.QD : ℝ) = v := by
    simp only [Grid.QD, v]; push_cast; rw [pow_mul, hs2]
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have huv : u ≤ v * (√2) ^ 5 := by
    simp only [u, v]; rw [← pow_add]
    exact pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (by have := G.hLD3; omega)
  have hvu : v ^ 2 ≤ u ^ 2 := by
    have := G.QD_sq_le
    have : ((G.QD * G.QD * 16 : ℕ) : ℝ) ≤ G.N := by exact_mod_cast this
    push_cast at this; rw [hQD, hN] at this; nlinarith
  have hvu' : v ≤ u := by nlinarith
  -- the bracket `QD + N/QD ≤ 2 (√2)^5 u`
  have hbr : (G.QD : ℝ) + G.N / G.QD ≤ 2 * (√2) ^ 5 * u := by
    rw [hQD, hN]
    have h1 : u ^ 2 / v ≤ (√2) ^ 5 * u := by
      rw [div_le_iff₀ hv]; nlinarith
    have h2 : v ≤ (√2) ^ 5 * u := by
      have : (1 : ℝ) ≤ (√2) ^ 5 := one_le_pow₀ (by rw [Real.le_sqrt] <;> norm_num)
      nlinarith
    linarith
  set P := (1 + 2 * (L : ℝ))
  have hP : P ≤ 2 * ((L : ℝ) + 1) := by simp only [P]; linarith
  have hP0 : 0 ≤ P := by simp only [P]; positivity
  set S2 := (|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * P ^ 4
  set E2 := (|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (L + 1))
  have hS2 : 0 ≤ S2 := by simp only [S2]; positivity
  have hE2 : 0 ≤ E2 := by simp only [E2]; positivity
  -- sixth power
  have h6 : TA ^ 6 ≤ κ ^ 4 * lam32 ^ (4 * L) * S2 * E2 ^ 2 := by
    have h3 : 0 ≤ TA ^ 3 := by positivity
    calc TA ^ 6 = (TA ^ 3) ^ 2 := by ring
      _ ≤ ((κ * lam32 ^ L) ^ 2 * (√S2 * E2)) ^ 2 := pow_le_pow_left₀ h3 hTA 2
      _ = κ ^ 4 * lam32 ^ (4 * L) * (√S2) ^ 2 * E2 ^ 2 := by ring
      _ = κ ^ 4 * lam32 ^ (4 * L) * S2 * E2 ^ 2 := by rw [Real.sq_sqrt hS2]
  have hS2b : S2 ≤ (|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4 := by
    simp only [S2]; rw [hN]
    gcongr
    rw [← hN]; exact hbr
  have hE2b : E2 = (|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1)) := by
    simp only [E2]; rw [hN]
  have hlam : 0 ≤ lam32 := lam32_pos.le
  have hRHS : ((G.N : ℝ) * K6 ^ (1 / (6 : ℝ)) * ((L : ℝ) + 1) ^ 3 * (μA ^ (1 / (6 : ℝ))) ^ L) ^ 6 =
      u ^ 12 * K6 * ((L : ℝ) + 1) ^ 18 * (lam32 ^ (4 * L) / u) := by
    have hμ : ((μA ^ (1 / (6 : ℝ))) ^ L) ^ 6 = μA ^ L := by
      rw [← pow_mul, mul_comm, pow_mul, rpow_inv6 _ μA_pos.le]
    rw [hN, mul_pow, mul_pow, mul_pow, rpow_inv6 K6 hK6, hμ]
    simp only [μA, u]
    rw [div_pow, ← pow_mul]
    have : (0 : ℝ) < (√2) ^ L := by positivity
    field_simp; ring
  apply le_of_pow_le' 6 (by norm_num) hTA0 (by have := μA_pos; positivity)
  rw [hRHS]
  refine h6.trans ?_
  rw [hE2b]
  clear_value K6 u v P S2 E2
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hP12 : P ^ 12 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 12 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hP0 hP 12
  have hL14 : ((L : ℝ) + 1) ^ 14 ≤ ((L : ℝ) + 1) ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
  have e : κ ^ 4 * lam32 ^ (4 * L) * ((|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4) *
      ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2 =
      κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * (u ^ 11 * lam32 ^ (4 * L)) *
        (P ^ 12 * ((L : ℝ) + 1) ^ 2) := by ring
  calc κ ^ 4 * lam32 ^ (4 * L) * S2 * ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2
      ≤ κ ^ 4 * lam32 ^ (4 * L) * ((|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4) *
          ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2 := by gcongr
    _ = _ := e
    _ ≤ κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * (u ^ 11 * lam32 ^ (4 * L)) *
          (2 ^ 12 * ((L : ℝ) + 1) ^ 18) := by
        have hb : P ^ 12 * ((L : ℝ) + 1) ^ 2 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 18 := by
          calc P ^ 12 * ((L : ℝ) + 1) ^ 2 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 12 * ((L : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hP12 (by positivity)
            _ = 2 ^ 12 * ((L : ℝ) + 1) ^ 14 := by ring
            _ ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 18 := mul_le_mul_of_nonneg_left hL14 (by positivity)
        exact mul_le_mul_of_nonneg_left hb (by have := lam32_pos; positivity)
    _ = K6 * (u ^ 11 * lam32 ^ (4 * L)) * ((L : ℝ) + 1) ^ 18 := by rw [hK6def]; ring
    _ = u ^ 12 * K6 * ((L : ℝ) + 1) ^ 18 * (lam32 ^ (4 * L) / u) := by
        have : u ^ 11 * lam32 ^ (4 * L) = u ^ 12 * (lam32 ^ (4 * L) / u) := by
          field_simp
        rw [this]; ring

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- **Term C decays.** -/
theorem TC_decay (κ c : ℝ) (hc : 0 < c) (G : Grid) (Am : ℕ) (hAm : 8 * G.L ≤ 25 * Am + 24) (TC : ℝ) (hTC0 : 0 ≤ TC)
    (hTC : TC ^ 3 ≤ (κ * lam32 ^ G.L) ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L))) :
    TC ≤ (G.N : ℝ) * (κ ^ 2 * (2 / c ^ 3) * 9 * (2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25))) ^ (1 / (3 : ℝ)) *
      ((G.L : ℝ) + 1) * (μC ^ (1 / (3 : ℝ))) ^ G.L := by
  set L := G.L
  set K3 := κ ^ 2 * (2 / c ^ 3) * 9 * (2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25)) with hK3def
  have hK3 : 0 ≤ K3 := by positivity
  have hN0 : (0 : ℝ) ≤ G.N := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  -- the exponent of Q_m
  have hQ : ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) ≤
      (2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25)) * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L := by
    rw [← Real.rpow_natCast (2 : ℝ) Am, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ L,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (8 : ℝ) * L ≤ 25 * Am + 24 := by exact_mod_cast hAm
    nlinarith
  have hpoly : (4 * (L : ℝ) + 9) * (1 + L) ≤ 9 * ((L : ℝ) + 1) ^ 3 := by
    have : (4 * (L : ℝ) + 9) * (1 + L) ≤ 9 * ((L : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have h2 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hμ : ((μC ^ (1 / (3 : ℝ))) ^ L) ^ 3 = μC ^ L := by
    rw [← pow_mul, mul_comm, pow_mul, rpow_inv3 _ μC_pos.le]
  apply le_of_pow_le' 3 (by norm_num) hTC0 (by have := μC_pos; positivity)
  rw [mul_pow, mul_pow, mul_pow, rpow_inv3 K3 hK3, hμ]
  refine hTC.trans ?_
  have hlam : 0 ≤ lam32 := lam32_pos.le
  set W := ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ))
  have hW0 : 0 ≤ W := by positivity
  have e1 : (κ * lam32 ^ L) ^ 2 * ((4 * L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * W * (1 + L)) =
      κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * ((4 * L + 9) * (1 + L)) * (lam32 ^ L) ^ 2 * W := by ring
  rw [e1]
  have hmu : (lam32 ^ L) ^ 2 * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L = μC ^ L := by
    simp only [μC]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 2]
  calc κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * ((4 * L + 9) * (1 + L)) * (lam32 ^ L) ^ 2 * W
      ≤ κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * (9 * ((L : ℝ) + 1) ^ 3) * (lam32 ^ L) ^ 2 *
          ((2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25)) * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L) := by
        gcongr
    _ = (G.N : ℝ) ^ 3 * K3 * ((L : ℝ) + 1) ^ 3 *
          ((lam32 ^ L) ^ 2 * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L) := by rw [hK3def]; ring
    _ = _ := by rw [hmu]

/-- **Term B decays.** -/
theorem TB_decay (κ1 : ℝ) (hκ1 : 0 ≤ κ1) (G : Grid) (Am : ℕ) (hAm : 25 * Am ≤ 8 * G.L) :
    G.KB Am * (κ1 * lam1 ^ G.L) ≤
      (G.N : ℝ) * (κ1 * (2 + 3 * √2 + 14)) * ((G.L : ℝ) + 1) ^ 3 * (max (max (lam1 / 2) μB1) μB2) ^ G.L := by
  set L := G.L
  set μ := max (max (lam1 / 2) μB1) μB2
  have h1 : lam1 / 2 ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : μB1 ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : μB2 ≤ μ := le_max_right _ _
  have hl0 : 0 ≤ lam1 := lam1_pos.le
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hN : (G.N : ℝ) = 2 ^ L := by simp [Grid.N, L]
  have hs2 : (0 : ℝ) < √2 := by positivity
  -- three pieces of KB · λ^L
  have p1 : (((L : ℝ) + 1) ^ 3 + 1) * lam1 ^ L ≤ 2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have : lam1 ^ L = 2 ^ L * (lam1 / 2) ^ L := by rw [div_pow]; field_simp
    rw [this]
    have hp : (lam1 / 2) ^ L ≤ μ ^ L := pow_le_pow_left₀ (by positivity) h1 L
    have : ((L : ℝ) + 1) ^ 3 + 1 ≤ 2 * ((L : ℝ) + 1) ^ 3 := by
      have : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := one_le_pow₀ hL1
      linarith
    exact mul_le_mul this (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity)
  have p2 : 3 * √(2 * 2 ^ Am) * G.QD * lam1 ^ L ≤ 3 * √2 * (2 ^ L * μ ^ L) := by
    have hsq : √(2 * (2 : ℝ) ^ Am) = √2 * (2 : ℝ) ^ ((Am : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), sqrt_two_pow]
    have hA : (2 : ℝ) ^ ((Am : ℝ) / 2) ≤ ((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L := by
      rw [← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (25 : ℝ) * Am ≤ 8 * L := by exact_mod_cast hAm
      push_cast; nlinarith
    have hQD : (G.QD : ℝ) ≤ (√2) ^ L := by
      simp only [Grid.QD]; push_cast
      have e2 : (2 : ℝ) ^ G.LD = (√2) ^ (2 * G.LD) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [e2]
      exact pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (by have := G.hLD2; omega)
    have e : ((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L * (√2) ^ L * lam1 ^ L = 2 ^ L * μB1 ^ L := by
      simp only [μB1]; rw [div_pow, mul_pow]
      have : (√2) ^ L * (√2) ^ L = 2 ^ L := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      field_simp; rw [← this]; ring
    have hp : μB1 ^ L ≤ μ ^ L := pow_le_pow_left₀ μB1_pos.le h2 L
    rw [hsq]
    calc 3 * (√2 * (2 : ℝ) ^ ((Am : ℝ) / 2)) * G.QD * lam1 ^ L
        ≤ 3 * (√2 * ((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L) * (√2) ^ L * lam1 ^ L := by gcongr
      _ = 3 * √2 * (((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L * (√2) ^ L * lam1 ^ L) := by ring
      _ = 3 * √2 * (2 ^ L * μB1 ^ L) := by rw [e]
      _ ≤ 3 * √2 * (2 ^ L * μ ^ L) := by gcongr
  have p3 : (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1 ^ L ≤ 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have hA : (4 : ℝ) ^ Am ≤ ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L := by
      rw [show (4 : ℝ) ^ Am = (2 : ℝ) ^ ((2 * Am : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; norm_num,
        ← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (25 : ℝ) * Am ≤ 8 * L := by exact_mod_cast hAm
      push_cast; nlinarith
    have e : ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L * lam1 ^ L = 2 ^ L * μB2 ^ L := by
      simp only [μB2]; rw [div_pow, mul_pow]; field_simp
    have hp : μB2 ^ L ≤ μ ^ L := pow_le_pow_left₀ μB2_pos.le h3 L
    have hAm' : 8 * (Am : ℝ) + 6 ≤ 14 * ((L : ℝ) + 1) ^ 3 := by
      have : (25 : ℝ) * Am ≤ 8 * L := by exact_mod_cast hAm
      have : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 3 := by
        calc (L : ℝ) + 1 = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith
    calc (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1 ^ L ≤ 14 * ((L : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L *
          lam1 ^ L := by gcongr
      _ = 14 * ((L : ℝ) + 1) ^ 3 * (((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L * lam1 ^ L) := by ring
      _ = 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μB2 ^ L) := by rw [e]
      _ ≤ 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by gcongr
  have hcube : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := one_le_pow₀ hL1
  have hμ0 : 0 ≤ μ := le_trans μB2_pos.le h3
  unfold Grid.KB
  rw [hN]
  have : 3 * √2 * (2 ^ L * μ ^ L) ≤ 3 * √2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have : 0 ≤ 3 * √2 * (2 ^ L * μ ^ L) := by positivity
    nlinarith
  calc (((L : ℝ) + 1) ^ 3 + 1 + (3 * √(2 * 2 ^ Am) * G.QD + (8 * Am + 6) * 4 ^ Am)) * (κ1 * lam1 ^ L)
      = κ1 * ((((L : ℝ) + 1) ^ 3 + 1) * lam1 ^ L + 3 * √(2 * 2 ^ Am) * G.QD * lam1 ^ L +
          (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1 ^ L) := by ring
    _ ≤ κ1 * (2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) + 3 * √2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) +
          14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L)) := by
        apply mul_le_mul_of_nonneg_left _ hκ1; linarith
    _ = _ := by ring

end E5
