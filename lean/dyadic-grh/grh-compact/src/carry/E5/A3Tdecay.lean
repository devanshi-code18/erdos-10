import E5.A3T

/-!
# Theorem 6.14 for complex tilts: numerical rates with slack (`λ₊`)
-/

namespace E5

open Real Finset ArithmeticFunction

/-- the perturbed `L^{3/2}` rate (for large `L`): `λ₊ = 1.0905 > 1.09046127`, `λ₊^8 < 2` -/
noncomputable def lam32p : ℝ := 10905 / 10000
/-- the perturbed `ℓ¹` rate: `1.252 > 1.25076884` -/
noncomputable def lam1p : ℝ := 1252 / 1000

lemma lam32_valp : lam32p = 10905 / 10000 := rfl
lemma lam1_valp : lam1p = 1252 / 1000 := rfl

end E5

namespace E5

open Real Finset ArithmeticFunction

/-! ## Numerical facts -/

lemma lam32_posp : 0 < lam32p := by rw [lam32_valp]; norm_num
lemma lam32_pow8p : lam32p ^ 8 < 2 := by rw [lam32_valp]; norm_num
lemma lam1_posp : 0 < lam1p := by rw [lam1_valp]; norm_num
lemma lam1_lt_twop : lam1p < 2 := by rw [lam1_valp]; norm_num

/-- `x^{a/b} < y` from `x^a < y^b` -/
lemma rpow_frac_ltp (x y : ℝ) (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ a < y ^ b) :
    x ^ ((a : ℝ) / b) < y := by
  have e : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; field_simp; exact Real.rpow_natCast x a
  apply lt_of_pow_lt_pow_left₀ b hy
  rw [e]; exact h

lemma lt_rpow_fracp (x y : ℝ) (a b : ℕ) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ b < x ^ a) :
    y < x ^ ((a : ℝ) / b) := by
  have e : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; field_simp; exact Real.rpow_natCast x a
  apply lt_of_pow_lt_pow_left₀ b (by positivity)
  rw [e]; exact h

noncomputable def μAp : ℝ := lam32p ^ 4 / √2
noncomputable def μCp : ℝ := lam32p ^ 2 * (2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))
noncomputable def μB1p : ℝ := (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) * lam1p / √2
noncomputable def μB2p : ℝ := (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) * lam1p / 2
noncomputable def ρTp : ℝ := (2 : ℝ) ^ (-(9 / 10 : ℝ))
noncomputable def γPp : ℝ := √2 * (8 / 10) ^ 2
noncomputable def ρ33p : ℝ := √2 * Q3

lemma μA_posp : 0 < μAp := by unfold μAp; have := lam32_posp; positivity
lemma μA_ltp : μAp < 1 := by
  unfold μAp
  rw [div_lt_one (by positivity), Real.lt_sqrt (by have := lam32_posp; positivity)]
  rw [← pow_mul]; exact lam32_pow8p

lemma two_pow_03p : (123 / 100 : ℝ) < (2 : ℝ) ^ ((3 : ℕ) / (10 : ℕ) : ℝ) :=
  lt_rpow_fracp 2 _ 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma μC_posp : 0 < μCp := by unfold μCp; have := lam32_posp; positivity
lemma μC_ltp : μCp < 1 := by
  unfold μCp
  have h1 : (2 : ℝ) ^ ((3 : ℕ) / (10 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((97 / 100 : ℝ) * (8 / 25)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 := two_pow_03p
  have h3 : lam32p ^ 2 < 123 / 100 := by rw [lam32_valp]; norm_num
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

lemma μB1_posp : 0 < μB1p := by unfold μB1p; have := lam1_posp; positivity
lemma μB1_ltp : μB1p < 1 := by
  unfold μB1p
  have h1 : (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) < 112 / 100 :=
    rpow_frac_ltp 2 _ 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1p < 886 / 1000 * √2 := by
    rw [lam1_valp]
    have : (141421 / 100000 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  have hs : 0 < √2 := by positivity
  rw [div_lt_one hs]
  have h0 : 0 ≤ (2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ) := by positivity
  have := lam1_posp
  nlinarith

lemma μB2_posp : 0 < μB2p := by unfold μB2p; have := lam1_posp; positivity
lemma μB2_ltp : μB2p < 1 := by
  unfold μB2p
  have h1 : (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) < 159 / 100 :=
    rpow_frac_ltp 2 _ 16 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1p < 2 / (159 / 100) := by rw [lam1_valp]; norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) := by positivity
  have := lam1_posp
  rw [div_lt_one (by norm_num)]
  calc (2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ) * lam1p ≤ 159 / 100 * lam1p := by nlinarith
    _ < 159 / 100 * (2 / (159 / 100)) := by nlinarith
    _ = 2 := by norm_num

lemma ρT_posp : 0 < ρTp := by unfold ρTp; positivity
lemma ρT_lamp : ρTp * lam1p ^ 2 < 1 := by
  unfold ρTp
  have h1 : (186 / 100 : ℝ) < (2 : ℝ) ^ ((9 : ℕ) / (10 : ℕ) : ℝ) :=
    lt_rpow_fracp 2 _ 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lam1p ^ 2 < 186 / 100 := by rw [lam1_valp]; norm_num
  rw [Real.rpow_neg (by norm_num), inv_mul_eq_div, div_lt_one (by positivity)]
  have : ((9 : ℕ) / (10 : ℕ) : ℝ) = 9 / 10 := by norm_num
  rw [this] at h1
  linarith

lemma γP_posp : 0 < γPp := by unfold γPp; positivity
lemma γP_ltp : γPp < 1 := by
  unfold γPp
  have hs : √2 < 3 / 2 := sqrt2_lt
  nlinarith [Real.sqrt_nonneg 2]

lemma ρ33_posp : 0 < ρ33p := by unfold ρ33p Q3; positivity
lemma ρ33_ltp : ρ33p < 1 := by unfold ρ33p Q3; nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- `x ≤ y` from `x^k ≤ y^k` (nonnegative) -/
lemma le_of_pow_le'p {x y : ℝ} (k : ℕ) (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ k ≤ y ^ k) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy hk).1 h

lemma rpow_inv6p (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (6 : ℝ))) ^ 6 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_inv3p (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (3 : ℝ))) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **Term A decays.** -/
theorem TA_decayp (κ C : ℝ) (G : Grid) (TA : ℝ) (hTA0 : 0 ≤ TA)
    (hTA : TA ^ 3 ≤ (κ * lam32p ^ G.L) ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1))))) :
    TA ≤ (G.N : ℝ) * (κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * 2 ^ 12) ^ (1 / (6 : ℝ)) *
      ((G.L : ℝ) + 1) ^ 3 * (μAp ^ (1 / (6 : ℝ))) ^ G.L := by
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
  have h6 : TA ^ 6 ≤ κ ^ 4 * lam32p ^ (4 * L) * S2 * E2 ^ 2 := by
    have h3 : 0 ≤ TA ^ 3 := by positivity
    calc TA ^ 6 = (TA ^ 3) ^ 2 := by ring
      _ ≤ ((κ * lam32p ^ L) ^ 2 * (√S2 * E2)) ^ 2 := pow_le_pow_left₀ h3 hTA 2
      _ = κ ^ 4 * lam32p ^ (4 * L) * (√S2) ^ 2 * E2 ^ 2 := by ring
      _ = κ ^ 4 * lam32p ^ (4 * L) * S2 * E2 ^ 2 := by rw [Real.sq_sqrt hS2]
  have hS2b : S2 ≤ (|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4 := by
    simp only [S2]; rw [hN]
    gcongr
    rw [← hN]; exact hbr
  have hE2b : E2 = (|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1)) := by
    simp only [E2]; rw [hN]
  have hlam : 0 ≤ lam32p := lam32_posp.le
  have hRHS : ((G.N : ℝ) * K6 ^ (1 / (6 : ℝ)) * ((L : ℝ) + 1) ^ 3 * (μAp ^ (1 / (6 : ℝ))) ^ L) ^ 6 =
      u ^ 12 * K6 * ((L : ℝ) + 1) ^ 18 * (lam32p ^ (4 * L) / u) := by
    have hμ : ((μAp ^ (1 / (6 : ℝ))) ^ L) ^ 6 = μAp ^ L := by
      rw [← pow_mul, mul_comm, pow_mul, rpow_inv6p _ μA_posp.le]
    rw [hN, mul_pow, mul_pow, mul_pow, rpow_inv6p K6 hK6, hμ]
    simp only [μAp, u]
    rw [div_pow, ← pow_mul]
    have : (0 : ℝ) < (√2) ^ L := by positivity
    field_simp; ring
  apply le_of_pow_le'p 6 (by norm_num) hTA0 (by have := μA_posp; positivity)
  rw [hRHS]
  refine h6.trans ?_
  rw [hE2b]
  clear_value K6 u v P S2 E2
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hP12 : P ^ 12 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 12 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hP0 hP 12
  have hL14 : ((L : ℝ) + 1) ^ 14 ≤ ((L : ℝ) + 1) ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
  have e : κ ^ 4 * lam32p ^ (4 * L) * ((|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4) *
      ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2 =
      κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * (u ^ 11 * lam32p ^ (4 * L)) *
        (P ^ 12 * ((L : ℝ) + 1) ^ 2) := by ring
  calc κ ^ 4 * lam32p ^ (4 * L) * S2 * ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2
      ≤ κ ^ 4 * lam32p ^ (4 * L) * ((|C| + 2) ^ 2 * u ^ 2 * (8 * (2 * (√2) ^ 5 * u)) * P ^ 4) *
          ((|C| + 2) ^ 2 * P ^ 4 * (1 + 8 * π) * (u ^ 2) ^ 2 * (1704 * (L + 1))) ^ 2 := by gcongr
    _ = _ := e
    _ ≤ κ ^ 4 * (|C| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * (u ^ 11 * lam32p ^ (4 * L)) *
          (2 ^ 12 * ((L : ℝ) + 1) ^ 18) := by
        have hb : P ^ 12 * ((L : ℝ) + 1) ^ 2 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 18 := by
          calc P ^ 12 * ((L : ℝ) + 1) ^ 2 ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 12 * ((L : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hP12 (by positivity)
            _ = 2 ^ 12 * ((L : ℝ) + 1) ^ 14 := by ring
            _ ≤ 2 ^ 12 * ((L : ℝ) + 1) ^ 18 := mul_le_mul_of_nonneg_left hL14 (by positivity)
        exact mul_le_mul_of_nonneg_left hb (by have := lam32_posp; positivity)
    _ = K6 * (u ^ 11 * lam32p ^ (4 * L)) * ((L : ℝ) + 1) ^ 18 := by rw [hK6def]; ring
    _ = u ^ 12 * K6 * ((L : ℝ) + 1) ^ 18 * (lam32p ^ (4 * L) / u) := by
        have : u ^ 11 * lam32p ^ (4 * L) = u ^ 12 * (lam32p ^ (4 * L) / u) := by
          field_simp
        rw [this]; ring

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- **Term C decays.** -/
theorem TC_decayp (κ c : ℝ) (hc : 0 < c) (G : Grid) (Am : ℕ) (hAm : 8 * G.L ≤ 25 * Am + 24) (TC : ℝ) (hTC0 : 0 ≤ TC)
    (hTC : TC ^ 3 ≤ (κ * lam32p ^ G.L) ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L))) :
    TC ≤ (G.N : ℝ) * (κ ^ 2 * (2 / c ^ 3) * 9 * (2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25))) ^ (1 / (3 : ℝ)) *
      ((G.L : ℝ) + 1) * (μCp ^ (1 / (3 : ℝ))) ^ G.L := by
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
  have hμ : ((μCp ^ (1 / (3 : ℝ))) ^ L) ^ 3 = μCp ^ L := by
    rw [← pow_mul, mul_comm, pow_mul, rpow_inv3p _ μC_posp.le]
  apply le_of_pow_le'p 3 (by norm_num) hTC0 (by have := μC_posp; positivity)
  rw [mul_pow, mul_pow, mul_pow, rpow_inv3p K3 hK3, hμ]
  refine hTC.trans ?_
  have hlam : 0 ≤ lam32p := lam32_posp.le
  set W := ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ))
  have hW0 : 0 ≤ W := by positivity
  have e1 : (κ * lam32p ^ L) ^ 2 * ((4 * L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * W * (1 + L)) =
      κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * ((4 * L + 9) * (1 + L)) * (lam32p ^ L) ^ 2 * W := by ring
  rw [e1]
  have hmu : (lam32p ^ L) ^ 2 * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L = μCp ^ L := by
    simp only [μCp]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 2]
  calc κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * ((4 * L + 9) * (1 + L)) * (lam32p ^ L) ^ 2 * W
      ≤ κ ^ 2 * (2 / c ^ 3) * (G.N : ℝ) ^ 3 * (9 * ((L : ℝ) + 1) ^ 3) * (lam32p ^ L) ^ 2 *
          ((2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25)) * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L) := by
        gcongr
    _ = (G.N : ℝ) ^ 3 * K3 * ((L : ℝ) + 1) ^ 3 *
          ((lam32p ^ L) ^ 2 * ((2 : ℝ) ^ (-((97 / 100 : ℝ) * (8 / 25)))) ^ L) := by rw [hK3def]; ring
    _ = _ := by rw [hmu]

/-- **Term B decays.** -/
theorem TB_decayp (κ1 : ℝ) (hκ1 : 0 ≤ κ1) (G : Grid) (Am : ℕ) (hAm : 25 * Am ≤ 8 * G.L) :
    G.KB Am * (κ1 * lam1p ^ G.L) ≤
      (G.N : ℝ) * (κ1 * (2 + 3 * √2 + 14)) * ((G.L : ℝ) + 1) ^ 3 * (max (max (lam1p / 2) μB1p) μB2p) ^ G.L := by
  set L := G.L
  set μ := max (max (lam1p / 2) μB1p) μB2p
  have h1 : lam1p / 2 ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : μB1p ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : μB2p ≤ μ := le_max_right _ _
  have hl0 : 0 ≤ lam1p := lam1_posp.le
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hN : (G.N : ℝ) = 2 ^ L := by simp [Grid.N, L]
  have hs2 : (0 : ℝ) < √2 := by positivity
  -- three pieces of KB · λ^L
  have p1 : (((L : ℝ) + 1) ^ 3 + 1) * lam1p ^ L ≤ 2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have : lam1p ^ L = 2 ^ L * (lam1p / 2) ^ L := by rw [div_pow]; field_simp
    rw [this]
    have hp : (lam1p / 2) ^ L ≤ μ ^ L := pow_le_pow_left₀ (by positivity) h1 L
    have : ((L : ℝ) + 1) ^ 3 + 1 ≤ 2 * ((L : ℝ) + 1) ^ 3 := by
      have : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := one_le_pow₀ hL1
      linarith
    exact mul_le_mul this (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity)
  have p2 : 3 * √(2 * 2 ^ Am) * G.QD * lam1p ^ L ≤ 3 * √2 * (2 ^ L * μ ^ L) := by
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
    have e : ((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L * (√2) ^ L * lam1p ^ L = 2 ^ L * μB1p ^ L := by
      simp only [μB1p]; rw [div_pow, mul_pow]
      have : (√2) ^ L * (√2) ^ L = 2 ^ L := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      field_simp; rw [← this]; ring
    have hp : μB1p ^ L ≤ μ ^ L := pow_le_pow_left₀ μB1_posp.le h2 L
    rw [hsq]
    calc 3 * (√2 * (2 : ℝ) ^ ((Am : ℝ) / 2)) * G.QD * lam1p ^ L
        ≤ 3 * (√2 * ((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L) * (√2) ^ L * lam1p ^ L := by gcongr
      _ = 3 * √2 * (((2 : ℝ) ^ ((4 : ℕ) / (25 : ℕ) : ℝ)) ^ L * (√2) ^ L * lam1p ^ L) := by ring
      _ = 3 * √2 * (2 ^ L * μB1p ^ L) := by rw [e]
      _ ≤ 3 * √2 * (2 ^ L * μ ^ L) := by gcongr
  have p3 : (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1p ^ L ≤ 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have hA : (4 : ℝ) ^ Am ≤ ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L := by
      rw [show (4 : ℝ) ^ Am = (2 : ℝ) ^ ((2 * Am : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; norm_num,
        ← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (25 : ℝ) * Am ≤ 8 * L := by exact_mod_cast hAm
      push_cast; nlinarith
    have e : ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L * lam1p ^ L = 2 ^ L * μB2p ^ L := by
      simp only [μB2p]; rw [div_pow, mul_pow]; field_simp
    have hp : μB2p ^ L ≤ μ ^ L := pow_le_pow_left₀ μB2_posp.le h3 L
    have hAm' : 8 * (Am : ℝ) + 6 ≤ 14 * ((L : ℝ) + 1) ^ 3 := by
      have : (25 : ℝ) * Am ≤ 8 * L := by exact_mod_cast hAm
      have : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 3 := by
        calc (L : ℝ) + 1 = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
          _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith
    calc (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1p ^ L ≤ 14 * ((L : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L *
          lam1p ^ L := by gcongr
      _ = 14 * ((L : ℝ) + 1) ^ 3 * (((2 : ℝ) ^ ((16 : ℕ) / (25 : ℕ) : ℝ)) ^ L * lam1p ^ L) := by ring
      _ = 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μB2p ^ L) := by rw [e]
      _ ≤ 14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by gcongr
  have hcube : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := one_le_pow₀ hL1
  have hμ0 : 0 ≤ μ := le_trans μB2_posp.le h3
  unfold Grid.KB
  rw [hN]
  have : 3 * √2 * (2 ^ L * μ ^ L) ≤ 3 * √2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) := by
    have : 0 ≤ 3 * √2 * (2 ^ L * μ ^ L) := by positivity
    nlinarith
  calc (((L : ℝ) + 1) ^ 3 + 1 + (3 * √(2 * 2 ^ Am) * G.QD + (8 * Am + 6) * 4 ^ Am)) * (κ1 * lam1p ^ L)
      = κ1 * ((((L : ℝ) + 1) ^ 3 + 1) * lam1p ^ L + 3 * √(2 * 2 ^ Am) * G.QD * lam1p ^ L +
          (8 * (Am : ℝ) + 6) * 4 ^ Am * lam1p ^ L) := by ring
    _ ≤ κ1 * (2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) + 3 * √2 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L) +
          14 * ((L : ℝ) + 1) ^ 3 * (2 ^ L * μ ^ L)) := by
        apply mul_le_mul_of_nonneg_left _ hκ1; linarith
    _ = _ := by ring

end E5

namespace E5

open Real Finset ArithmeticFunction

noncomputable def g3p : ℝ := ρTp * lam1p ^ 2
noncomputable def μBp : ℝ := max (max (lam1p / 2) μB1p) μB2p
noncomputable def γ3p : ℝ :=
  max (max (μAp ^ (1 / (6 : ℝ))) (μCp ^ (1 / (3 : ℝ)))) (max μBp (max γPp (max (√g3p) ρ33p)))

lemma g3_posp : 0 < g3p := by unfold g3p; have := ρT_posp; have := lam1_posp; positivity
lemma g3_ltp : g3p < 1 := ρT_lamp

lemma rpow_frac_lt_onep (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (k : ℝ) (hk : 0 < k) : x ^ (1 / k) < 1 :=
  Real.rpow_lt_one h0 h1 (by positivity)

lemma μB_ltp : μBp < 1 := by
  unfold μBp
  exact max_lt (max_lt (by have := lam1_lt_twop; linarith) μB1_ltp) μB2_ltp

lemma γ3_ltp : γ3p < 1 := by
  unfold γ3p
  refine max_lt (max_lt (rpow_frac_lt_onep _ μA_posp.le μA_ltp 6 (by norm_num))
    (rpow_frac_lt_onep _ μC_posp.le μC_ltp 3 (by norm_num))) (max_lt μB_ltp (max_lt γP_ltp (max_lt ?_ ρ33_ltp)))
  rw [Real.sqrt_lt' one_pos]; simpa using g3_ltp

lemma γ3_posp : 0 < γ3p := lt_of_lt_of_le ρ33_posp
  ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

lemma le_γ3Ap : μAp ^ (1 / (6 : ℝ)) ≤ γ3p := (le_max_left _ _).trans (le_max_left _ _)
lemma le_γ3Cp : μCp ^ (1 / (3 : ℝ)) ≤ γ3p := (le_max_right _ _).trans (le_max_left _ _)
lemma le_γ3Bp : μBp ≤ γ3p := (le_max_left _ _).trans (le_max_right _ _)
lemma le_γ3Pp : γPp ≤ γ3p := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
lemma le_γ3gp : √g3p ≤ γ3p :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
lemma le_γ33p : ρ33p ≤ γ3p :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- `ν^L ≤ γ3p^{⌊√L⌋}` for `0 ≤ ν ≤ γ3p` -/
lemma pow_le_γ3p (ν : ℝ) (h0 : 0 ≤ ν) (h : ν ≤ γ3p) (L : ℕ) : ν ^ L ≤ γ3p ^ Nat.sqrt L := by
  have h1 : ν ≤ 1 := h.trans γ3_ltp.le
  calc ν ^ L ≤ ν ^ Nat.sqrt L := pow_le_pow_of_le_one h0 h1 (Nat.sqrt_le_self L)
    _ ≤ γ3p ^ Nat.sqrt L := pow_le_pow_left₀ h0 h _

lemma tail_sum3p (L Am : ℕ) (hL : 16 ≤ L) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∑ t ∈ Ico (Nat.sqrt L / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2)) ≤
      A * M * lam1p ^ 2 / ((1 - g3p) * √g3p) * γ3p ^ Nat.sqrt L := by
  set s := Nat.sqrt L
  set t₁ := s / 2
  have e : ∀ t ∈ Ico t₁ (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2)) = A * M * lam1p ^ 2 * g3p ^ t := by
    intro t _; unfold g3p; rw [mul_pow, pow_add, pow_mul]; ring
  rw [sum_congr rfl e, ← mul_sum]
  have hg := geom_Ico_le g3p g3_posp.le g3_ltp t₁ (Am + 1)
  have hρs : g3p ^ t₁ ≤ γ3p ^ s / √g3p := by
    have hsq : (√g3p) ^ 2 = g3p := Real.sq_sqrt g3_posp.le
    have h2t : s ≤ 2 * t₁ + 1 := by omega
    have hsg : 0 < √g3p := Real.sqrt_pos.2 g3_posp
    have hsg1 : √g3p < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using g3_ltp
    rw [le_div_iff₀ hsg]
    calc g3p ^ t₁ * √g3p = (√g3p) ^ (2 * t₁ + 1) := by rw [pow_succ, pow_mul, hsq]
      _ ≤ (√g3p) ^ s := pow_le_pow_of_le_one hsg.le hsg1.le h2t
      _ ≤ γ3p ^ s := pow_le_pow_left₀ hsg.le le_γ3gp s
  have hc : 0 ≤ A * M * lam1p ^ 2 := by have := lam1_posp; positivity
  have h1g : 0 < 1 - g3p := by linarith [g3_ltp]
  calc A * M * lam1p ^ 2 * ∑ t ∈ Ico t₁ (Am + 1), g3p ^ t ≤ A * M * lam1p ^ 2 * (g3p ^ t₁ / (1 - g3p)) :=
        mul_le_mul_of_nonneg_left hg hc
    _ ≤ A * M * lam1p ^ 2 * (γ3p ^ s / √g3p / (1 - g3p)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact div_le_div_of_nonneg_right hρs h1g.le
    _ = _ := by field_simp


end E5
