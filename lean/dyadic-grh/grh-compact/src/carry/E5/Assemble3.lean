import E5.Assemble2

/-!
# Assembly III: decay bookkeeping and Theorem 6.14 (version A′) for real tilts
-/

namespace E5

open Real Finset ArithmeticFunction

lemma lamSl_pos : 0 < lamSl := by rw [lamSl_val]; norm_num
lemma lamSl_pow5 : lamSl ^ 5 < 2 := by rw [lamSl_val]; norm_num
lemma lamSl_pow4 : lamSl ^ 4 < 2 := by rw [lamSl_val]; norm_num

lemma sqrt2_lt : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma sqrt2_gt : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num

noncomputable def ρ1 : ℝ := lamSl * (2 : ℝ) ^ (-(1 / 5 : ℝ))
noncomputable def ρg : ℝ := lamSl ^ 2 / √2
noncomputable def ρp : ℝ := √2 * rho4max ^ 2
noncomputable def ρ3 : ℝ := √2 * q₁
noncomputable def γ : ℝ := max (max ρ1 (√ρg)) (max ρp ρ3)

lemma ρ1_pos : 0 < ρ1 := by unfold ρ1; have := lamSl_pos; positivity
lemma ρ1_lt : ρ1 < 1 := by
  unfold ρ1
  have h5 : lamSl < (2 : ℝ) ^ (1 / 5 : ℝ) := by
    have e : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [e]; exact lamSl_pow5
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact h5
lemma ρg_pos : 0 < ρg := by unfold ρg; have := lamSl_pos; positivity
lemma ρg_lt : ρg < 1 := by
  unfold ρg
  rw [div_lt_one (by positivity), Real.lt_sqrt (by positivity)]
  rw [← pow_mul]; exact lamSl_pow4
lemma ρp_pos : 0 < ρp := by unfold ρp; have := rho4max_pos; positivity
lemma ρp_lt : ρp < 1 := by
  unfold ρp; rw [rho4max_sq]
  have h : (1 - 2 * q₁ * (1 - q₁)) < 2 / 3 := by simp only [q₁]; norm_num
  have h0 : 0 < (1 - 2 * q₁ * (1 - q₁)) := by simp only [q₁]; norm_num
  nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
lemma ρ3_pos : 0 < ρ3 := by unfold ρ3 q₁; positivity
lemma ρ3_lt : ρ3 < 1 := by unfold ρ3 q₁; nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]

lemma γ_pos : 0 < γ := lt_of_lt_of_le ρ1_pos ((le_max_left _ _).trans (le_max_left _ _))
lemma γ_lt : γ < 1 := by
  unfold γ
  have : √ρg < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ρg_lt
  exact max_lt (max_lt ρ1_lt this) (max_lt ρp_lt ρ3_lt)
lemma le_γ1 : ρ1 ≤ γ := (le_max_left _ _).trans (le_max_left _ _)
lemma le_γg : √ρg ≤ γ := (le_max_right _ _).trans (le_max_left _ _)
lemma le_γp : ρp ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
lemma le_γ3 : ρ3 ≤ γ := (le_max_right _ _).trans (le_max_right _ _)

lemma lam_E45 (L : ℕ) : lamSl ^ L * E45 L = 2 ^ L * ρ1 ^ L := by
  unfold ρ1 E45
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 5 : ℝ))), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast 2 L]
  rw [show (2 : ℝ) ^ (4 / 5 * (L : ℝ)) = 2 ^ (L : ℝ) * 2 ^ (-(1 / 5 : ℝ) * L) by
    rw [← Real.rpow_add (by norm_num)]; ring_nf]
  ring

lemma tail_sum_le (L : ℕ) (hL : 16 ≤ L) (M : ℝ) (hM : 0 ≤ M) :
    ∑ t ∈ Ico (Nat.sqrt L / 2) (2 * L / 5 + 1), √2 * (√2)⁻¹ ^ t * (M * lamSl ^ (2 * t + 2)) ≤
      √2 * M * lamSl ^ 2 / ((1 - ρg) * √ρg) * γ ^ Nat.sqrt L := by
  set s := Nat.sqrt L
  set t₁ := s / 2
  have e : ∀ t ∈ Ico t₁ (2 * L / 5 + 1), √2 * (√2)⁻¹ ^ t * (M * lamSl ^ (2 * t + 2)) =
      √2 * M * lamSl ^ 2 * ρg ^ t := by
    intro t _; unfold ρg
    rw [div_pow, pow_add, pow_mul, inv_pow]; field_simp
  rw [sum_congr rfl e, ← mul_sum]
  have hg := geom_Ico_le ρg ρg_pos.le ρg_lt t₁ (2 * L / 5 + 1)
  have hρs : ρg ^ t₁ ≤ γ ^ s / √ρg := by
    have hsq : (√ρg) ^ 2 = ρg := Real.sq_sqrt ρg_pos.le
    have h2t : s ≤ 2 * t₁ + 1 := by omega
    have hsg : 0 < √ρg := Real.sqrt_pos.2 ρg_pos
    have hsg1 : √ρg < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ρg_lt
    rw [le_div_iff₀ hsg]
    calc ρg ^ t₁ * √ρg = (√ρg) ^ (2 * t₁ + 1) := by rw [pow_succ, pow_mul, hsq]
      _ ≤ (√ρg) ^ s := pow_le_pow_of_le_one hsg.le hsg1.le h2t
      _ ≤ γ ^ s := pow_le_pow_left₀ hsg.le le_γg s
  have hc : 0 ≤ √2 * M * lamSl ^ 2 := by have := lamSl_pos; positivity
  have h1g : 0 < 1 - ρg := by linarith [ρg_lt]
  calc √2 * M * lamSl ^ 2 * ∑ t ∈ Ico t₁ (2 * L / 5 + 1), ρg ^ t ≤ √2 * M * lamSl ^ 2 * (ρg ^ t₁ / (1 - ρg)) :=
        mul_le_mul_of_nonneg_left hg hc
    _ ≤ √2 * M * lamSl ^ 2 * (γ ^ s / √ρg / (1 - ρg)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact div_le_div_of_nonneg_right hρs h1g.le
    _ = _ := by field_simp

/-- **Weighted PNT on the A′ window** with decay `(L+1)^4 γ^{⌊√L⌋}`. -/
theorem weighted_pnt (hG : LemmaG) (hV : VaughanMinor) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 16 ≤ L → ∀ q : ℝ, 1 - q₁ ≤ q → q ≤ q₁ →
      |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| ≤
        C * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ Nat.sqrt L := by
  obtain ⟨K, hK0, hK⟩ := step1 hG hV
  obtain ⟨κ, hκ⟩ := window_bound PSl _ _ _ _ certSl_ok ⟨rfl, rfl⟩
  have hκ' : ∀ q : ℝ, 1 - q₁ ≤ q → q ≤ q₁ → ∀ b : ℕ, Bsum q 1 b 0 ≤ κ * lamSl ^ b := by
    intro q h1 h2 b
    exact hκ q (by rw [q₁_PSl]; exact h1) (by rw [q₁_PSl]; exact h2) b 0 le_rfl one_pos
  set M : ℝ := (2 ^ PSl.m : ℕ) * ((hMax HSl : ℝ) / hMin HSl)
  have hM : 0 ≤ M := by positivity
  set C₁ := |κ * K| + 1 / rho4max ^ 2 + √2 * M * lamSl ^ 2 / ((1 - ρg) * √ρg)
  have hC₁ : 0 ≤ C₁ := by
    have h1g : 0 < 1 - ρg := by linarith [ρg_lt]
    have := rho4max_pos; have := ρg_pos; have := lamSl_pos
    positivity
  refine ⟨C₁, hC₁, fun L hL q hlo hhi => ?_⟩
  have hraw := weighted_raw K hK κ hκ' L hL q hlo hhi
  set s := Nat.sqrt L
  have hsL : s ≤ L := Nat.sqrt_le_self L
  have hL1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hγ0 := γ_pos
  have hN : (0 : ℝ) < 2 ^ L := by positivity
  -- term 1
  have t1 : κ * lamSl ^ L * (K * E45 L * L ^ 4) ≤ 2 ^ L * (|κ * K| * ((L : ℝ) + 1) ^ 4 * γ ^ s) := by
    have e : κ * lamSl ^ L * (K * E45 L * L ^ 4) = 2 ^ L * ((κ * K) * (L : ℝ) ^ 4 * ρ1 ^ L) := by
      rw [show κ * lamSl ^ L * (K * E45 L * L ^ 4) = (κ * K) * L ^ 4 * (lamSl ^ L * E45 L) by ring, lam_E45]
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hN.le
    have h1 : (κ * K) * (L : ℝ) ^ 4 * ρ1 ^ L ≤ |κ * K| * (L : ℝ) ^ 4 * ρ1 ^ L := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ρ1_pos.le _)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : ρ1 ^ L ≤ γ ^ s :=
      (pow_le_pow_of_le_one ρ1_pos.le ρ1_lt.le hsL).trans (pow_le_pow_left₀ ρ1_pos.le le_γ1 s)
    have h3 : (L : ℝ) ^ 4 ≤ ((L : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    refine h1.trans ?_
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact mul_le_mul h3 h2 (pow_nonneg ρ1_pos.le _) (by positivity)
  -- term 2a
  have t2 : 2 ^ (Nat.sqrt L / 2) * rho4 q ^ ((L - 1) / (Nat.sqrt L / 2)) ≤
      1 / rho4max ^ 2 * ((L : ℝ) + 1) ^ 4 * γ ^ s := by
    refine (decay_point hlo hhi L hL).trans ?_
    have := rho4max_pos
    rw [div_eq_mul_one_div, mul_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ρp ^ s ≤ γ ^ s := pow_le_pow_left₀ ρp_pos.le le_γp s
      _ = 1 * γ ^ s := (one_mul _).symm
      _ ≤ ((L : ℝ) + 1) ^ 4 * γ ^ s := mul_le_mul_of_nonneg_right hL1 (by positivity)
  -- term 2b
  have t3 := tail_sum_le L hL M hM
  have t3' : ∑ t ∈ Ico (Nat.sqrt L / 2) (2 * L / 5 + 1), √2 * (√2)⁻¹ ^ t *
      ((2 ^ PSl.m : ℕ) * ((hMax HSl : ℝ) / hMin HSl) * lamSl ^ (2 * t + 2)) ≤
      √2 * M * lamSl ^ 2 / ((1 - ρg) * √ρg) * ((L : ℝ) + 1) ^ 4 * γ ^ s := by
    set X := √2 * M * lamSl ^ 2 / ((1 - ρg) * √ρg)
    have hX : 0 ≤ X := by
      have h1g : 0 < 1 - ρg := by linarith [ρg_lt]
      have := ρg_pos; have := lamSl_pos; positivity
    calc _ ≤ X * γ ^ s := t3
      _ = X * (1 * γ ^ s) := by ring
      _ ≤ X * (((L : ℝ) + 1) ^ 4 * γ ^ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 (by positivity)) hX
      _ = X * ((L : ℝ) + 1) ^ 4 * γ ^ s := by ring
  refine hraw.trans ?_
  calc κ * lamSl ^ L * (K * E45 L * L ^ 4) + 2 ^ L * (2 ^ (Nat.sqrt L / 2) * rho4 q ^ ((L - 1) / (Nat.sqrt L / 2)) +
        ∑ t ∈ Ico (Nat.sqrt L / 2) (2 * L / 5 + 1), √2 * (√2)⁻¹ ^ t *
          ((2 ^ PSl.m : ℕ) * ((hMax HSl : ℝ) / hMin HSl) * lamSl ^ (2 * t + 2)))
      ≤ 2 ^ L * (|κ * K| * ((L : ℝ) + 1) ^ 4 * γ ^ s) + 2 ^ L * (1 / rho4max ^ 2 * ((L : ℝ) + 1) ^ 4 * γ ^ s +
          √2 * M * lamSl ^ 2 / ((1 - ρg) * √ρg) * ((L : ℝ) + 1) ^ 4 * γ ^ s) :=
        add_le_add t1 (mul_le_mul_of_nonneg_left (add_le_add t2 t3') hN.le)
    _ = C₁ * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ s := by simp only [C₁]; ring

end E5

namespace E5

open Real Finset ArithmeticFunction

lemma tiltSum_le (L : ℕ) (z : ℝ) (hz : 0 < z) : 0 ≤ tiltSum L z ∧ tiltSum L z ≤ L * (1 + z) ^ L := by
  unfold tiltSum
  constructor
  · apply sum_nonneg; intro p hp
    simp only [mem_filter] at hp
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)) (pow_nonneg hz.le _)
  · calc ∑ p ∈ (range (2 ^ L)).filter Nat.Prime, Real.log p * z ^ s2 p
        ≤ ∑ p ∈ (range (2 ^ L)).filter Nat.Prime, (L : ℝ) * z ^ s2 p := by
          apply sum_le_sum; intro p hp
          simp only [mem_filter, mem_range] at hp
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le _)
          exact log_le_L L p (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.le)
      _ ≤ ∑ n ∈ range (2 ^ L), (L : ℝ) * z ^ s2 n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by positivity)
      _ = L * (1 + z) ^ L := by rw [← mul_sum, sum_pow_s2]

/-- **Theorem 6.14, version A′** (real tilts, window `[0.46674, 0.53326]`, i.e. the certified window
`[0.46677, 0.53323]` with the paper's endpoint slack), modulo Lemma 6.13 and Vaughan's minor-arc bound. -/
theorem thm_Aprime (hG : LemmaG) (hV : VaughanMinor) : TiltPNT (46674 / 100000) (53326 / 100000) := by
  intro A hA
  obtain ⟨C, hC0, hC⟩ := weighted_pnt hG hV
  set k := ⌈A⌉₊
  obtain ⟨Cd, hCd⟩ := poly_geom_bdd γ γ_pos γ_lt (2 * k + 8)
  have hq₁ : q₁ = 53326 / 100000 := rfl
  have hCd0 : 0 ≤ Cd := le_trans (by have := γ_pos; positivity) (hCd 0)
  refine ⟨(C + 2) / (2 * (1 - q₁)) * Cd + 48 * 16 ^ A, fun L hL z hz hlo hhi => ?_⟩
  set q := z / (1 + z) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hz' : q / (1 - q) = z := by
    simp only [q]; field_simp; ring
  have hm := mainT_pos (l := q) hq0 hq1 L
  rw [hz'] at hm
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLA : 0 < (L : ℝ) ^ (-A) := Real.rpow_pos_of_pos (by linarith) _
  have hmT : mainT L z = 2 * q * (1 + z) ^ L := by unfold mainT; simp only [q]; ring
  by_cases hL16 : 16 ≤ L
  · -- the main range
    have hlo' : 1 - q₁ ≤ q := by rw [hq₁]; norm_num at hlo ⊢; linarith
    have hhi' : q ≤ q₁ := by rw [hq₁]; exact hhi
    have hw := hC L hL16 q hlo' hhi'
    have hsplit := lam_w_split hq0 hq1 L
    rw [hz'] at hsplit
    have hrel := mainT_rel hq0 hq1 L
    rw [hz'] at hrel
    obtain ⟨hP0, hP1⟩ := PPs_bound (q := q) (q₁ := q₁) (by rw [hq₁]; norm_num) (by rw [hq₁]; norm_num) hlo' hhi' L
    set s := Nat.sqrt L
    set D := (2 : ℝ) ^ L * (1 - q) ^ L
    have hD : 0 < D := by have : 0 < 1 - q := by linarith
                          positivity
    have hN : (0 : ℝ) < 2 ^ L := by positivity
    -- the prime-power part in the same shape
    have hPP : PPs q L ≤ 2 * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ s := by
      refine hP1.trans ?_
      have hsq : √((2 : ℝ) ^ L) = (√2) ^ L := by
        rw [show (2 : ℝ) ^ L = ((√2) ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
          Real.sqrt_sq (by positivity)]
      have h1 : 1 ≤ √((2 : ℝ) ^ L) := by rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
      have h2 : √((2 : ℝ) ^ L) * (2 * q₁) ^ L = 2 ^ L * ρ3 ^ L := by
        rw [hsq, ← mul_pow, ← mul_pow]; congr 1; simp only [ρ3]; ring
      have h3 : ρ3 ^ L ≤ γ ^ s :=
        (pow_le_pow_of_le_one ρ3_pos.le ρ3_lt.le (Nat.sqrt_le_self L)).trans (pow_le_pow_left₀ ρ3_pos.le le_γ3 s)
      have h4 : ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) ^ 4 := by
        have : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by
          calc (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
            _ = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have hq1p : 0 ≤ (2 * q₁) ^ L := by rw [hq₁]; positivity
      calc (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * (2 * q₁) ^ L
          ≤ (2 * √((2 : ℝ) ^ L)) * (((L : ℝ) + 1) * L) * (2 * q₁) ^ L := by
            rw [mul_assoc (√((2 : ℝ) ^ L) + 1)]
            apply mul_le_mul_of_nonneg_right _ hq1p
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (((L : ℝ) + 1) * L) * (√((2 : ℝ) ^ L) * (2 * q₁) ^ L) := by ring
        _ = 2 * (((L : ℝ) + 1) * L) * (2 ^ L * ρ3 ^ L) := by rw [h2]
        _ ≤ 2 * (((L : ℝ) + 1) ^ 4) * (2 ^ L * γ ^ s) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num))
              (mul_le_mul_of_nonneg_left h3 hN.le) (by have := ρ3_pos; positivity) (by positivity)
        _ = _ := by ring
    -- relative error
    have hdiff : D * (tiltSum L z - mainT L z) =
        (∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L) - PPs q L := by
      rw [mul_sub, ← hrel, hsplit]; ring
    have hbound : D * |tiltSum L z - mainT L z| ≤ (C + 2) * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ s := by
      have e : D * |tiltSum L z - mainT L z| = |D * (tiltSum L z - mainT L z)| := by
        rw [abs_mul, abs_of_pos hD]
      rw [e, hdiff]
      calc |(∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L) - PPs q L|
          ≤ |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| + |PPs q L| := abs_sub _ _
        _ ≤ C * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ s + 2 * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ ^ s := by
            rw [abs_of_nonneg hP0]; exact add_le_add hw hPP
        _ = _ := by ring
    -- decay: (L+1)^4 γ^s ≤ Cd L^{-A}
    have hdec : ((L : ℝ) + 1) ^ 4 * γ ^ s ≤ Cd * (L : ℝ) ^ (-A) := by
      have hLs : (L : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt L
        have : L + 1 ≤ (s + 1) * (s + 1) := this
        have : ((L + 1 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; nlinarith
      have hAk : (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ k := by
        calc (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) hA.le
          _ ≤ ((L : ℝ) + 1) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
          _ = ((L : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      have hkey : (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ ^ s) ≤ Cd := by
        calc (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ ^ s) ≤ ((L : ℝ) + 1) ^ k * (((L : ℝ) + 1) ^ 4 * γ ^ s) :=
              mul_le_mul_of_nonneg_right hAk (by have := γ_pos; positivity)
          _ = ((L : ℝ) + 1) ^ (k + 4) * γ ^ s := by ring
          _ ≤ (((s : ℝ) + 1) ^ 2) ^ (k + 4) * γ ^ s :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLs _) (by have := γ_pos; positivity)
          _ = ((s : ℝ) + 1) ^ (2 * k + 8) * γ ^ s := by rw [← pow_mul]; ring_nf
          _ ≤ Cd := hCd s
      have hLA' : (L : ℝ) ^ (-A) = 1 / (L : ℝ) ^ A := by rw [Real.rpow_neg (by linarith), one_div]
      rw [hLA', ← div_eq_mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    -- conclude
    have hNm : (2 : ℝ) ^ L = D * mainT L z / (2 * q) := by rw [hrel]; field_simp
    have h2q : 2 * (1 - q₁) ≤ 2 * q := by linarith
    have h2q0 : 0 < 2 * (1 - q₁) := by rw [hq₁]; norm_num
    have : |tiltSum L z - mainT L z| ≤ (C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ ^ s) * mainT L z := by
      have hb2 := hbound
      rw [hNm] at hb2
      rw [← mul_le_mul_iff_of_pos_left hD]
      calc D * |tiltSum L z - mainT L z| ≤ (C + 2) * (D * mainT L z / (2 * q)) * ((L : ℝ) + 1) ^ 4 * γ ^ s := hb2
        _ = D * ((C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ ^ s) * mainT L z) := by field_simp
    refine this.trans ?_
    have hg0 : 0 ≤ ((L : ℝ) + 1) ^ 4 * γ ^ s := by have := γ_pos; positivity
    calc (C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ ^ s) * mainT L z
        ≤ (C + 2) / (2 * (1 - q₁)) * (Cd * (L : ℝ) ^ (-A)) * mainT L z := by
          apply mul_le_mul_of_nonneg_right _ hm.le
          apply mul_le_mul (div_le_div_of_nonneg_left (by linarith) h2q0 h2q) hdec hg0 (by positivity)
      _ ≤ ((C + 2) / (2 * (1 - q₁)) * Cd + 48 * 16 ^ A) * (L : ℝ) ^ (-A) * mainT L z := by
          apply mul_le_mul_of_nonneg_right _ hm.le
          have : 0 ≤ 48 * 16 ^ A * (L : ℝ) ^ (-A) := by positivity
          nlinarith
  · -- small L: trivial bound
    push Not at hL16
    obtain ⟨ht0, ht1⟩ := tiltSum_le L z hz
    have h1z : 0 < (1 + z) ^ L := by positivity
    have h2q : (1 / 2 : ℝ) ≤ 2 * q := by norm_num at hlo; linarith
    have hLs : (L : ℝ) ≤ 16 := by exact_mod_cast hL16.le
    have htriv : |tiltSum L z - mainT L z| ≤ 48 * mainT L z := by
      have : tiltSum L z ≤ 32 * mainT L z := by
        rw [hmT]
        calc tiltSum L z ≤ L * (1 + z) ^ L := ht1
          _ ≤ 16 * (1 + z) ^ L := mul_le_mul_of_nonneg_right hLs h1z.le
          _ ≤ 32 * (2 * q * (1 + z) ^ L) := by nlinarith
      rw [abs_le]; constructor <;> linarith
    refine htriv.trans ?_
    apply mul_le_mul_of_nonneg_right _ hm.le
    have hA16 : (L : ℝ) ^ A ≤ 16 ^ A := Real.rpow_le_rpow (by linarith) hLs hA.le
    have : 1 ≤ 16 ^ A * (L : ℝ) ^ (-A) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    have hc : 0 ≤ (C + 2) / (2 * (1 - q₁)) * Cd * (L : ℝ) ^ (-A) := by
      have : 0 < 1 - q₁ := by rw [hq₁]; norm_num
      positivity
    nlinarith

end E5

namespace E5

/-- **Corollary 6.15 (A′ version)**, modulo Lemma 6.13 and Vaughan's minor-arc bound only. -/
theorem cor_6_15_Aprime_GRH (hG : LemmaG) (hV : VaughanMinor) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 53323 / 100000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 46677 / 100000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15_Aprime (thm_Aprime hG hV)

end E5
