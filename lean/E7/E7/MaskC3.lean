import E7.MaskC2

/-!
# E7 / masked primes (c), part 3: the tests at scale `x` and Borel–Cantelli

At scale `x` (mask `m = (k, jX k x)`, `N = N_m`, `I = [N − N/2^{k+2}, N)`):
* class tests: for `1 ≤ q ≤ √x`, `a < q`, `|#(M ∩ (a mod q)) − #(I ∩ (a mod q))·p| < x^{5/32+ε}√(x/q+1)`;
* the `M₂` test: `M₂` = points of the odd part `T'` of the shrunk interval within radius `r − k − 2` of a centre,
  `|#M₂ − E#M₂| < E#M₂/10`;
`badC_le`: all tests at scale `x` pass except with probability `≤ 1/(x+1)²`; `ae_goodC`: almost surely they pass
for all large `x`, for every `ε = 1/(n+2)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

variable (k : ℕ)

/-- the mask at scale `x` -/
noncomputable abbrev mX (x : ℕ) : ℕ × ℕ := (k, jX k x)

/-- the left end of the top interval -/
noncomputable def Aend (x : ℕ) : ℕ := Nm (mX k x) - Nm (mX k x) / 2 ^ (k + 2)

/-- the class `a mod q` of the top interval -/
noncomputable def Iq (x q a : ℕ) : Finset ℕ := (Itop (mX k x)).filter (fun n => n % q = a % q)

/-- the shrink amount `|I|/64` -/
noncomputable def dl (x : ℕ) : ℕ := Nm (mX k x) / 2 ^ (k + 2) / 64

/-- the odd part of the shrunk top interval -/
noncomputable def Tp (x : ℕ) : Finset ℕ :=
  (Ico (Aend k x + dl k x) (Nm (mX k x) - dl k x)).filter (fun n => n % 2 = 1 % 2)

/-- a failing class test -/
noncomputable def testC1 (w ε : ℝ) (x q a : ℕ) : Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  {ω | thr ε x ((x : ℝ) / q + 1) ≤
    |GT (mX k x) (rm (mX k x) - k) (Iq k x q a) (ω (mX k x)) - (Iq k x q a).card * pIn w (mX k x) (rm (mX k x) - k)|}

/-- a failing `M₂` test -/
noncomputable def testC2 (w : ℝ) (x : ℕ) : Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  {ω | (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2) / 10 ≤
    |GT (mX k x) (rm (mX k x) - k - 2) (Tp k x) (ω (mX k x)) - (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2)|}

/-- the bad event at scale `x` -/
noncomputable def badC (w ε : ℝ) (x : ℕ) : Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) :=
  (⋃ q ∈ Icc 1 (Nat.sqrt x), ⋃ a ∈ range q, testC1 k w ε x q a) ∪ testC2 k w x

/-! ### sizes at scale `x` -/

lemma Bm_le_N (m : ℕ × ℕ) : (Bm m : ℝ) ≤ ((Nm m : ℕ) : ℝ) ^ (5 / 32 : ℝ) := by
  have h1 : Bm m ≤ 2 ^ (10 * (Lm m / 64)) := (card_le_card (B_mono _ _ (rad_le _ _))).trans (card_B_R _ _)
  have h1r : (Bm m : ℝ) ≤ (2 : ℝ) ^ ((10 * (Lm m / 64) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h1
  have h2r : (2 : ℝ) ^ ((10 * (Lm m / 64) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Lm m : ℝ) * (5 / 32)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((Lm m / 64 : ℕ) : ℝ) ≤ (Lm m : ℝ) / 64 := Nat.cast_div_le
    push_cast; linarith
  have h3r : (2 : ℝ) ^ ((Lm m : ℝ) * (5 / 32)) = ((Nm m : ℕ) : ℝ) ^ (5 / 32 : ℝ) := by
    unfold Nm; rw [Real.rpow_mul (by norm_num)]; push_cast; rw [Real.rpow_natCast]
  linarith

lemma Bball_le (m : ℕ × ℕ) (ρ : ℕ) (hρ : ρ ≤ rm m) : ((B (Nm m) (Lm m) ρ).card : ℝ) ≤ ((Nm m : ℕ) : ℝ) ^ (5 / 32 : ℝ) := by
  have : (B (Nm m) (Lm m) ρ).card ≤ Bm m := card_le_card (B_mono _ _ hρ)
  exact le_trans (by exact_mod_cast this) (Bm_le_N m)

lemma Itop_eq (x : ℕ) : Itop (mX k x) = Ico (Aend k x) (Nm (mX k x)) := rfl

lemma card_Itop_r (x : ℕ) (hL : k + 2 ≤ Lm (mX k x)) :
    ((Itop (mX k x)).card : ℝ) = (Nm (mX k x) : ℝ) / 2 ^ (k + 2) := by
  rw [card_Itop]
  have hdvd : 2 ^ (k + 2) ∣ Nm (mX k x) := pow_dvd_pow 2 hL
  rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring

lemma Iq_card_le (x q a : ℕ) (hq : 1 ≤ q) (hN : Nm (mX k x) ≤ x) :
    ((Iq k x q a).card : ℝ) ≤ (x : ℝ) / q + 2 := by
  have h := class_count q (Aend k x) (Nm (mX k x)) a hq (Nat.sub_le _ _)
  rw [abs_le] at h
  have h1 : ((Nm (mX k x) : ℝ) - (Aend k x : ℝ)) / q ≤ (x : ℝ) / q := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (Aend k x : ℝ) ≥ 0 := Nat.cast_nonneg _
    have : (Nm (mX k x) : ℝ) ≤ x := by exact_mod_cast hN
    linarith
  unfold Iq; rw [Itop_eq]; linarith [h.2]

/-- **the class test fails with probability `≤ 2 e^{−x^ε}`** -/
theorem testC1_prob (hMc : McDiarmidProd) (w : ℝ) (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ q a : ℕ, 1 ≤ q → Pm w (testC1 k w ε x q a) ≤ 2 * ENNReal.ofReal (Real.exp (-(x : ℝ) ^ ε)) := by
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ ε) atTop atTop := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_facts k, ht.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with x hsc h3 hx1 q a hq
  obtain ⟨_, hN, _, hr, _⟩ := hsc
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hT : ∀ n ∈ Iq k x q a, n < Nm (mX k x) := by
    intro n hn; unfold Iq at hn; rw [mem_filter, Itop, mem_Ico] at hn; exact hn.1.2
  have hM1 : (1 : ℝ) ≤ (x : ℝ) / q + 1 := by
    have : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
    linarith
  have hs : 0 < thr ε x ((x : ℝ) / q + 1) := by
    unfold thr
    have h1 := Real.rpow_pos_of_pos hx0 ((5 : ℝ) / 32 + ε)
    have h2 := Real.sqrt_pos.mpr (show 0 < (x : ℝ) / q + 1 by linarith)
    positivity
  refine (conc_GT_Pm hMc w hw (mX k x) _ (Iq k x q a) hT _ hs).trans ?_
  gcongr
  -- exponent
  set Bρ := ((B (Nm (mX k x)) (Lm (mX k x)) (rm (mX k x) - k)).card : ℝ)
  have hB : Bρ ≤ (x : ℝ) ^ (5 / 32 : ℝ) :=
    (Bball_le (mX k x) _ (Nat.sub_le _ _)).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num))
  have hB0 : 0 ≤ Bρ := Nat.cast_nonneg _
  have hcard := Iq_card_le k x q a hq hN
  have hX5 : 1 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := Real.one_le_rpow hx1r (by norm_num)
  have hBsq : Bρ ^ 2 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := by
    calc Bρ ^ 2 ≤ ((x : ℝ) ^ (5 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = (x : ℝ) ^ (5 / 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hV : 2 * Bρ ^ 2 * (Iq k x q a).card + 2 ≤ 6 * (x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) / q + 1) := by
    have h0 : (0 : ℝ) ≤ (Iq k x q a).card := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ (x : ℝ) / q := by positivity
    nlinarith [mul_le_mul hBsq hcard h0 (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ (5 / 16 : ℝ))]
  have hs2 : thr ε x ((x : ℝ) / q + 1) ^ 2 = (x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) ^ ε * (x : ℝ) ^ ε) * ((x : ℝ) / q + 1) := by
    unfold thr
    rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 2; push_cast; ring
  have hVpos : 0 < 2 * Bρ ^ 2 * (Iq k x q a).card + 2 := by positivity
  rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hVpos, hs2]
  have hxe : 0 < (x : ℝ) ^ ε := Real.rpow_pos_of_pos hx0 _
  calc (x : ℝ) ^ ε * (2 * Bρ ^ 2 * (Iq k x q a).card + 2) ≤ (x : ℝ) ^ ε * (6 * (x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) / q + 1)) :=
        mul_le_mul_of_nonneg_left hV hxe.le
    _ ≤ 2 * ((x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) ^ ε * (x : ℝ) ^ ε) * ((x : ℝ) / q + 1)) := by
        have : 0 ≤ (x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) / q + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg this hxe.le)]

/-- the lower bound for the inclusion probability at radius `r − k − 2` -/
lemma pIn2_ge (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk : 1 ≤ k) (x : ℕ) (hr : k + 2 ≤ rm (mX k x)) :
    4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ)))) ≤ pIn w (mX k x) (rm (mX k x) - k - 2) := by
  unfold pIn
  set y := muk w k * (((B (Nm (mX k x)) (Lm (mX k x)) (rm (mX k x) - k - 2)).card : ℝ) / Bm (mX k x))
  have hmu0 : 0 ≤ muk w k := by unfold muk; positivity
  have hmu : muk w k ≤ 1 / 4 := by
    unfold muk; rw [div_le_iff₀ (by positivity)]
    have : (4 : ℝ) ≤ 2 ^ (k + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hinner := rad_inner (Nm (mX k x)) (Lm (mX k x)) (k + 2) hr
  have hratio : ((B (Nm (mX k x)) (Lm (mX k x)) (rm (mX k x) - k - 2)).card : ℝ) / Bm (mX k x) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Bm_pos _)]
    exact_mod_cast card_le_card (B_mono _ _ (Nat.sub_le _ _) |>.trans (B_mono _ _ (Nat.sub_le _ _)))
  have hy1 : muk w k * Real.exp (-(14 * (k + 2 : ℕ))) ≤ y := by
    simp only [y]; apply mul_le_mul_of_nonneg_left _ hmu0
    have e : rm (mX k x) - k - 2 = rad (Nm (mX k x)) (Lm (mX k x)) - (k + 2) := by unfold rm; omega
    rw [e]; unfold Bm rm at *; exact hinner
  have hy0 : 0 ≤ y := le_trans (by positivity) hy1
  have hy2 : y ≤ 1 / 4 := by
    simp only [y]; calc _ ≤ muk w k * 1 := mul_le_mul_of_nonneg_left hratio hmu0
      _ ≤ 1 / 4 := by linarith
  have hexp : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have : 4 / 5 * y ≤ 1 - 1 / (1 + y) := by
    rw [show 1 - 1 / (1 + y) = y / (1 + y) by field_simp; ring, le_div_iff₀ (by linarith)]; nlinarith
  linarith

lemma Tp_card_ge (x : ℕ) (hL : k + 2 ≤ Lm (mX k x)) (hbig : 1000 ≤ (Itop (mX k x)).card) :
    (12 / 25 : ℝ) * (Itop (mX k x)).card ≤ (Tp k x).card := by
  set I := (Itop (mX k x)).card
  have hI : I = Nm (mX k x) / 2 ^ (k + 2) := card_Itop _
  have hNA : Nm (mX k x) - Aend k x = I := by
    rw [hI]; unfold Aend; have := Nat.div_le_self (Nm (mX k x)) (2 ^ (k + 2)); omega
  have hdl : dl k x = I / 64 := by unfold dl; rw [hI]
  have hu : Aend k x + dl k x ≤ Nm (mX k x) - dl k x := by
    have : 2 * (I / 64) ≤ I := by omega
    unfold Aend at hNA ⊢; rw [hdl]; omega
  have h := class_count 2 (Aend k x + dl k x) (Nm (mX k x) - dl k x) 1 (by norm_num) hu
  rw [abs_le] at h
  have hlen : ((Nm (mX k x) - dl k x : ℕ) : ℝ) - ((Aend k x + dl k x : ℕ) : ℝ) ≥ (31 / 32 : ℝ) * I - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    have e1 : (Nm (mX k x) : ℝ) - (Aend k x : ℝ) = I := by
      rw [← hNA, Nat.cast_sub (by unfold Aend; omega)]
    have e2 : (dl k x : ℝ) ≤ (I : ℝ) / 64 := by rw [hdl]; exact Nat.cast_div_le
    linarith
  unfold Tp
  have hI0 : (1000 : ℝ) ≤ I := by exact_mod_cast hbig
  rw [Nat.cast_add] at hlen
  push_cast at h
  norm_num only [Nat.one_mod]
  linarith [h.1]

end E7.Mask
