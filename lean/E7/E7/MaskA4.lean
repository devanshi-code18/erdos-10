import E7.MaskA3

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (a): assembly (Borel–Cantelli)
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

open Classical in
/-- inner-ball points of the top interval are exceptions -/
theorem exc_ge (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (m : ℕ × ℕ) (hk1 : 1 ≤ m.1) (hj : 1 ≤ m.2) (hkL : m.1 + 3 ≤ Lm m)
    (hkr : m.1 ≤ rm m) (x : ℕ) (hx : Nm m ≤ x) :
    (((Itop m).filter (fun n => inner m (ω m) n)).card : ℝ) ≤ Eexc (Psurv ω) m.1 x := by
  classical
  unfold Eexc
  norm_cast
  apply card_le_card
  intro n hn
  rw [mem_filter, Itop, mem_Ico] at hn
  obtain ⟨⟨hn1, hn2⟩, c, hc, hB⟩ := hn
  have hN8 : 8 ≤ Nm m := by
    unfold Nm; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Lm m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : Nm m / 2 ^ (m.1 + 2) ≤ Nm m / 4 := Nat.div_le_div_left
    (by calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m.1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
  have hq : Nm m / 4 * 4 ≤ Nm m := Nat.div_mul_le_self _ _
  rw [mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro ⟨p, ⟨hp, hpd⟩, hpn, hw⟩
  apply hpd
  have hex := exception_of_inner (Lm m) m.1 (rm m) n (n - p) c hkL hkr hn1 hn2 hB (Nat.sub_le _ _) hw
  rw [Nat.sub_sub_self hpn] at hex
  exact ⟨m, ⟨hk1, hj, hex.1, hex.2.1⟩, c, hc, hex.2.2⟩

/-- the constant `y_k = μ_k e^{−14k}` -/
noncomputable def yk (w : ℝ) (k : ℕ) : ℝ := muk w k * Real.exp (-(14 * k))

/-- the threshold `s_m = |I_m| y_k / 4` -/
noncomputable def sm (w : ℝ) (m : ℕ × ℕ) : ℝ := ((Itop m).card : ℝ) * yk w m.1 / 4

/-- the start index `j₁ = 128(k+1)` -/
def j1 (k : ℕ) : ℕ := 128 * (k + 1)

lemma Lm_ge (k j : ℕ) : (k + 3) * j ≤ Lm (k, j) := by unfold Lm; simp

lemma rm_ge (k j : ℕ) (hj : j1 k ≤ j) : k + 1 ≤ rm (k, j) ∧ k + 3 ≤ Lm (k, j) := by
  have hL := Lm_ge k j
  have hL' : 64 * (2 * k + 2) ≤ Lm (k, j) := by unfold j1 at hj; nlinarith
  have hR : 2 * k + 2 ≤ Lm (k, j) / 64 := by omega
  have := rad_gt (Nm (k, j)) (Lm (k, j)) (by omega)
  unfold rm; constructor <;> omega

/-- the bad-event probability bound for `j ≥ j₁` -/
theorem bad_le (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (k : ℕ) (hk : 1 ≤ k) (j : ℕ)
    (hj : j1 k ≤ j) :
    maskLaw w (k, j) {x | cnt (k, j) x ≤ sm w (k, j)} ≤
      ENNReal.ofReal (2 ^ (2 * k + 8) / yk w k ^ 2 * (1 / 4 : ℝ) ^ j) := by
  obtain ⟨hr, hkL⟩ := rm_ge k j hj
  have hL4 : 4 * j ≤ Lm (k, j) := le_trans (Nat.mul_le_mul_right j (by omega)) (Lm_ge k j)
  set m : ℕ × ℕ := (k, j)
  set E := ∫ x, cnt m x ∂(maskLaw w m)
  have hE := expect_cnt w hw0.le hw1 m (by show k ≤ rm m; omega)
  have hy : 0 < yk w k := by unfold yk muk; positivity
  -- `|I| = 2^{L−k−2}`
  obtain ⟨a, ha⟩ : ∃ a, Lm m = k + 2 + a := ⟨Lm m - k - 2, by omega⟩
  have hI : (Itop m).card = 2 ^ a := by
    rw [card_Itop]; simp only [m]; unfold Nm; rw [ha, pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  have hIr : ((Itop m).card : ℝ) = 2 ^ a := by rw [hI]; push_cast; rfl
  have hNr : (Nm m : ℝ) = 2 ^ (k + 2) * 2 ^ a := by unfold Nm; rw [ha, pow_add]; push_cast; ring
  have hs : sm w m < E := by
    unfold sm; simp only [m] at hE ⊢; rw [hIr] at hE ⊢; unfold yk at *
    have : (0:ℝ) < 2 ^ a * (muk w k * Real.exp (-(14 * k))) := by unfold muk; positivity
    linarith
  have hc := cnt_conc hMc w m (sm w m) hs
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  -- exponent bound
  have hEs : ((Itop m).card : ℝ) * yk w k / 4 ≤ E - sm w m := by
    unfold sm; simp only [m] at hE ⊢; unfold yk at *; linarith
  have hBm : ((Bm m : ℝ)) ^ 2 * 4 ^ j ≤ Nm m := by
    have h1 := card_B_R (Nm m) (Lm m)
    have h2 : Bm m ≤ 2 ^ (10 * (Lm m / 64)) :=
      (card_le_card (B_mono _ _ (rad_le _ _))).trans h1
    have h3 : 20 * (Lm m / 64) + 2 * j ≤ Lm m := by omega
    have h4 : Bm m ^ 2 * 4 ^ j ≤ Nm m := by
      calc Bm m ^ 2 * 4 ^ j ≤ (2 ^ (10 * (Lm m / 64))) ^ 2 * 2 ^ (2 * j) := by
            rw [pow_mul 2 2 j]; norm_num; exact Nat.pow_le_pow_left h2 2
        _ = 2 ^ (20 * (Lm m / 64) + 2 * j) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ Nm m := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h4
  have hBpos : (0 : ℝ) < Bm m := by exact_mod_cast Bm_pos m
  have hNpos : (0 : ℝ) < Nm m := by positivity
  set X := 2 * (E - sm w m) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2)
  have hXpos : 0 < X := by
    have : 0 < E - sm w m := by linarith
    positivity
  have hexp : Real.exp (-2 * (E - sm w m) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2)) ≤ 1 / X := by
    rw [show -2 * (E - sm w m) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2) = -X by simp only [X]; ring, Real.exp_neg]
    rw [one_div]; apply inv_anti₀ hXpos
    linarith [Real.add_one_le_exp X]
  refine hexp.trans ?_
  -- `1/X ≤ 2^{2k+8}/y² · 4^{−j}`
  have hX : 2 * ((2 : ℝ) ^ a * yk w k / 4) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2) ≤ X := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h0 : 0 ≤ (2 : ℝ) ^ a * yk w k / 4 := by positivity
    rw [hIr] at hEs
    nlinarith [pow_le_pow_left₀ h0 hEs 2]
  rw [div_le_iff₀ hXpos]
  have hpos2 : 0 < 2 * ((2 : ℝ) ^ a * yk w k / 4) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2) := by positivity
  calc (1 : ℝ) = (2 ^ (2 * k + 8) / yk w k ^ 2 * (1 / 4 : ℝ) ^ j) *
        (2 * ((2 : ℝ) ^ a * yk w k / 4) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2)) *
        (((Nm m : ℝ) * (Bm m : ℝ) ^ 2) / (2 ^ (2 * k + 8) * (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ a) ^ 2 / 8)) := by
        field_simp; norm_num
    _ ≤ (2 ^ (2 * k + 8) / yk w k ^ 2 * (1 / 4 : ℝ) ^ j) *
        (2 * ((2 : ℝ) ^ a * yk w k / 4) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        have h4 : (4 : ℝ) ^ j * (1 / 4) ^ j = 1 := by rw [← mul_pow]; norm_num
        have hq : (0 : ℝ) < (1 / 4) ^ j := by positivity
        have hB2 : (Bm m : ℝ) ^ 2 ≤ (Nm m : ℝ) * (1 / 4) ^ j := by
          have := mul_le_mul_of_nonneg_right hBm hq.le
          rw [mul_assoc, h4, mul_one] at this; exact this
        have h22 : (2 : ℝ) ^ (2 * k + 8) * ((2 : ℝ) ^ a) ^ 2 / 8 = 2 * ((Nm m : ℝ) * (Nm m : ℝ)) := by
          rw [hNr, show 2 * k + 8 = (k + 2) + (k + 2) + 4 by ring, pow_add, pow_add]; ring
        calc (Nm m : ℝ) * (Bm m : ℝ) ^ 2 ≤ (Nm m : ℝ) * ((Nm m : ℝ) * (1 / 4) ^ j) :=
              mul_le_mul_of_nonneg_left hB2 hNpos.le
          _ ≤ 2 * ((Nm m : ℝ) * (Nm m : ℝ)) * (1 / 4) ^ j := by nlinarith
          _ = 2 ^ (2 * k + 8) * (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ a) ^ 2 / 8 := by
              rw [← h22]; ring
    _ ≤ (2 ^ (2 * k + 8) / yk w k ^ 2 * (1 / 4 : ℝ) ^ j) * X := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hX (by positivity)

lemma Nm_ge (k i : ℕ) : i < Nm (k, i) := by
  have h1 : i ≤ Lm (k, i) := le_trans (Nat.le_mul_of_pos_left i (by omega)) (Lm_ge k i)
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) h1)

lemma Nm_succ (k i : ℕ) : Nm (k, i + 1) = Nm (k, i) * 2 ^ (k + 3) := by
  unfold Nm Lm; simp only; rw [← pow_add]; congr 1; ring

/-- **Proposition `prop:barriers-maskedprimes` (a)**, modulo McDiarmid: for every fixed `k ≥ 1`, almost surely
`E_k^{𝒫'}(x) ≥ ω e^{−14k} x/2^{3k+8}` for all large `x` -/
theorem masked_a (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(Pm w), ∃ x0 : ℕ, ∀ x ≥ x0,
      w * Real.exp (-(14 * k)) / 2 ^ (3 * k + 8) * x ≤ Eexc (Psurv ω) k x := by
  set C := 2 ^ (2 * k + 8) / yk w k ^ 2
  have hy : 0 < yk w k := by unfold yk muk; positivity
  have hC : 0 ≤ C := by positivity
  set bad : ℕ → Set (∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) := fun j =>
    {ω | cnt (k, j + j1 k) (ω (k, j + j1 k)) ≤ sm w (k, j + j1 k)}
  have hP : ∀ j, Pm w (bad j) ≤ ENNReal.ofReal (C * (1 / 4 : ℝ) ^ (j + j1 k)) := by
    intro j
    have hmp := measurePreserving_eval_infinitePi (μ := fun m => maskLaw w m) (k, j + j1 k)
    have := hmp.measure_preimage (s := {x | cnt (k, j + j1 k) x ≤ sm w (k, j + j1 k)})
      (measurableSet_any _).nullMeasurableSet
    unfold Pm
    rw [show bad j = Function.eval (k, j + j1 k) ⁻¹' {x | cnt (k, j + j1 k) x ≤ sm w (k, j + j1 k)} from rfl, this]
    exact bad_le hMc w hw0 hw1 k hk (j + j1 k) (by omega)
  have hsum : Summable (fun j : ℕ => C * (1 / 4 : ℝ) ^ (j + j1 k)) := by
    simp_rw [pow_add]
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left _
  have htsum : (∑' j, Pm w (bad j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hP)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hω
  refine ⟨Nm (k, J + j1 k), fun x hx => ?_⟩
  classical
  set jj := Nat.findGreatest (fun i => Nm (k, i) ≤ x) x
  have hi0 : J + j1 k ≤ x := le_trans (Nm_ge k _).le hx
  have hle : J + j1 k ≤ jj := Nat.le_findGreatest hi0 hx
  have hspec : Nm (k, jj) ≤ x := Nat.findGreatest_spec (P := fun i => Nm (k, i) ≤ x) hi0 hx
  have hnext : x < Nm (k, jj + 1) := by
    by_cases h : jj + 1 ≤ x
    · have := Nat.findGreatest_is_greatest (P := fun i => Nm (k, i) ≤ x) (Nat.lt_succ_self jj) h
      push_neg at this; exact this
    · push_neg at h; exact lt_trans (by omega) (Nm_ge k (jj + 1))
  have hjj : jj - j1 k + j1 k = jj := by omega
  have hgood := hJ (jj - j1 k) (by omega)
  simp only [bad, Set.mem_setOf_eq, not_le] at hgood
  rw [hjj] at hgood
  obtain ⟨hr, hkL⟩ := rm_ge k jj (by omega)
  have hexc := exc_ge ω (k, jj) hk (by unfold j1 at hle; simp only; omega) hkL (by simp only; omega) x hspec
  rw [← cnt_eq] at hexc
  -- numerics
  obtain ⟨a, ha⟩ : ∃ a, Lm (k, jj) = k + 2 + a := ⟨Lm (k, jj) - k - 2, by omega⟩
  have hI : ((Itop (k, jj)).card : ℝ) = 2 ^ a := by
    rw [card_Itop]; unfold Nm; simp only; rw [ha, pow_add, Nat.mul_div_cancel_left _ (by positivity)]; push_cast; rfl
  have hN : (Nm (k, jj) : ℝ) = 2 ^ (k + 2) * 2 ^ a := by unfold Nm; rw [ha, pow_add]; push_cast; ring
  have hx' : (x : ℝ) < 2 ^ (k + 2) * 2 ^ a * 2 ^ (k + 3) := by
    rw [← hN]; rw [Nm_succ] at hnext; exact_mod_cast hnext
  have hsm : sm w (k, jj) = 2 ^ a * (w / 2 ^ (k + 1) * Real.exp (-(14 * k))) / 4 := by
    unfold sm yk muk; rw [hI]
  rw [hsm] at hgood
  have hE : (0 : ℝ) < Real.exp (-(14 * k)) := Real.exp_pos _
  have key : w * Real.exp (-(14 * k)) / 2 ^ (3 * k + 8) * x ≤
      2 ^ a * (w / 2 ^ (k + 1) * Real.exp (-(14 * k))) / 4 := by
    have h3 : (2 : ℝ) ^ (3 * k + 8) = 2 ^ (k + 2) * 2 ^ (k + 3) * 2 ^ (k + 1) * 4 := by
      ring
    rw [h3]
    have hpos : (0 : ℝ) < 2 ^ (k + 2) * 2 ^ (k + 3) * 2 ^ (k + 1) * 4 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hwE : 0 < w * Real.exp (-(14 * k)) := by positivity
    have : w * Real.exp (-(14 * k)) * x ≤ w * Real.exp (-(14 * k)) * (2 ^ (k + 2) * 2 ^ a * 2 ^ (k + 3)) :=
      mul_le_mul_of_nonneg_left hx'.le hwE.le
    have e : 2 ^ a * (w / 2 ^ (k + 1) * Real.exp (-(14 * k))) / 4 * (2 ^ (k + 2) * 2 ^ (k + 3) * 2 ^ (k + 1) * 4) =
        w * Real.exp (-(14 * k)) * (2 ^ (k + 2) * 2 ^ a * 2 ^ (k + 3)) := by field_simp
    rw [e]; exact this
  have hfin := lt_of_lt_of_le hgood hexc
  linarith

end E7.Mask
