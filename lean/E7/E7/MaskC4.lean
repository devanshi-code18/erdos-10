import E7.MaskC3

/-!
# E7 / masked primes (c), part 4: the `M₂` test, the union bound and Borel–Cantelli
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

variable (k : ℕ)

/-- the constant in `E#M₂ ≥ c x` -/
noncomputable def cM2 (w : ℝ) : ℝ := (12 / 25) * (1 / 2 ^ (2 * k + 5)) * (4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ)))))

lemma cM2_pos (w : ℝ) (hw : 0 < w) : 0 < cM2 k w := by unfold cM2 muk; positivity

/-- `|I| > x/2^{2k+5}` and `|I| → ∞` -/
lemma Itop_big (x : ℕ) (hL : k + 2 ≤ Lm (mX k x)) (hx : x < Nm (mX k x) * 2 ^ (k + 3)) :
    (x : ℝ) / 2 ^ (2 * k + 5) ≤ (Itop (mX k x)).card := by
  rw [card_Itop_r k x hL, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (x : ℝ) < Nm (mX k x) * 2 ^ (k + 3) := by exact_mod_cast hx
  have e : (2 : ℝ) ^ (2 * k + 5) = 2 ^ (k + 3) * 2 ^ (k + 2) := by rw [← pow_add]; congr 1; ring
  rw [e]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 2)]

/-- **the `M₂` test fails with probability `≤ 2 e^{−√x}`** -/
theorem testC2_prob (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) :
    ∀ᶠ x : ℕ in atTop, Pm w (testC2 k w x) ≤ 2 * ENNReal.ofReal (Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ))) := by
  have hc := cM2_pos k w hw0
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ (3 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_facts k, ht.eventually (eventually_ge_atTop (150 / cM2 k w ^ 2)),
    eventually_ge_atTop (1000 * 2 ^ (2 * k + 5))] with x hsc h3 hxb
  obtain ⟨_, hN, hnext, hr, hL⟩ := hsc
  have hxr : (1000 * 2 ^ (2 * k + 5) : ℝ) ≤ x := by exact_mod_cast hxb
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hxr
  have h2k : (1 : ℝ) ≤ 2 ^ (2 * k + 5) := one_le_pow₀ (by norm_num)
  have hx1000 : (1000 : ℝ) ≤ x := le_trans (by nlinarith) hxr
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hIbig := Itop_big k x (le_trans (Nat.le_succ _) hL) hnext
  have hI1000 : 1000 ≤ (Itop (mX k x)).card := by
    have : (1000 : ℝ) ≤ (Itop (mX k x)).card := by
      refine le_trans ?_ hIbig
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast this
  have hTp := Tp_card_ge k x (le_trans (Nat.le_succ _) hL) hI1000
  have hp := pIn2_ge k w hw0.le hw1 hk x hr.le
  set E₂ := ((Tp k x).card : ℝ) * pIn w (mX k x) (rm (mX k x) - k - 2)
  have hE : cM2 k w * x ≤ E₂ := by
    simp only [E₂, cM2]
    have h1 : (12 / 25 : ℝ) * (x / 2 ^ (2 * k + 5)) ≤ (Tp k x).card := le_trans (by gcongr) hTp
    have hq : 0 ≤ 4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ)))) := by unfold muk; positivity
    calc 12 / 25 * (1 / 2 ^ (2 * k + 5)) * (4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ))))) * x
        = (12 / 25 * (x / 2 ^ (2 * k + 5))) * (4 / 5 * (muk w k * Real.exp (-(14 * (k + 2 : ℕ))))) := by ring
      _ ≤ (Tp k x).card * pIn w (mX k x) (rm (mX k x) - k - 2) := mul_le_mul h1 hp hq (Nat.cast_nonneg _)
  have hE0 : 0 < E₂ := lt_of_lt_of_le (by positivity) hE
  have hT : ∀ n ∈ Tp k x, n < Nm (mX k x) := by
    intro n hn; unfold Tp at hn; rw [mem_filter, mem_Ico] at hn
    exact lt_of_lt_of_le hn.1.2 (Nat.sub_le _ _)
  refine (conc_GT_Pm hMc w hw0.le (mX k x) _ (Tp k x) hT (E₂ / 10) (by positivity)).trans ?_
  gcongr
  -- exponent
  set Bρ := ((B (Nm (mX k x)) (Lm (mX k x)) (rm (mX k x) - k - 2)).card : ℝ)
  have hB : Bρ ≤ (x : ℝ) ^ (5 / 32 : ℝ) := (Bball_le (mX k x) _ (by unfold mX; omega)).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num))
  have hB0 : 0 ≤ Bρ := Nat.cast_nonneg _
  have hBsq : Bρ ^ 2 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := by
    calc Bρ ^ 2 ≤ ((x : ℝ) ^ (5 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = (x : ℝ) ^ (5 / 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hTx : ((Tp k x).card : ℝ) ≤ x := by
    have : (Tp k x).card ≤ x := by
      calc (Tp k x).card ≤ (range (Nm (mX k x))).card := card_le_card (fun n hn => mem_range.mpr (hT n hn))
        _ = Nm (mX k x) := card_range _
        _ ≤ x := hN
    exact_mod_cast this
  have hX5 : 1 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hV : 2 * Bρ ^ 2 * (Tp k x).card + 2 ≤ 3 * ((x : ℝ) ^ (5 / 16 : ℝ) * x) := by
    have hm := mul_le_mul hBsq hTx (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ (5 / 16 : ℝ))
    have hxx : 2 ≤ (x : ℝ) ^ (5 / 16 : ℝ) * x := by nlinarith
    nlinarith
  have hVpos : 0 < 2 * Bρ ^ 2 * (Tp k x).card + 2 := by positivity
  rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hVpos]
  -- `x^{1/2} · 3 x^{21/16} ≤ 2 (cx/10)²` from `x^{3/16} ≥ 150/c²`
  have hsplit : (x : ℝ) ^ (1 / 2 : ℝ) * ((x : ℝ) ^ (5 / 16 : ℝ) * x) * (x : ℝ) ^ (3 / 16 : ℝ) = x ^ 2 := by
    rw [show (x : ℝ) ^ 2 = (x : ℝ) ^ ((1 / 2 : ℝ) + 5 / 16 + 1 + 3 / 16) by
      rw [show (1 / 2 : ℝ) + 5 / 16 + 1 + 3 / 16 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]; ring
  have hc2 : 0 < cM2 k w ^ 2 := by positivity
  have h3' : 150 ≤ cM2 k w ^ 2 * (x : ℝ) ^ (3 / 16 : ℝ) := by
    rw [div_le_iff₀ hc2] at h3; linarith
  have hY : 0 < (x : ℝ) ^ (1 / 2 : ℝ) * ((x : ℝ) ^ (5 / 16 : ℝ) * x) := by positivity
  have key : (x : ℝ) ^ (1 / 2 : ℝ) * (3 * ((x : ℝ) ^ (5 / 16 : ℝ) * x)) ≤ 2 * (cM2 k w * x / 10) ^ 2 := by
    have : 150 * ((x : ℝ) ^ (1 / 2 : ℝ) * ((x : ℝ) ^ (5 / 16 : ℝ) * x)) ≤ cM2 k w ^ 2 * (x : ℝ) ^ 2 := by
      rw [← hsplit]; nlinarith [mul_le_mul_of_nonneg_left h3' hY.le]
    nlinarith
  have hE10 : cM2 k w * x / 10 ≤ E₂ / 10 := by linarith
  calc (x : ℝ) ^ (1 / 2 : ℝ) * (2 * Bρ ^ 2 * (Tp k x).card + 2)
      ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (3 * ((x : ℝ) ^ (5 / 16 : ℝ) * x)) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ 2 * (cM2 k w * x / 10) ^ 2 := key
    _ ≤ 2 * (E₂ / 10) ^ 2 := by gcongr

/-- **the union bound at scale `x`** -/
theorem badC_le (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    ∀ᶠ x : ℕ in atTop, Pm w (badC k w ε x) ≤ ENNReal.ofReal (1 / ((x : ℝ) + 1) ^ 2) := by
  filter_upwards [testC1_prob k hMc w hw0.le ε hε, testC2_prob k hMc w hw0 hw1 hk, exp_small ε hε,
    eventually_ge_atTop 1] with x h1 h2 hexp hx1
  set E := ENNReal.ofReal (Real.exp (-(x : ℝ) ^ ε))
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have h2' : Pm w (testC2 k w x) ≤ 2 * E := by
    have hle : ENNReal.ofReal (Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ))) ≤ E :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hx1r hε2)))
    calc _ ≤ 2 * ENNReal.ofReal (Real.exp (-(x : ℝ) ^ (1 / 2 : ℝ))) := h2
      _ ≤ 2 * E := by gcongr
  unfold badC
  refine (measure_union_le _ _).trans ?_
  have hA : Pm w (⋃ q ∈ Icc 1 (Nat.sqrt x), ⋃ a ∈ range q, testC1 k w ε x q a) ≤ (x : ℝ≥0∞) * (2 * E) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ q ∈ Icc 1 (Nat.sqrt x), Pm w (⋃ a ∈ range q, testC1 k w ε x q a)
        ≤ ∑ q ∈ Icc 1 (Nat.sqrt x), (Nat.sqrt x : ℝ≥0∞) * (2 * E) := by
          apply sum_le_sum; intro q hq
          rw [mem_Icc] at hq
          refine (measure_biUnion_finset_le _ _).trans ?_
          calc ∑ a ∈ range q, Pm w (testC1 k w ε x q a) ≤ ∑ _a ∈ range q, 2 * E :=
                sum_le_sum (fun a _ => h1 q a hq.1)
            _ = (q : ℝ≥0∞) * (2 * E) := by rw [sum_const, card_range, nsmul_eq_mul]
            _ ≤ (Nat.sqrt x : ℝ≥0∞) * (2 * E) := by gcongr; exact_mod_cast hq.2
      _ = ((Nat.sqrt x * Nat.sqrt x : ℕ) : ℝ≥0∞) * (2 * E) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
      _ ≤ (x : ℝ≥0∞) * (2 * E) := by gcongr; exact_mod_cast Nat.sqrt_le x
  refine (add_le_add hA h2').trans ?_
  calc (x : ℝ≥0∞) * (2 * E) + 2 * E = ENNReal.ofReal ((2 * x + 2) * Real.exp (-(x : ℝ) ^ ε)) := by
        simp only [E]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, show ENNReal.ofReal 2 = 2 by norm_num]
        ring
    _ ≤ ENNReal.ofReal (8 * ((x : ℝ) + 1) ^ 6 * Real.exp (-(x : ℝ) ^ ε)) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith
        nlinarith [pow_le_pow_right₀ this (show 1 ≤ 6 by norm_num), pow_one ((x : ℝ) + 1)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hexp

/-- **Borel–Cantelli** -/
theorem ae_goodC (hMc : McDiarmidProd) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(Pm w), ∀ n : ℕ, ∀ᶠ x : ℕ in atTop, ω ∉ badC k w (1 / (n + 2 : ℝ)) x := by
  rw [ae_all_iff]
  intro n
  have hε : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  have hε2 : 1 / (n + 2 : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (badC_le k hMc w hw0 hw1 hk _ hε hε2)
  have hsum : (∑' i : ℕ, Pm w (badC k w (1 / (n + 2 : ℝ)) (i + x₀))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun i => hx₀ (i + x₀) (by omega)))
    have hs : Summable (fun i : ℕ => 1 / (((i + x₀ : ℕ) : ℝ) + 1) ^ 2) := by
      have := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).comp_injective
        (show Function.Injective (fun i : ℕ => i + x₀ + 1) from fun a b h => by simpa using h)
      refine this.congr (fun i => ?_)
      simp only [Function.comp]; push_cast; ring_nf
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨N + x₀, fun x hx => by
    have := hN (x - x₀) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this⟩

end E7.Mask
