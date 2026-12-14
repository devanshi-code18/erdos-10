import E3.HeadInputs
import E3.NCKAnalytic

/-!
# Theorem 10.20: iteration of the one-step recurrence (`t = log z ↦ √t`) and the base case

`headDimOne_of_steps : (∀ K ≥ K₁ even, OneStepLower K ∧ OneStepUpper K) → Bound5 K_univ C₀ → HeadDimOne`.

The error bookkeeping uses `g(t) = 2/T² - 1/t²` for `t ≥ T` (and `0` below `T`):
`1/t² + g(√t) ≤ g(t)` for `t ≥ T ≥ 2`, and `g ≤ 2/T²`.
-/

namespace E3

open Finset Real

/-- The error potential. -/
noncomputable def gPot (T t : ℝ) : ℝ := if T ≤ t then 2 / T ^ 2 - 1 / t ^ 2 else 0

lemma gPot_nonneg (T t : ℝ) (hT : 0 < T) : 0 ≤ gPot T t := by
  unfold gPot; split_ifs with h
  · have h1 : 1 / t ^ 2 ≤ 1 / T ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 0 < 1 / T ^ 2 := by positivity
    have h3 : 2 / T ^ 2 = 2 * (1 / T ^ 2) := by ring
    linarith
  · exact le_rfl

lemma gPot_le (T t : ℝ) (hT : 0 < T) : gPot T t ≤ 2 / T ^ 2 := by
  unfold gPot; split_ifs
  · have : 0 ≤ 1 / t ^ 2 := by positivity
    linarith
  · positivity

lemma gPot_step (T t : ℝ) (hT : 2 ≤ T) (ht : T ≤ t) : 1 / t ^ 2 + gPot T (Real.sqrt t) ≤ gPot T t := by
  have ht0 : 0 < t := by linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hgt : gPot T t = 2 / T ^ 2 - 1 / t ^ 2 := by unfold gPot; rw [if_pos ht]
  rw [hgt]
  have h1 : 1 / t ^ 2 ≤ 1 / T ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h3 : 2 / T ^ 2 = 2 * (1 / T ^ 2) := by ring
  by_cases h : T ≤ Real.sqrt t
  · have hgs : gPot T (Real.sqrt t) = 2 / T ^ 2 - 1 / t := by
      unfold gPot; rw [if_pos h, show Real.sqrt t ^ 2 = t by rw [sq, hsq]]
    rw [hgs]
    have h2 : 2 / t ^ 2 ≤ 1 / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
    have h4 : 2 / t ^ 2 = 2 * (1 / t ^ 2) := by ring
    linarith
  · have hgs : gPot T (Real.sqrt t) = 0 := by unfold gPot; rw [if_neg h]
    rw [hgs]
    linarith

lemma completeAvoid_le (K L : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) : completeAvoid K L P r ≤ L ^ K := by
  unfold completeAvoid
  calc _ ≤ (univ : Finset (Fin K → Fin L)).card := card_filter_le _ _
    _ = L ^ K := by simp

lemma lcmOrd_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) : 0 < lcmOrd P := by
  unfold lcmOrd
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨p, hp, h0⟩
  have := ord2_pos' (hP p hp).1 (hP p hp).2
  omega

lemma headProb_le_one (K : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    headProb K P t ≤ 1 := by
  unfold headProb
  have hL : (0 : ℝ) < (lcmOrd P : ℝ) ^ K := by have := lcmOrd_pos P hP; positivity
  rw [div_le_one hL]
  exact_mod_cast completeAvoid_le K (lcmOrd P) P t

lemma headProb_nonneg (K : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) : 0 ≤ headProb K P t := by
  unfold headProb; positivity

lemma Vprod_split (P : Finset ℕ) (z : ℝ) : Vprod P = Vprod (oldPart P z) * Vprod (newPart P z) := by
  unfold Vprod oldPart newPart
  rw [Finset.prod_filter_mul_prod_filter_not]

lemma Vprod_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) : 0 ≤ Vprod P := by
  unfold Vprod
  exact Finset.prod_nonneg (fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith)

lemma Vprod_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) : Vprod P ≤ 1 := by
  unfold Vprod
  exact Finset.prod_le_one₀ (fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith)
    (fun p hp => by have : 0 ≤ 1 / (p : ℝ) := by positivity
                    linarith)

/-- Odd primes of order at most `Z` are at most `2^Z`. -/
lemma le_two_pow_of_ord {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Z : ℕ) (hZ : ord2 p ≤ Z) : p ≤ 2 ^ Z := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : (2 : ZMod p) ^ ord2 p = 1 := pow_orderOf_eq_one _
  have hd := ord2_pos' hp hp2
  have h2 : p ∣ 2 ^ ord2 p - 1 := by
    have : ((2 ^ ord2 p - 1 : ℕ) : ZMod p) = 0 := by
      have : 1 ≤ 2 ^ ord2 p := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this]; rw [h1]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have h3 : p ≤ 2 ^ ord2 p - 1 := Nat.le_of_dvd (by
    have : 2 ≤ 2 ^ ord2 p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ord2 p := Nat.pow_le_pow_right (by norm_num) hd
    omega) h2
  calc p ≤ 2 ^ ord2 p := le_trans h3 (Nat.sub_le _ _)
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

/-- The base: heads of order at most a fixed bound `Zb` have `U(G) ≍ V(P)`. -/
lemma head_base (K : ℕ) (C₀ : ℝ) (h5 : Bound5 K C₀) (Zb : ℝ) (hZb : 3 ≤ Zb) :
    ∃ cb Cb : ℝ, 0 < cb ∧ 0 < Cb ∧ ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Zb) →
      cb * Vprod P ≤ headProb K P t ∧ headProb K P t ≤ Cb * Vprod P := by
  set Sb := (Finset.range (2 ^ ⌊Zb⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2) with hSb
  set v0 := Vprod Sb with hv0
  have hv0pos : 0 < v0 := by
    unfold v0 Vprod
    exact Finset.prod_pos (fun p hp => by
      rw [hSb, mem_filter] at hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith)
  refine ⟨Real.log (3 * Zb) ^ (-C₀), 1 / v0, by
    have : 0 < Real.log (3 * Zb) := Real.log_pos (by linarith)
    positivity, by positivity, fun P t hP => ?_⟩
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_lt.le
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  constructor
  · have h := h5 Zb hZb P t hP
    have hL : (0 : ℝ) < (lcmOrd P : ℝ) ^ K := by have := lcmOrd_pos P hP'; positivity
    have h1 : Real.log (3 * Zb) ^ (-C₀) ≤ headProb K P t := by
      unfold headProb; rw [le_div_iff₀ hL]; exact h
    have h2 : Vprod P ≤ 1 := Vprod_le_one P hP1
    have h3 : 0 ≤ Real.log (3 * Zb) ^ (-C₀) := by
      have : 0 < Real.log (3 * Zb) := Real.log_pos (by linarith)
      positivity
    nlinarith
  · have hsub : P ⊆ Sb := by
      intro p hp
      rw [hSb, mem_filter, mem_range]
      refine ⟨Nat.lt_succ_of_le (le_two_pow_of_ord (hP p hp).1 (hP p hp).2.1 _ (Nat.le_floor (hP p hp).2.2)),
        (hP p hp).1, (hP p hp).2.1⟩
    have hV : v0 ≤ Vprod P := by
      unfold v0 Vprod
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ p ∈ Sb \ P, (1 - 1 / (p : ℝ)) ≤ 1 :=
        Finset.prod_le_one₀ (fun p hp => by
            have := (mem_filter.1 (mem_sdiff.1 hp).1).2.1.two_le
            have : (2 : ℝ) ≤ p := by exact_mod_cast this
            have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith)
          (fun p hp => by have : 0 ≤ 1 / (p : ℝ) := by positivity
                          linarith)
      have h2 : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := Vprod_nonneg P hP1
      nlinarith
    have h1 := headProb_le_one K P t hP'
    calc headProb K P t ≤ 1 := h1
      _ = 1 / v0 * v0 := by field_simp
      _ ≤ 1 / v0 * Vprod P := mul_le_mul_of_nonneg_left hV (by positivity)

/-- **Iteration.** From the one-step recurrences at a fixed `K` and the base, the two-sided
dimension-one bound. -/
theorem head_iter (K : ℕ) (C₀ : ℝ) (h5 : Bound5 K C₀) (hL : OneStepLower K) (hU : OneStepUpper K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℝ, 2 ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      c * Vprod P ≤ headProb K P t ∧ headProb K P t ≤ C * Vprod P := by
  obtain ⟨CL, zL, hCL, hstepL⟩ := hL
  obtain ⟨CU, zU, hCU, hstepU⟩ := hU
  set Cs := max CL CU with hCs
  -- the threshold T
  set T : ℝ := max (max 2 (Real.log (max zL zU))) (Real.sqrt (4 * Cs + 1)) + 2 with hT
  have hT2 : 2 ≤ T := by
    have : 2 ≤ max (max 2 (Real.log (max zL zU))) (Real.sqrt (4 * Cs + 1)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hTpos : 0 < T := by linarith
  have hTz : Real.log (max zL zU) ≤ T := by
    have : Real.log (max zL zU) ≤ max (max 2 (Real.log (max zL zU))) (Real.sqrt (4 * Cs + 1)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hTC : 4 * Cs ≤ T ^ 2 := by
    have h1 : Real.sqrt (4 * Cs + 1) ≤ T := by
      have : Real.sqrt (4 * Cs + 1) ≤ max (max 2 (Real.log (max zL zU))) (Real.sqrt (4 * Cs + 1)) :=
        le_max_right _ _
      linarith
    have h2 : 0 ≤ 4 * Cs + 1 := by have : 0 ≤ Cs := le_trans hCL (le_max_left _ _); linarith
    have h3 := Real.sq_sqrt h2
    nlinarith [Real.sqrt_nonneg (4 * Cs + 1)]
  have hCs0 : 0 ≤ Cs := le_trans hCL (le_max_left _ _)
  obtain ⟨cb, Cb, hcb, hCb, hbase⟩ := head_base K C₀ h5 (max 3 (Real.exp T)) (le_max_left _ _)
  -- the invariant
  have key : ∀ n : ℕ, ∀ z : ℝ, 1 ≤ z → Real.log z < T ^ (2 ^ n) → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      (1 - Cs * gPot T (Real.log z)) * cb * Vprod P ≤ headProb K P t ∧
      headProb K P t ≤ Real.exp (Cs * gPot T (Real.log z)) * Cb * Vprod P := by
    intro n
    induction n with
    | zero =>
      intro z hz hlz P t hP
      rw [pow_zero, pow_one] at hlz
      have hg : gPot T (Real.log z) = 0 := by unfold gPot; rw [if_neg (not_le.2 hlz)]
      rw [hg, mul_zero, sub_zero, one_mul, Real.exp_zero, one_mul]
      apply hbase P t
      intro p hp
      refine ⟨(hP p hp).1, (hP p hp).2.1, le_trans (hP p hp).2.2 ?_⟩
      have : z ≤ Real.exp T := by
        rw [← Real.exp_log (by linarith : (0:ℝ) < z)]; exact Real.exp_le_exp.2 hlz.le
      exact le_trans this (le_max_right _ _)
    | succ n ih =>
      intro z hz hlz P t hP
      have hz0 : 0 < z := by linarith
      by_cases hlt : Real.log z < T
      · -- base directly
        have hg : gPot T (Real.log z) = 0 := by unfold gPot; rw [if_neg (not_le.2 hlt)]
        rw [hg, mul_zero, sub_zero, one_mul, Real.exp_zero, one_mul]
        apply hbase P t
        intro p hp
        refine ⟨(hP p hp).1, (hP p hp).2.1, le_trans (hP p hp).2.2 ?_⟩
        have : z ≤ Real.exp T := by
          rw [← Real.exp_log hz0]; exact Real.exp_le_exp.2 hlt.le
        exact le_trans this (le_max_right _ _)
      push_neg at hlt
      set l := Real.log z with hl
      have hl0 : 0 ≤ l := by linarith
      set z' := Real.exp (Real.sqrt l) with hz'
      have hlz' : Real.log z' = Real.sqrt l := Real.log_exp _
      have hz'1 : 1 ≤ z' := by rw [hz']; exact Real.one_le_exp (Real.sqrt_nonneg _)
      have hlz'lt : Real.log z' < T ^ (2 ^ n) := by
        rw [hlz']
        have h1 : Real.sqrt l < Real.sqrt (T ^ (2 ^ (n + 1))) := Real.sqrt_lt_sqrt hl0 hlz
        have h2 : Real.sqrt (T ^ (2 ^ (n + 1))) = T ^ (2 ^ n) := by
          rw [pow_succ, pow_mul, Real.sqrt_sq (by positivity)]
        linarith
      have hzz : max zL zU ≤ z := by
        have hmpos : 0 < max zL zU ∨ max zL zU ≤ 0 := lt_or_ge 0 _ |>.imp id id
        rcases hmpos with hm | hm
        · rw [← Real.exp_log hm, ← Real.exp_log hz0]; exact Real.exp_le_exp.2 (le_trans hTz hlt)
        · linarith
      have hold : ∀ p ∈ oldPart P z, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z' := by
        intro p hp
        rw [oldPart, mem_filter] at hp
        exact ⟨(hP p hp.1).1, (hP p hp.1).2.1, hp.2⟩
      have IH := ih z' hz'1 hlz'lt (oldPart P z) t hold
      rw [hlz'] at IH
      have hstep := gPot_step T l hT2 hlt
      have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_lt.le
      have hVold : 0 ≤ Vprod (oldPart P z) :=
        Vprod_nonneg _ (fun p hp => hP1 p (mem_filter.1 hp).1)
      have hVnew : 0 ≤ Vprod (newPart P z) :=
        Vprod_nonneg _ (fun p hp => hP1 p (mem_filter.1 hp).1)
      have hsplit := Vprod_split P z
      have hgs0 := gPot_nonneg T (Real.sqrt l) hTpos
      have hgle := gPot_le T l hTpos
      have hl2 : Cs / l ^ 2 = Cs * (1 / l ^ 2) := by ring
      have hlpos : 0 < l := by linarith
      constructor
      · -- lower
        have hL1 := hstepL z (le_trans (le_max_left _ _) hzz) P t hP
        have hfac : 0 ≤ 1 - CL / Real.log z ^ 2 := by
          rw [← hl, sub_nonneg, div_le_one (by positivity)]
          have : CL ≤ Cs := le_max_left _ _
          nlinarith
        have h1 : (1 - Cs * gPot T (Real.sqrt l)) * cb * Vprod (oldPart P z) * Vprod (newPart P z)
            ≤ headProb K (oldPart P z) t * Vprod (newPart P z) :=
          mul_le_mul_of_nonneg_right IH.1 hVnew
        have h2 : (1 - CL / l ^ 2) * ((1 - Cs * gPot T (Real.sqrt l)) * cb * Vprod (oldPart P z) * Vprod (newPart P z))
            ≤ (1 - CL / l ^ 2) * (headProb K (oldPart P z) t * Vprod (newPart P z)) :=
          mul_le_mul_of_nonneg_left h1 hfac
        have h3 : (1 - Cs * gPot T l) ≤ (1 - CL / l ^ 2) * (1 - Cs * gPot T (Real.sqrt l)) := by
          have hCLs : CL / l ^ 2 ≤ Cs * (1 / l ^ 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          have hprod : 0 ≤ CL / l ^ 2 * (Cs * gPot T (Real.sqrt l)) := by
            have : 0 ≤ CL / l ^ 2 := by positivity
            positivity
          nlinarith
        have h4 : 0 ≤ cb * Vprod P := by rw [hsplit]; positivity
        calc (1 - Cs * gPot T l) * cb * Vprod P
            ≤ (1 - CL / l ^ 2) * (1 - Cs * gPot T (Real.sqrt l)) * cb * Vprod P := by
              have := mul_le_mul_of_nonneg_right h3 h4; linarith
          _ = (1 - CL / l ^ 2) * ((1 - Cs * gPot T (Real.sqrt l)) * cb * Vprod (oldPart P z) * Vprod (newPart P z)) := by
              rw [hsplit]; ring
          _ ≤ _ := h2
          _ ≤ headProb K P t := hL1
      · -- upper
        have hU1 := hstepU z (le_trans (le_max_right _ _) hzz) P t hP
        have h1 : headProb K (oldPart P z) t * Vprod (newPart P z)
            ≤ Real.exp (Cs * gPot T (Real.sqrt l)) * Cb * Vprod (oldPart P z) * Vprod (newPart P z) :=
          mul_le_mul_of_nonneg_right IH.2 hVnew
        have hfac : 0 ≤ 1 + CU / l ^ 2 := by positivity
        have h2 : (1 + CU / l ^ 2) ≤ Real.exp (Cs * (1 / l ^ 2)) := by
          have := Real.add_one_le_exp (Cs * (1 / l ^ 2))
          have : CU / l ^ 2 ≤ Cs * (1 / l ^ 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
          linarith
        have h3 : Real.exp (Cs * (1 / l ^ 2)) * Real.exp (Cs * gPot T (Real.sqrt l)) ≤ Real.exp (Cs * gPot T l) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_left hstep hCs0
          linarith
        have h4 : 0 ≤ Cb * Vprod (oldPart P z) * Vprod (newPart P z) := by positivity
        calc headProb K P t ≤ (1 + CU / Real.log z ^ 2) * (headProb K (oldPart P z) t * Vprod (newPart P z)) := hU1
          _ ≤ (1 + CU / l ^ 2) * (Real.exp (Cs * gPot T (Real.sqrt l)) * Cb * Vprod (oldPart P z) * Vprod (newPart P z)) :=
              mul_le_mul_of_nonneg_left h1 hfac
          _ ≤ Real.exp (Cs * (1 / l ^ 2)) * (Real.exp (Cs * gPot T (Real.sqrt l)) * Cb * Vprod (oldPart P z) * Vprod (newPart P z)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (Real.exp (Cs * (1 / l ^ 2)) * Real.exp (Cs * gPot T (Real.sqrt l))) * (Cb * Vprod (oldPart P z) * Vprod (newPart P z)) := by ring
          _ ≤ Real.exp (Cs * gPot T l) * (Cb * Vprod (oldPart P z) * Vprod (newPart P z)) :=
              mul_le_mul_of_nonneg_right h3 h4
          _ = Real.exp (Cs * gPot T l) * Cb * Vprod P := by rw [hsplit]; ring
  -- conclude
  refine ⟨cb / 2, Real.exp 1 * Cb, by positivity, by positivity, fun z hz P t hP => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.log z < T ^ (2 ^ n) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log z) (show (1 : ℝ) < T by linarith)
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact pow_le_pow_right₀ (by linarith) (Nat.lt_two_pow_self).le
  have h := key n z (by linarith) hn P t hP
  have hg := gPot_le T (Real.log z) hTpos
  have hg0 := gPot_nonneg T (Real.log z) hTpos
  have hCg : Cs * gPot T (Real.log z) ≤ 1 / 2 := by
    have : Cs * gPot T (Real.log z) ≤ Cs * (2 / T ^ 2) := mul_le_mul_of_nonneg_left hg hCs0
    have : Cs * (2 / T ^ 2) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_lt.le
  have hV0 := Vprod_nonneg P hP1
  constructor
  · have : cb / 2 * Vprod P ≤ (1 - Cs * gPot T (Real.log z)) * cb * Vprod P := by
      have : (1 / 2 : ℝ) ≤ 1 - Cs * gPot T (Real.log z) := by linarith
      have h2 : 0 ≤ cb * Vprod P := by positivity
      nlinarith
    linarith [h.1]
  · have : Real.exp (Cs * gPot T (Real.log z)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 ≤ Cb * Vprod P := by positivity
    calc headProb K P t ≤ Real.exp (Cs * gPot T (Real.log z)) * Cb * Vprod P := h.2
      _ = Real.exp (Cs * gPot T (Real.log z)) * (Cb * Vprod P) := by ring
      _ ≤ Real.exp 1 * (Cb * Vprod P) := mul_le_mul_of_nonneg_right this h2
      _ = Real.exp 1 * Cb * Vprod P := by ring

/-- **Theorem 10.20 (complete model) from the one-step recurrences and (5).** -/
theorem headDimOne_of_steps (K₁ K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀)
    (hsteps : ∀ K : ℕ, K₁ ≤ K → Even K → OneStepLower K ∧ OneStepUpper K) : HeadDimOne := by
  refine ⟨max K₁ K_univ, fun K hK hKe => ?_⟩
  have h5K := bound5_mono h5 (le_trans (le_max_right _ _) hK)
  obtain ⟨hL, hU⟩ := hsteps K (le_trans (le_max_left _ _) hK) hKe
  exact head_iter K C₀ h5K hL hU

end E3
