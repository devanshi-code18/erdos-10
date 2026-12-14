import E3.HeadLowerNum

/-!
# Theorem 10.20: `OneStepLower`
-/

namespace E3

open Finset Real

set_option maxHeartbeats 4000000 in
theorem oneStepLower (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) (h5 : Bound5 K_univ C₀) (hAtom : AtomLemma)
    (hBGK : BGKPrime) (hM : Mertens2) (hTW : TouchWeight) (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepLower K := by
  classical
  obtain ⟨K_f, Cf, hCf, hFib⟩ := fibreHit hBGK
  obtain ⟨K_20, C_20, hat20⟩ := hitProb_le_atom hAtom 20 (by norm_num)
  obtain ⟨K_N, hNPE'⟩ := hNPE
  obtain ⟨C_T, hTW'⟩ := hTW
  obtain ⟨Bm, Cm, hMert⟩ := hM
  refine ⟨K_f + K_20 + K_N + K_univ, fun K hK hKe => ?_⟩
  have hKf : K_f ≤ K := by omega
  have hK20 : K_20 ≤ K := by omega
  have hKN : K_N ≤ K := by omega
  have h5K := bound5_mono h5 (show K_univ ≤ K by omega)
  set B : ℝ := C₀ / 2 + 6 with hB
  set D : ℝ := C₀ / 2 + 4 with hD
  obtain ⟨C_N, z_N, hN⟩ := hNPE' K hKN hKe B D (by positivity) (by positivity)
  set CA := max C_20 0 with hCA
  set CT := max C_T 0 with hCT
  set cP0 : ℝ := Real.exp (-(Bm + |Cm| + 3)) with hcP0
  set cs : ℝ := (2 : ℝ) ^ (-C₀) * cP0 / 10 with hcs
  have hcs0 : 0 < cs := by positivity
  set Cst : ℝ := (1 + Cf) * (1 + |Bm| + |Cm|) * ((1 + CA) * (2 * CT + 1)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set Λ : ℝ := max (max 240 (1440 * Cf + 1440)) (max (2 * |C_N| / cs + 1) (8 * Cst / cs + 1)) with hΛ
  refine ⟨2, max (max 3 z_N) (Real.exp Λ), by norm_num, fun z hz P t hP => ?_⟩
  have hz3 : 3 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hzN : z_N ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hzΛ : Real.exp Λ ≤ z := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z := by linarith
  set l := Real.log z with hl
  have hlΛ : Λ ≤ l := by rw [hl, ← Real.exp_le_exp, Real.exp_log hzpos]; exact hzΛ
  have hl240 : 240 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlΛ
  have hlCf : 1440 * Cf + 1440 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlΛ
  have hlN : 2 * |C_N| / cs + 1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlΛ
  have hlS : 8 * Cst / cs + 1 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlΛ
  have hlpos : 0 < l := by linarith
  set z0 := Real.exp (Real.sqrt l) with hz0
  set Y : ℝ := l ^ B with hY
  have hsqrt1 : 1 ≤ Real.sqrt l := by rw [Real.one_le_sqrt]; linarith
  have hlY : l ≤ Y := by
    calc l = l ^ (1 : ℝ) := (Real.rpow_one l).symm
      _ ≤ l ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hB]; linarith)
  have hY2 : 2 ≤ Y := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  -- z0 is large
  have hz0l : l ^ 3 / 720 ≤ z0 := by
    have h := Real.pow_div_factorial_le_exp (Real.sqrt l) (Real.sqrt_nonneg l) 6
    have e : Real.sqrt l ^ 6 = l ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hlpos.le]
    rw [e] at h
    have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6] at h; exact h
  have hz0big : 2 * Cf * l ^ 2 + 1 ≤ z0 - 1 := by
    have e : l ^ 3 / 720 = l ^ 2 * (l / 720) := by ring
    have h1 : 2 * Cf + 2 ≤ l / 720 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : 1 ≤ l ^ 2 := by nlinarith
    have h3 : l ^ 2 * (2 * Cf + 2) ≤ l ^ 2 * (l / 720) := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hz0_3 : 3 ≤ z0 := by nlinarith [sq_nonneg l]
  have hz0Cf : 1 + Cf ≤ z0 := by nlinarith [sq_nonneg l]
  -- the sets
  set old := oldPart P z with hold
  set new := newPart P z with hnew
  set Bad := badPart B z new with hBad
  set Qg := new.filter (GoodNew B z) with hQg
  have hPpr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hnewP : new ⊆ P := filter_subset _ _
  have holdP : old ⊆ P := filter_subset _ _
  have hQgnew : Qg ⊆ new := filter_subset _ _
  have hBadnew : Bad ⊆ new := filter_subset _ _
  have hnewprop : ∀ q ∈ new, q.Prime ∧ q ≠ 2 ∧ z0 < ord2 q ∧ (ord2 q : ℝ) ≤ z := by
    intro q hq
    have hq' := mem_filter.1 hq
    exact ⟨(hP q hq'.1).1, (hP q hq'.1).2.1, not_le.1 hq'.2, (hP q hq'.1).2.2⟩
  have hcov : P ⊆ old ∪ Qg ∪ Bad := by
    intro p hp
    by_cases h1 : (ord2 p : ℝ) ≤ z0
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hp, h1⟩))))
    · have hpn : p ∈ new := mem_filter.2 ⟨hp, h1⟩
      by_cases h2 : GoodNew B z p
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hpn, h2⟩))))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hpn, h2⟩))
  -- good primes satisfy the fibre hypotheses
  have hQgprop : ∀ q ∈ Qg, (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart Y (ord2 q) ∧ 1 / (q : ℝ) + Cf / (q : ℝ) ^ 2 ≤ 1 := by
    intro q hq
    have hq' := mem_filter.1 hq
    obtain ⟨hqp, hq2, hz0q, -⟩ := hnewprop q hq'.1
    obtain ⟨hdense, hrough⟩ := hq'.2
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hd0 : (0 : ℝ) ≤ ord2 q := by positivity
    constructor
    · have h1 : (q : ℝ) ^ (1 / 20 : ℝ) ≤ ((ord2 q : ℝ) ^ 10) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow hqpos.le hdense.le (by norm_num)
      have h2 : ((ord2 q : ℝ) ^ 10) ^ (1 / 20 : ℝ) = Real.sqrt (ord2 q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, Real.sqrt_eq_rpow]; norm_num
      rw [hY]
      linarith
    · have hqz0 : z0 < q := lt_trans hz0q (by exact_mod_cast ord2_lt hqp hq2)
      have hq1 : 1 + Cf ≤ q := by nlinarith
      have h1 : 1 / (q : ℝ) + Cf / (q : ℝ) ^ 2 ≤ (1 + Cf) / q := by
        have hq1' : (1 : ℝ) ≤ q := by linarith
        have h3 : Cf / (q : ℝ) ^ 2 ≤ Cf / q := div_le_div_of_nonneg_left hCf (by positivity) (by nlinarith)
        have e : (1 + Cf) / (q : ℝ) = 1 / q + Cf / q := by ring
        rw [e]; linarith
      have h2 : (1 + Cf) / (q : ℝ) ≤ 1 := by rw [div_le_one hqpos]; exact hq1
      linarith
  have hdet := lower_det K_f Cf hCf hFib K hKf P old Qg Bad t Y hPpr holdP (hQgnew.trans hnewP)
    (hBadnew.trans hnewP) hcov hQgprop
  -- (1) the product
  have hm2 : 2 ≤ ⌊z0⌋₊ + 1 := by
    have : 1 ≤ ⌊z0⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hprod := prod_good_ge Qg Cf hCf (⌊z0⌋₊ + 1) hm2 (fun q hq => by
    refine ⟨?_, (hQgprop q hq).2⟩
    obtain ⟨hqp, hq2, hz0q, -⟩ := hnewprop q (hQgnew hq)
    have hqz0 : z0 < q := lt_trans hz0q (by exact_mod_cast ord2_lt hqp hq2)
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 hqz0))
  have hfl : (((⌊z0⌋₊ + 1 : ℕ) : ℝ) - 1) = ⌊z0⌋₊ := by push_cast; ring
  rw [hfl] at hprod
  have hfz0 : z0 - 1 ≤ (⌊z0⌋₊ : ℝ) := by have := Nat.lt_floor_add_one z0; linarith
  have hε0 : 2 * Cf / (⌊z0⌋₊ : ℝ) ≤ 1 / l ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_lt.le
  have hVQg : Vprod new ≤ Vprod Qg := Vprod_anti hQgnew (fun p hp => hP1 p (hnewP hp))
  have hVnew0 : 0 ≤ Vprod new := Vprod_nonneg _ (fun p hp => hP1 p (hnewP hp))
  have hUold0 : 0 ≤ headProb K old t := headProb_nonneg _ _ _
  -- (2) touching weights
  have hat : ∀ p ∈ P, hitProb K p t ≤ 1 / p + C_20 * (ord2 p : ℝ) ^ (-(20 : ℝ)) := fun p hp =>
    hat20 K hK20 hKe p t (hP p hp).1 (hP p hp).2.1 (two_le_ord2 (hP p hp).1 (hP p hp).2.1)
  have hhit0 : ∀ p, 0 ≤ hitProb K p t := fun p => by unfold hitProb; positivity
  have hloglog : Real.log (Real.log (z ^ 10)) = Real.log (10 * l) := by
    rw [Real.log_pow, ← hl]; norm_num
  have hlog10' : 0 ≤ Real.log (10 * l) := Real.log_nonneg (by linarith)
  set Cw : ℝ := (1 + CA) * (CT * (1 + Real.log (10 * l)) + 1) with hCw
  have hCw0 : 0 ≤ Cw := by
    have : 0 ≤ CT := le_max_right _ _
    have : 0 ≤ CA := le_max_right _ _
    rw [hCw]; positivity
  have hT : ∀ q ∈ Qg, ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), hitProb K p t ≤ Cw * (2 / Y) * (l / Real.log Y) := by
    intro q hq
    obtain ⟨hqp, hq2, -, hdz⟩ := hnewprop q (hQgnew hq)
    have h1 := touch_sum_le (old ∪ Qg) (Ival Y q) P (fun p => hitProb K p t) hhit0
      (union_subset holdP (hQgnew.trans hnewP))
    have h2 : ∀ ℓ ∈ Ival Y q, ∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), hitProb K p t ≤ Cw / ((ℓ : ℝ) - 1) := by
      intro ℓ hℓ
      have hℓp := Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1
      have := block_weight_le K C_20 C_T P t z hz3 hP hat hTW' hhit0 ℓ hℓp
      rw [hloglog] at this; exact this
    have h3 : ∀ ℓ ∈ Ival Y q, Cw / ((ℓ : ℝ) - 1) ≤ Cw * (2 / Y) := by
      intro ℓ hℓ
      have hYℓ := (mem_filter.1 hℓ).2
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ hCw0
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hcard := card_Ival_le Y z (by linarith) (ord2 q) (ord2_pos' hqp hq2) hdz
    have h4 : ((Ival Y q).card : ℝ) ≤ l / Real.log Y := by
      rw [le_div_iff₀ (by linarith)]; exact hcard
    calc _ ≤ _ := h1
      _ ≤ ∑ ℓ ∈ Ival Y q, Cw / ((ℓ : ℝ) - 1) := sum_le_sum h2
      _ ≤ ∑ _ℓ ∈ Ival Y q, Cw * (2 / Y) := sum_le_sum h3
      _ = (Ival Y q).card * (Cw * (2 / Y)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (l / Real.log Y) * (Cw * (2 / Y)) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Cw * (2 / Y) * (l / Real.log Y) := by ring
  -- (3) sum of β over good primes
  have hz10 : (3 : ℝ) ≤ z ^ 10 := by
    have : z ≤ z ^ 10 := by
      calc z = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hβsum : ∑ q ∈ Qg, (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2) ≤ (1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) := by
    have h1 : ∀ q ∈ Qg, 1 / (q : ℝ) + Cf / (q : ℝ) ^ 2 ≤ (1 + Cf) * (1 / (q : ℝ)) := by
      intro q hq
      have hqp := (hnewprop q (hQgnew hq)).1
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      have h1 : Cf / (q : ℝ) ^ 2 ≤ Cf / q := div_le_div_of_nonneg_left hCf (by positivity) (by nlinarith)
      have e : (1 + Cf) * (1 / (q : ℝ)) = 1 / q + Cf / q := by ring
      rw [e]; linarith
    have hsub : Qg ⊆ (range (⌊z ^ 10⌋₊ + 1)).filter Nat.Prime := by
      intro q hq
      have hq' := mem_filter.1 hq
      obtain ⟨hqp, -, -, hdz⟩ := hnewprop q hq'.1
      have hd0 : (0 : ℝ) ≤ ord2 q := by positivity
      simp only [mem_filter, mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hqp⟩
      have : (ord2 q : ℝ) ^ 10 ≤ z ^ 10 := pow_le_pow_left₀ hd0 hdz 10
      linarith [hq'.2.1]
    have h2 : ∑ q ∈ Qg, 1 / (q : ℝ) ≤ Real.log (10 * l) + Bm + |Cm| := by
      have h3 := (abs_le.1 (hMert (z ^ 10) (by linarith))).2
      have hlz : 1 ≤ Real.log (z ^ 10) := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
      have h4 : Cm / Real.log (z ^ 10) ≤ |Cm| := by
        calc Cm / Real.log (z ^ 10) ≤ |Cm| / Real.log (z ^ 10) := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |Cm| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hlz
          _ = |Cm| := div_one _
      have h5 : ∑ q ∈ Qg, 1 / (q : ℝ) ≤ ∑ p ∈ (range (⌊z ^ 10⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      rw [hloglog] at h3
      linarith
    calc _ ≤ ∑ q ∈ Qg, (1 + Cf) * (1 / (q : ℝ)) := sum_le_sum h1
      _ = (1 + Cf) * ∑ q ∈ Qg, 1 / (q : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- (4) bad primes
  have hbad := (hN z hzN new t hnewprop).2
  -- (5) U_old and V_new lower bounds
  have hUold : (2 : ℝ) ^ (-C₀) * l ^ (-(C₀ / 2)) ≤ headProb K old t :=
    Uold_lower K C₀ hC₀ h5K old t l z0 (by linarith) rfl (fun p hp => by
      have hp' := mem_filter.1 hp
      exact ⟨(hP p hp'.1).1, (hP p hp'.1).2.1, hp'.2⟩)
  have hVnew : cP0 / (10 * l) ≤ Vprod new := by
    have hS : ∀ p ∈ new, p.Prime := fun p hp => (hnewprop p hp).1
    have hbig : ((new.filter (fun p : ℕ => z ^ 10 < (p : ℝ))).card : ℝ) ≤ (z + 1) ^ 2 := by
      have hsub : new.filter (fun p : ℕ => z ^ 10 < (p : ℝ)) ⊆ P.filter (fun p => ord2 p ≤ ⌊z⌋₊) := by
        intro p hp
        have hp' := mem_filter.1 hp
        rw [mem_filter]
        exact ⟨hnewP hp'.1, Nat.le_floor (hnewprop p hp'.1).2.2.2⟩
      have h1 := card_le_card hsub
      have h2 := card_ord_le_le P hPpr ⌊z⌋₊
      have h3 : ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ z + 1 := by push_cast; linarith [Nat.floor_le hzpos.le]
      have h4 : ((new.filter (fun p : ℕ => z ^ 10 < (p : ℝ))).card : ℝ) ≤ ((⌊z⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast h1.trans h2
      exact h4.trans (pow_le_pow_left₀ (by positivity) h3 2)
    have h1 := Pi_ge Bm Cm hMert new (z ^ 10) ((z + 1) ^ 2) hz10 hS hbig
    have h2 : 2 * (z + 1) ^ 2 / z ^ 10 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h8 : (8 : ℝ) ≤ z ^ 8 := by
        calc (8 : ℝ) ≤ 3 ^ 8 := by norm_num
          _ ≤ z ^ 8 := pow_le_pow_left₀ (by norm_num) hz3 8
      have h9 : (z + 1) ^ 2 ≤ 4 * z ^ 2 := by nlinarith
      have h10 : 8 * z ^ 2 ≤ z ^ 8 * z ^ 2 := mul_le_mul_of_nonneg_right h8 (by positivity)
      have e : z ^ 10 = z ^ 8 * z ^ 2 := by ring
      rw [e]; linarith
    have h4 : Real.exp (-(Real.log (10 * l) + Bm + |Cm| + 3)) ≤
        Real.exp (-(Real.log (Real.log (z ^ 10)) + Bm + |Cm| + 2 + 2 * (z + 1) ^ 2 / z ^ 10)) :=
      Real.exp_le_exp.2 (by rw [hloglog]; linarith)
    have h5 : Real.exp (-(Real.log (10 * l) + Bm + |Cm| + 3)) = cP0 / (10 * l) := by
      rw [show -(Real.log (10 * l) + Bm + |Cm| + 3) = -Real.log (10 * l) + -(Bm + |Cm| + 3) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), hcP0]
      field_simp
    linarith
  -- (6) the final inequality
  have hUV : cs * l ^ (-(C₀ / 2) - 1) ≤ headProb K old t * Vprod new := by
    have h1 : (2 : ℝ) ^ (-C₀) * l ^ (-(C₀ / 2)) * (cP0 / (10 * l)) ≤ headProb K old t * Vprod new :=
      mul_le_mul hUold hVnew (by positivity) hUold0
    have h2 : (2 : ℝ) ^ (-C₀) * l ^ (-(C₀ / 2)) * (cP0 / (10 * l)) = cs * l ^ (-(C₀ / 2) - 1) := by
      rw [hcs, Real.rpow_sub hlpos, Real.rpow_one]; field_simp
    linarith
  have hE1 := E1_bound Cf Bm Cm CA CT C₀ cs l Y hCf (le_max_right _ _) (le_max_right _ _) hC₀ hcs0 hl240
    (by rw [hY]) hlS
  have hE2 := E2_bound C_N C₀ cs l hcs0 (by linarith) hlN
  have hE : ∑ q ∈ Qg, (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2) *
          ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), hitProb K p t
      ≤ (1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) * (Cw * (2 / Y) * (l / Real.log Y)) := by
    calc _ ≤ ∑ q ∈ Qg, (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2) * (Cw * (2 / Y) * (l / Real.log Y)) :=
          sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hT q hq) (by positivity))
      _ = (∑ q ∈ Qg, (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2)) * (Cw * (2 / Y) * (l / Real.log Y)) := by
          rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hβsum (by positivity)
  have hL0 : cs * l ^ (-(C₀ / 2) - 3) ≤ headProb K old t * Vprod new / l ^ 2 := by
    have e : cs * l ^ (-(C₀ / 2) - 3) = cs * l ^ (-(C₀ / 2) - 1) / l ^ 2 := by
      rw [show -(C₀ / 2) - 3 = (-(C₀ / 2) - 1) - 2 by ring, Real.rpow_sub hlpos,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]; exact div_le_div_of_nonneg_right hUV (by positivity)
  have hPq : Vprod new * (1 - 2 * Cf / (⌊z0⌋₊ : ℝ)) ≤ ∏ q ∈ Qg, (1 - (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2)) := by
    calc Vprod new * (1 - 2 * Cf / (⌊z0⌋₊ : ℝ)) ≤ Vprod Qg * (1 - 2 * Cf / (⌊z0⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right hVQg (by
            have h1 : 1 / l ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith)
      _ ≤ _ := hprod
  have hfin := final_combine (headProb K old t) (Vprod new)
    (∏ q ∈ Qg, (1 - (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2))) (2 * Cf / (⌊z0⌋₊ : ℝ))
    (∑ q ∈ Qg, (1 / (q : ℝ) + Cf / (q : ℝ) ^ 2) * ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), hitProb K p t)
    ((1 + Cf) * (Real.log (10 * l) + Bm + |Cm|) * (Cw * (2 / Y) * (l / Real.log Y)))
    (∑ q ∈ Bad, hitProb K q t) (headProb K P t) (cs * l ^ (-(C₀ / 2) - 3)) l
    hUold0 hVnew0 hlpos hdet hPq hε0 hE (by linarith) (by rw [hD] at hbad; linarith) hL0
  exact hfin

end E3
