import E3.NCKCosts

/-!
# Theorem NC_K (paper v26, Thm 10.32), modulo MS♮ and literature inputs

`thmNC : MSnatBox → AtomLemma → BourgainChangCor45 → RudnevPointPlane → Mertens2 → NCK`.

Choices: `c' = a = 1/4`, `b = 3`, `η = min(η₀, 1/10)`, odd Bonferroni depth `r` with
`(log(1/η)+1)^{r+1}/(r+1)! ≤ η/16`, `K` even and at least `K₀(η,r)` (MS♮), the atom thresholds at
exponents `3` and `3/η + 1`, `4`, and `3/(η ε_BC)`; `A₁ = max(1, 10 A log 2 / c₂)`.
-/

namespace E3

open Finset Real

lemma nck_bracket_num (c κ ε η Pm Pp e : ℝ) (hc : 0 < c) (hη : 0 < η) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ c * η ^ 2 / 4) (hε : ε = c * η ^ 2 / 100) (hPm : 998 / 1000 * η ≤ Pm) (hPp0 : 0 ≤ Pp)
    (hPp : Pp ≤ 1002 / 1000 / η) (he : e ≤ η / 16) :
    8 / 10 * (c * η) ≤ c * (Pm - e) - (κ / 2 + ε) * Pp := by
  have h1 : (κ / 2 + ε) * Pp ≤ (c * η ^ 2 * (135 / 1000)) * (1002 / 1000 / η) := by
    apply mul_le_mul _ hPp hPp0 (by positivity)
    rw [hε]; nlinarith
  have h2 : (c * η ^ 2 * (135 / 1000)) * (1002 / 1000 / η) = c * η * (135 * 1002 / 1000000) := by
    field_simp; ring
  have h3 : c * (998 / 1000 * η - η / 16) ≤ c * (Pm - e) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  nlinarith

lemma exp_small_le (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 1000) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < 1 - x := by linarith
  have : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  refine this.trans ?_
  rw [div_le_iff₀ hpos]; nlinarith


/-- The tail estimate: Bonferroni truncation is nonnegative and the bracket is `≥ 0.8 cη`. -/
lemma nck_tail (T : Finset ℕ) (dep : ℕ) (hdepodd : Odd dep) (c κ εm η y : ℝ) (hc : 0 < c)
    (hη : 0 < η) (hκ0 : 0 ≤ κ) (hκ4 : κ ≤ c * η ^ 2 / 4) (hεm : εm = c * η ^ 2 / 100)
    (hT2 : ∀ p ∈ T, 2 ≤ p) (hTy : ∀ p ∈ T, y < p)
    (hy : 2000 * (Real.log (1 / η) + 1) ≤ y) (hlogη : 0 ≤ Real.log (1 / η))
    (hlam : ∑ p ∈ T, 1 / (p : ℝ) ≤ Real.log (1 / η) + 1 / 1000)
    (hdepb : (Real.log (1 / η) + 1) ^ (dep + 1) / ((dep + 1).factorial : ℝ) ≤ η / 16) :
    0 ≤ bonf dep T (fun p => 1 / (p : ℝ)) ∧
    8 / 10 * (c * η) ≤ c * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0) := by
  set Lη := Real.log (1 / η) + 1 with hLη
  set lam := ∑ p ∈ T, 1 / (p : ℝ) with hlamdef
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg (fun _ _ => by positivity)
  have hy2 : 2 ≤ y := by linarith
  set Pm := ∏ p ∈ T, (1 - 1 / (p : ℝ)) with hPm
  set Pp := ∏ p ∈ T, (1 + 1 / (p : ℝ)) with hPp
  set e := esym (dep + 1) T (fun p => 1 / (p : ℝ)) with he
  have hPm_ge : 998 / 1000 * η ≤ Pm := by
    have h1 := Pminus_ge T y hy2 hTy
    rw [← hlamdef] at h1
    have h2 : lam * (1 + 2 / y) ≤ Real.log (1 / η) + 2 / 1000 := by
      have h3 : lam * (2 / y) ≤ 1 / 1000 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have h3 : Real.exp (-(Real.log (1 / η) + 2 / 1000)) ≤ Pm :=
      le_trans (Real.exp_le_exp.2 (by linarith)) h1
    have h4 : Real.exp (-(Real.log (1 / η) + 2 / 1000)) = η * Real.exp (-(2 / 1000)) := by
      rw [neg_add, Real.exp_add, one_div, Real.log_inv, neg_neg, Real.exp_log hη]
    have h5 : 998 / 1000 ≤ Real.exp (-(2 / 1000)) := by
      have := Real.add_one_le_exp (-(2 / 1000 : ℝ)); linarith
    rw [h4] at h3; nlinarith
  have hPp_le : Pp ≤ 1002 / 1000 / η := by
    have h1 := prod_one_add_le_exp T
    rw [← hlamdef] at h1
    have h2 : Real.exp lam ≤ Real.exp (Real.log (1 / η) + 1 / 1000) := Real.exp_le_exp.2 hlam
    rw [Real.exp_add, Real.exp_log (by positivity)] at h2
    have h3 := exp_small_le (1 / 1000) (by norm_num) le_rfl
    have h4 : 1 / η * Real.exp (1 / 1000) ≤ 1 / η * (1 + 2 * (1 / 1000)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e1 : 1 / η * (1 + 2 * (1 / 1000)) = 1002 / 1000 / η := by field_simp; ring
    linarith
  have hPp0 : 0 ≤ Pp := Finset.prod_nonneg (fun _ _ => by positivity)
  have he_le : e ≤ η / 16 := by
    have h1 := esym_le T (fun p => 1 / (p : ℝ)) (fun _ _ => by positivity) (dep + 1)
    rw [← hlamdef] at h1
    have h2 : lam ^ (dep + 1) ≤ Lη ^ (dep + 1) := pow_le_pow_left₀ hlam0 (by linarith) _
    have h3 : lam ^ (dep + 1) / ((dep + 1).factorial : ℝ) ≤ Lη ^ (dep + 1) / ((dep + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith
  have hePm : e ≤ Pm := by nlinarith
  have hx01 : ∀ p ∈ T, 0 ≤ (fun p : ℕ => 1 / (p : ℝ)) p ∧ (fun p : ℕ => 1 / (p : ℝ)) p ≤ 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hT2 p hp
    refine ⟨by positivity, ?_⟩
    simp only; rw [div_le_one (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · have := bonf_ge T dep hdepodd _ hx01
    linarith
  · have hbr := bracket_ge T dep hdepodd hT2 c κ εm hc.le hκ0 (by rw [hεm]; positivity) hePm
    have hnum := nck_bracket_num c κ εm η Pm Pp e hc hη hκ0 hκ4 hεm hPm_ge hPp0 hPp_le he_le
    linarith

/-- `Π ≥ e^{-(B+|C|+3)}/(3η log H)`. -/
lemma nck_Pi (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - Bm|
        ≤ Cm / Real.log x)
    (S : Finset ℕ) (X Z₁ η l : ℝ) (hX3 : 3 ≤ X) (hS : ∀ p ∈ S, p.Prime)
    (hbig : ((S.filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ (Z₁ + 1) ^ 2)
    (hZX : 2 * (Z₁ + 1) ^ 2 / X ≤ 1) (hlogX : Real.log X = 3 * η * l) (hη : 0 < η) (hl : 0 < l) :
    Real.exp (-(Bm + |Cm| + 3)) / (3 * η * l) ≤ Vprod S := by
  have h1 := Pi_ge Bm Cm hM S X ((Z₁ + 1) ^ 2) hX3 hS hbig
  have h2 : Real.exp (-(Real.log (Real.log X) + Bm + |Cm| + 3)) ≤
      Real.exp (-(Real.log (Real.log X) + Bm + |Cm| + 2 + 2 * (Z₁ + 1) ^ 2 / X)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(Real.log (Real.log X) + Bm + |Cm| + 3)) = Real.exp (-(Bm + |Cm| + 3)) / (3 * η * l) := by
    rw [show -(Real.log (Real.log X) + Bm + |Cm| + 3) = -Real.log (Real.log X) + -(Bm + |Cm| + 3) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by rw [hlogX]; positivity), hlogX]
    field_simp
  linarith

set_option maxHeartbeats 4000000 in
theorem thmNC (hMS : MSnatBox) (hAtom : AtomLemma) (hBC : BourgainChangCor45)
    (hR : RudnevPointPlane) (hM : Mertens2) : NCK := by
  obtain ⟨c, C', hc, hC', η₀, hη₀, hMSη⟩ := hMS (1 / 4) (1 / 4) 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  set η : ℝ := min η₀ (1 / 10) with hηdef
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη10 : η ≤ 1 / 10 := min_le_right _ _
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  obtain ⟨Bm, Cm, hMert⟩ := hM
  set Lη : ℝ := Real.log (1 / η) + 1 with hLη
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hLη0 : 1 ≤ Lη := by linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop Lη).eventually_lt_const
      (show (0 : ℝ) < η / 16 by positivity))
  set dep := 2 * N₀ + 1 with hdepdef
  have hdepodd : Odd dep := ⟨N₀, rfl⟩
  have hdep1 : 1 ≤ dep := by omega
  have hdepb : Lη ^ (dep + 1) / ((dep + 1).factorial : ℝ) ≤ η / 16 := (hN₀ (dep + 1) (by omega)).le
  obtain ⟨K₀, hK₀⟩ := hMSη η hη hηη₀ dep hdep1
  obtain ⟨εB, hεB, hεB2, hbc⟩ := card_box_hit_le_bc hBC (η / 5) (by positivity)
  obtain ⟨K3, C3, -, hAt3⟩ := card_box_hit_le_atom hAtom 3 (by norm_num)
  obtain ⟨KD, CD, -, hAtD⟩ := card_box_hit_le_atom hAtom (3 / η + 1)
    (by have h1 : 30 ≤ 3 / η := by rw [le_div_iff₀ hη]; linarith
        linarith)
  obtain ⟨cR, CR, hcR, hCR, hRud⟩ := card_box_hit_le_rudnev hR
  set K := 2 * (K₀ + K3 + KD + 4 + ⌈3 / (η * εB)⌉₊) with hKdef
  have hKe : Even K := ⟨K₀ + K3 + KD + 4 + ⌈3 / (η * εB)⌉₊, by omega⟩
  have hK0 : K₀ ≤ K := by omega
  have hK3 : K3 ≤ K := by omega
  have hKD : KD ≤ K := by omega
  have hK4 : 4 ≤ K := by omega
  have hKηε : 3 ≤ (K : ℝ) * (η * εB) := by
    have h1 : 3 / (η * εB) ≤ (⌈3 / (η * εB)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / (η * εB)⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈3 / (η * εB)⌉₊ ≤ K by omega)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (show (0 : ℝ) ≤ η * εB by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h3
  set cP0 : ℝ := Real.exp (-(Bm + |Cm| + 3)) with hcP0
  set c2 : ℝ := 8 / 10 * c * cP0 / 3 with hc2
  have hc2pos : 0 < c2 := by positivity
  refine ⟨K, hKe, c2 / 2, by positivity, fun A hA => ?_⟩
  set A₁ : ℝ := max 1 (10 * A * Real.log 2 / c2) with hA₁def
  have hA₁ : 1 ≤ A₁ := le_max_left _ _
  have hA₁' : 10 * A * Real.log 2 / c2 ≤ A₁ := le_max_right _ _
  set εm : ℝ := c * η ^ 2 / 100 with hεm
  obtain ⟨H0ms, hH0ms⟩ := hK₀ K hK0 hKe A₁ hA₁ εm (by positivity)
  set C3p := max C3 0 with hC3p
  set CDp := max CD 0 with hCDp
  set M1 : ℝ := 10 * 3 ^ K * A / c2 with hM1
  set M2 : ℝ := 10 * 2 ^ K * (1 + CDp) * A / c2 with hM2
  set M3 : ℝ := 2 / cR with hM3
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  have hM30 : 0 ≤ M3 := by positivity
  set Λ : ℝ := max (max (max 100 ((4 / η) ^ 2)) (max (10 / η) (1000 * (Real.log A₁ + |Cm| * (1 + 1 / η)))))
    (max (max (Real.log (2000 * Lη) / η) (806400 * 2 ^ K * (1 + C3p) / c2))
      (max (Real.log (M1 + M2 + M3 + 1)) (80 * CR * A / c2))) with hΛdef
  refine ⟨max H0ms (Real.exp Λ), fun H hH P r hP hprod => ?_⟩
  have hHms : H0ms ≤ H := le_trans (le_max_left _ _) hH
  have hHexp : Real.exp Λ ≤ H := le_trans (le_max_right _ _) hH
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hHexp
  set l := Real.log H with hldef
  have hlΛ : Λ ≤ l := by rw [hldef, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHexp
  have hl100 : 100 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl4η : (4 / η) ^ 2 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl10η : 10 / η ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlA1 : 1000 * (Real.log A₁ + |Cm| * (1 + 1 / η)) ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlL : Real.log (2000 * Lη) / η ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlC3 : 806400 * 2 ^ K * (1 + C3p) / c2 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlM : Real.log (M1 + M2 + M3 + 1) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlR : 80 * CR * A / c2 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlpos : 0 < l := by linarith
  have hpowH : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (x * l) := fun x => rpow_eq_exp_log hHpos x
  have hexp_ge : ∀ (x b : ℝ), 0 < b → Real.log b ≤ x * l → b ≤ (H : ℝ) ^ x := by
    intro x b hb h; rw [hpowH, ← Real.exp_log hb]; exact Real.exp_le_exp.2 h
  have hHM : M1 + M2 + M3 + 1 ≤ H := by
    have h1 := hexp_ge 1 (M1 + M2 + M3 + 1) (by linarith) (by linarith)
    rwa [Real.rpow_one] at h1
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH2R : (2 : ℝ) ≤ H := by
    have h1 : (Real.exp 1) ≤ H := by
      have h2 := hexp_ge 1 (Real.exp 1) (Real.exp_pos 1) (by rw [Real.log_exp]; linarith)
      rwa [Real.rpow_one] at h2
    have := Real.exp_one_gt_d9; linarith
  have hH2 : 2 ≤ H := by exact_mod_cast hH2R
  have hηl : 10 ≤ η * l := by
    have h1 := mul_le_mul_of_nonneg_left hl10η hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h1
  set y : ℝ := (H : ℝ) ^ η with hydef
  have hy2000 : 2000 * Lη ≤ y := hexp_ge η _ (by positivity) (by
    have h1 := mul_le_mul_of_nonneg_left hlL hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h1)
  have hy2 : 2 ≤ y := by linarith
  have hyH : y ≤ H := by
    calc y ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = H := Real.rpow_one _
  set Z₁ : ℝ := Real.exp (l ^ (1 / 4 : ℝ)) with hZ₁
  have hl14 : l ^ (1 / 4 : ℝ) ≤ η * l / 4 := by
    have h1 : l ^ (1 / 4 : ℝ) * l ^ (3 / 4 : ℝ) = l := by rw [← Real.rpow_add hlpos]; norm_num
    have h2 : l ^ (1 / 2 : ℝ) ≤ l ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : 4 / η ≤ l ^ (1 / 2 : ℝ) := by
      calc 4 / η = ((4 / η) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by
            rw [show ((4 / η) ^ (2 : ℝ)) = (4 / η) ^ (2 : ℕ) by norm_cast]; exact hl4η) (by norm_num)
    have h6 : 0 < l ^ (1 / 4 : ℝ) := by positivity
    have h7 : l ^ (1 / 4 : ℝ) * (4 / η) ≤ l := by
      calc l ^ (1 / 4 : ℝ) * (4 / η) ≤ l ^ (1 / 4 : ℝ) * l ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (h3.trans h2) h6.le
        _ = l := h1
    rw [mul_div_assoc', div_le_iff₀ hη] at h7
    linarith
  have hl14pos : 1 ≤ l ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hZ₁2 : 2 ≤ Z₁ := by
    have := Real.add_one_le_exp (l ^ (1 / 4 : ℝ)); rw [hZ₁]; linarith
  have hZ₁l : l ^ 2 / 40320 ≤ Z₁ := by
    have h1 := Real.pow_div_factorial_le_exp (l ^ (1 / 4 : ℝ)) (by positivity) 8
    have e : (l ^ (1 / 4 : ℝ)) ^ 8 = l ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]; norm_num
    rw [e] at h1
    have h8 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8] at h1; exact h1
  set X : ℝ := (H : ℝ) ^ (3 * η) with hXdef
  have hlogX : Real.log X = 3 * η * l := Real.log_rpow hHpos _
  have hX3 : 3 ≤ X := hexp_ge _ 3 (by norm_num) (by
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    nlinarith)
  have hZX : 2 * (Z₁ + 1) ^ 2 / X ≤ 1 := by
    rw [div_le_one (by linarith)]
    have h1 : (Z₁ + 1) ^ 2 ≤ 4 * Real.exp (2 * l ^ (1 / 4 : ℝ)) := by
      have h2 : (Z₁ + 1) ^ 2 ≤ (2 * Z₁) ^ 2 := by nlinarith
      have h3 : (2 * Z₁) ^ 2 = 4 * Real.exp (2 * l ^ (1 / 4 : ℝ)) := by
        rw [hZ₁, mul_pow, ← Real.exp_nat_mul]; push_cast; ring
      linarith
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have h2 : 8 * Real.exp (2 * l ^ (1 / 4 : ℝ)) ≤ X := by
      rw [hXdef, hpowH]
      calc 8 * Real.exp (2 * l ^ (1 / 4 : ℝ)) = Real.exp (Real.log 8 + 2 * l ^ (1 / 4 : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (3 * η * l) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  -- partition of P
  set P₀ := P.filter (fun p => (ord2 p : ℝ) ≤ Z₁) with hP₀
  set Qd := P.filter (fun p => Z₁ < ord2 p ∧ (ord2 p : ℝ) < y ∧ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)) with hQd
  set Qs := P.filter (fun p => Z₁ < ord2 p ∧ (ord2 p : ℝ) < y ∧ ¬ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)) with hQs
  set T := P.filter (fun p => y ≤ ord2 p ∧ (p : ℝ) ≤ A₁ * H) with hT
  set R1 := P.filter (fun p => y ≤ ord2 p ∧ A₁ * H < p ∧ (p : ℝ) ≤ (H : ℝ) ^ (4 : ℕ)) with hR1
  set R2 := P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < H) with hR2
  set R3 := P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ H ≤ ord2 p) with hR3
  set Rem := Qs ∪ R1 ∪ R2 ∪ R3 with hRem
  have hcov : P ⊆ P₀ ∪ Qd ∪ T ∪ Rem := by
    intro p hp
    rcases le_or_gt (ord2 p : ℝ) Z₁ with h1 | h1
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hp, h1⟩))))))
    rcases lt_or_ge (ord2 p : ℝ) y with h2 | h2
    · by_cases h3 : (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h1, h2, h3⟩))))))
      · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl
          (mem_filter.2 ⟨hp, h1, h2, h3⟩))))))))
    rcases le_or_gt (p : ℝ) (A₁ * H) with h4 | h4
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h4⟩))))
    rcases le_or_gt (p : ℝ) ((H : ℝ) ^ (4 : ℕ)) with h5 | h5
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr
        (mem_filter.2 ⟨hp, h2, h4, h5⟩))))))))
    rcases lt_or_ge (ord2 p) H with h6 | h6
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h5, h6⟩))))))
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h5, h6⟩))))
  -- MS♮
  have hP₀prop : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Real.exp (Real.log H ^ (1 / 4 : ℝ)) := by
    intro p hp; rw [hP₀, mem_filter] at hp; exact ⟨(hP p hp.1).1, (hP p hp.1).2, hp.2⟩
  have hQdprop : ∀ q ∈ Qd, q.Prime ∧ q ≠ 2 ∧ Real.exp (Real.log H ^ (1 / 4 : ℝ)) < ord2 q ∧
      (ord2 q : ℝ) < (H : ℝ) ^ η ∧ (q : ℝ) < (ord2 q : ℝ) ^ (3 : ℝ) := by
    intro q hq; rw [hQd, mem_filter] at hq
    exact ⟨(hP q hq.1).1, (hP q hq.1).2, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  obtain ⟨wm, wp, -, hsand, hlow, -, hgap, hmix⟩ := hH0ms H hHms P₀ Qd r hP₀prop hQdprop
  set Pi0 := Vprod (P₀ ∪ Qd) with hPi0def
  set κ : ℝ := c * η ^ 2 / (4 * (C' + 1)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ4 : κ ≤ c * η ^ 2 / 4 := by
    rw [hκ]; apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith
  have hTprop : ∀ p ∈ T, p.Prime ∧ y < p ∧ (p : ℝ) ≤ A₁ * H := by
    intro p hp; rw [hT, mem_filter] at hp
    have hlt := ord2_lt (hP p hp.1).1 (hP p hp.1).2
    exact ⟨(hP p hp.1).1, lt_of_le_of_lt hp.2.1 (by exact_mod_cast hlt), hp.2.2⟩
  have hTpos : ∀ p ∈ T, 1 ≤ p := fun p hp => (hTprop p hp).1.one_lt.le
  have hT2 : ∀ p ∈ T, 2 ≤ p := fun p hp => (hTprop p hp).1.two_le
  have hmix' : ∀ J ⊆ T, J.card ≤ dep → ∀ w ∈ [wm, wp],
      |boxMean K H (fun x => avoidI P₀ r x * w.eval r x * xS J r x)
        - boxMean K H (fun x => avoidI P₀ r x * w.eval r x) / (∏ p ∈ J, (p : ℝ))|
        ≤ εm * Pi0 / (∏ p ∈ J, (p : ℝ)) := by
    intro J hJ hJc w hw
    refine hmix J r hJc (fun p hp => ?_) w hw
    have h1 := hJ hp; rw [hT, mem_filter] at h1
    exact ⟨(hP p h1.1).1, h1.2.2, h1.2.1⟩
  -- tail
  have hlam : ∑ p ∈ T, 1 / (p : ℝ) ≤ Real.log (1 / η) + 1 / 1000 := by
    have h1 := lam_le Bm Cm hMert H η A₁ hη (by linarith) hA₁ hH2 hy2 T hTprop
    have h2 : (Real.log A₁ + |Cm| + |Cm| / η) / Real.log H ≤ 1 / 1000 := by
      rw [← hldef, div_le_iff₀ hlpos]
      have : Real.log A₁ + |Cm| + |Cm| / η = Real.log A₁ + |Cm| * (1 + 1 / η) := by ring
      linarith
    linarith
  obtain ⟨hbonf, hbr⟩ := nck_tail T dep hdepodd c κ εm η y hc hη hκ0 hκ4 rfl hT2
    (fun p hp => (hTprop p hp).2.1) hy2000 hlogη hlam hdepb
  -- Π
  have hS : ∀ p ∈ P₀ ∪ Qd, p.Prime := by
    intro p hp; rw [mem_union] at hp
    rcases hp with h | h
    · rw [hP₀, mem_filter] at h; exact (hP p h.1).1
    · rw [hQd, mem_filter] at h; exact (hP p h.1).1
  have hbig : (((P₀ ∪ Qd).filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ (Z₁ + 1) ^ 2 := by
    have hsub : (P₀ ∪ Qd).filter (fun p : ℕ => X < (p : ℝ)) ⊆ P.filter (fun p => ord2 p ≤ ⌊Z₁⌋₊) := by
      intro p hp
      rw [mem_filter, mem_union] at hp
      rcases hp.1 with h | h
      · rw [hP₀, mem_filter] at h
        rw [mem_filter]; exact ⟨h.1, Nat.le_floor h.2⟩
      · exfalso
        rw [hQd, mem_filter] at h
        have hd0 : (0 : ℝ) ≤ ord2 p := by positivity
        have h1 : (ord2 p : ℝ) ^ (3 : ℝ) ≤ y ^ (3 : ℝ) := Real.rpow_le_rpow hd0 h.2.2.1.le (by norm_num)
        have h2 : y ^ (3 : ℝ) = X := by
          rw [hydef, hXdef, ← Real.rpow_mul hHpos.le]; ring_nf
        linarith [hp.2, h.2.2.2]
    have h1 := card_le_card hsub
    have h2 := card_ord_le_le P hP ⌊Z₁⌋₊
    have h3 : ((⌊Z₁⌋₊ + 1 : ℕ) : ℝ) ≤ Z₁ + 1 := by
      push_cast; linarith [Nat.floor_le (show 0 ≤ Z₁ by linarith)]
    have h4 : (((P₀ ∪ Qd).filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ ((⌊Z₁⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h1.trans h2
    exact h4.trans (pow_le_pow_left₀ (by positivity) h3 2)
  have hPi0_ge : cP0 / (3 * η * l) ≤ Pi0 :=
    nck_Pi Bm Cm hMert (P₀ ∪ Qd) X Z₁ η l hX3 hS hbig hZX hlogX hη hlpos
  have hPi0nn : 0 ≤ Pi0 := le_trans (by positivity) hPi0_ge
  -- main inequality
  have hmain := nck_main (K := K) H (by omega) P P₀ Qd T Rem r hcov wm wp
    dep hdepodd c κ εm Pi0 hc.le hκ0 (by positivity) hPi0nn hsand hlow hgap hmix' hTpos hbonf
  have hbrack : c2 / l ≤ c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0) := by
    have e1 : c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        = Pi0 * (c * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)) := by ring
    rw [e1]
    have h2 : cP0 / (3 * η * l) * (8 / 10 * (c * η)) = c2 / l := by
      rw [hc2]; field_simp
    calc c2 / l = cP0 / (3 * η * l) * (8 / 10 * (c * η)) := h2.symm
      _ ≤ Pi0 * (8 / 10 * (c * η)) := mul_le_mul_of_nonneg_right hPi0_ge (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr hPi0nn
  -- removed primes
  have hPcard : (P.card : ℝ) ≤ A * H :=
    card_le_budget P A H (fun q hq => (hP q hq).1.two_le) hprod
  have hHK : (0 : ℝ) < (H : ℝ) ^ K := by positivity
  have hQs_cost := nck_cost_Qs K H r P hP Z₁ y l c2 C3 hHpos hyH hZ₁2 hlpos hZ₁l hc2pos hlC3
    (fun q hq hq2 hd2 hdH => hAt3 K hK3 hKe H q r hq hq2 hd2 hdH)
  have hR1_cost := nck_cost_R1 K H r P hP A A₁ η εB y l c2 hHpos hH1 hH2R hldef hlpos hη hη10 hεB hεB2
    hydef hKηε hA hA₁ hc2pos hA₁' (by linarith) hprod hPcard
    (fun q hq hq2 hT => hbc K H q r hq hq2 hT)
  have hR2_cost := nck_cost_R2 K H r P hP A η y l c2 CD hHpos hH1 hldef hlpos hη hydef hy2 hA hc2pos
    (by linarith) hPcard (fun q hq hq2 hd2 hdH => hAtD K hKD hKe H q r hq hq2 hd2 hdH)
  have hR3_cost := nck_cost_R3 K H r P hP A y l c2 cR CR hHpos hH1 hldef hlpos hA hc2pos hcR hCR hK4
    (by linarith) hlR hPcard hRud
  set B10 : ℝ := c2 * (H : ℝ) ^ K / (10 * l) with hB10
  have hRem_cost : ∑ p ∈ Rem, (((box K H).filter (hit p r)).card : ℝ) ≤ 5 * B10 := by
    have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ p ∈ S, (((box K H).filter (hit p r)).card : ℝ) :=
      fun S => Finset.sum_nonneg (fun _ _ => by positivity)
    have hu : ∀ S1 S2 : Finset ℕ, ∑ p ∈ S1 ∪ S2, (((box K H).filter (hit p r)).card : ℝ)
        ≤ ∑ p ∈ S1, (((box K H).filter (hit p r)).card : ℝ)
          + ∑ p ∈ S2, (((box K H).filter (hit p r)).card : ℝ) := by
      intro S1 S2
      rw [← Finset.sum_union_inter]
      have := hnn (S1 ∩ S2); linarith
    have h1 := hu (Qs ∪ R1 ∪ R2) R3
    have h2 := hu (Qs ∪ R1) R2
    have h3 := hu Qs R1
    linarith
  have hfinal : (H : ℝ) ^ K * (c2 / l) - 5 * B10 ≤ boxSurvivors K H P r := by
    have h1 := mul_le_mul_of_nonneg_left hbrack hHK.le
    linarith
  have e1 : (H : ℝ) ^ K * (c2 / l) - 5 * B10 = c2 / 2 * (H : ℝ) ^ K / Real.log H := by
    rw [hB10, ← hldef]; field_simp; ring
  linarith

end E3
