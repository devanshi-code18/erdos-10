import E3.TRTail

/-!
# Theorem R: `TailSieveR` from the level of distribution, the β-sieve fundamental lemma and the masses

`tailSieve_of : BourgainArbitrary → BetaSieveFL → TRMassR → TailSieveR`.
-/

namespace E3

namespace R

open Finset Real

open Classical in
/-- Odd stops cost at most twice the non-spread and full-size masses. -/
theorem stops_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (D : ℝ) (M : ℕ) (ε : ℝ) (sm : ℕ) (hsm : 0 < sm)
    (pr : Finset ℕ → ℝ) (hpr0 : ∀ d, 0 ≤ pr d) (hmono : ∀ d a, a ∈ d → pr d ≤ pr (d.erase a))
    (hT : ∀ S ∈ treeR P D 1 M ε sm, pr S ≤ 2 * (1 / ∏ s ∈ S, (s : ℝ)))
    (hsp : ∀ d ∈ E3.RT.bdry P (treeR P D 1 M ε sm), spreadR M ε d → d.card = sm →
      pr d ≤ 2 * (1 / ∏ s ∈ d, (s : ℝ))) :
    ∑ d ∈ (E3.RT.bdry P (treeR P D 1 M ε sm)).filter (fun d => Odd d.card), pr d
      ≤ 2 * (∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
          ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)),
            (1 : ℝ) / ∏ s ∈ S, (s : ℝ))
        + 2 * ∑ d ∈ P.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) := by
  set T := treeR P D 1 M ε sm
  set B := (E3.RT.bdry P T).filter (fun d => Odd d.card)
  -- data of a stop
  have hdata : ∀ d ∈ B, ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ d.erase a ∈ T ∧ d ⊆ P ∧
      (¬ spreadR M ε d ∨ (spreadR M ε d ∧ d.card = sm)) := by
    intro d hd
    obtain ⟨hdP, a, ha, hmin, haT, hfail⟩ := bdry_fail (mem_filter.1 hd).1
    have hodd := (mem_filter.1 hd).2
    have hcard : (d.erase a).card + 1 = d.card := card_erase_add_one ha
    have hins : insert a (d.erase a) = d := insert_erase ha
    refine ⟨a, ha, hmin, haT, hdP, ?_⟩
    have hgate : gateQ D 1 (d.erase a) a := by
      intro h1
      exfalso
      obtain ⟨k, hk⟩ := hodd
      omega
    have hTsp := treeR_spread hsm haT
    by_cases hs : spreadR M ε d
    · right
      refine ⟨hs, ?_⟩
      have : ¬ (d.erase a).card + 1 < sm := fun h => hfail ⟨hgate, by rw [hins]; exact hs, h⟩
      omega
    · left; exact hs
  let mn : Finset ℕ → ℕ := fun d => if h : d.Nonempty then d.min' h else 0
  have hmn : ∀ d ∈ B, ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ mn d = a := by
    intro d hd
    obtain ⟨a, ha, hmin, -⟩ := hdata d hd
    have hne : d.Nonempty := ⟨a, ha⟩
    refine ⟨a, ha, hmin, ?_⟩
    simp only [mn, dif_pos hne]
    exact le_antisymm (min'_le d a ha) (hmin _ (min'_mem d hne))
  have hdata' : ∀ d ∈ B, mn d ∈ d ∧ (∀ x ∈ d, mn d ≤ x) ∧ d.erase (mn d) ∈ T ∧ d ⊆ P ∧
      (¬ spreadR M ε d ∨ (spreadR M ε d ∧ d.card = sm)) := by
    intro d hd
    obtain ⟨a, ha, hmin, haT, hdP, hcase⟩ := hdata d hd
    obtain ⟨a', ha', hmin', hmn'⟩ := hmn d hd
    have : a = a' := le_antisymm (hmin a' ha') (hmin' a ha)
    rw [hmn', ← this]
    exact ⟨ha, hmin, haT, hdP, hcase⟩
  rw [← sum_filter_add_sum_filter_not B (fun d => ¬ spreadR M ε d)]
  apply add_le_add
  · -- non-spread stops
    have h1 : ∀ d ∈ B.filter (fun d => ¬ spreadR M ε d), pr d ≤ 2 * (1 / ∏ s ∈ d.erase (mn d), (s : ℝ)) := by
      intro d hd
      obtain ⟨hmem, _, hT', _, _⟩ := hdata' d (mem_filter.1 hd).1
      exact (hmono d (mn d) hmem).trans (hT _ hT')
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hrhs : ∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ)
        = ∑ x ∈ ((P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm)) ×ˢ P).filter
            (fun x => (∀ s ∈ x.1, x.2 < s) ∧ ¬ spreadR M ε (insert x.2 x.1)), (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ) := by
      conv_rhs => rw [sum_filter, sum_product]
      refine sum_congr rfl (fun S _ => ?_)
      rw [sum_filter]
    rw [hrhs]
    have hinj : Set.InjOn (fun d : Finset ℕ => (d.erase (mn d), mn d)) ↑(B.filter (fun d => ¬ spreadR M ε d)) := by
      intro d₁ h₁ d₂ h₂ h
      rw [mem_coe] at h₁ h₂
      have e1 := (hdata' d₁ (mem_filter.1 h₁).1).1
      have e2 := (hdata' d₂ (mem_filter.1 h₂).1).1
      simp only [Prod.mk.injEq] at h
      rw [← insert_erase e1, ← insert_erase e2, h.1, h.2]
    have himg := sum_image (f := fun x : Finset ℕ × ℕ => (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ)) hinj
    rw [← himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      obtain ⟨hmem, hmin, hT', hdP, _⟩ := hdata' d (mem_filter.1 hd).1
      have hns := (mem_filter.1 hd).2
      obtain ⟨hsp', hcard⟩ := treeR_spread hsm hT'
      simp only [mem_filter, mem_product, mem_powerset]
      refine ⟨⟨⟨(erase_subset _ _).trans hdP, hsp', hcard⟩, hdP hmem⟩, ?_, ?_⟩
      · intro s hs
        exact lt_of_le_of_ne (hmin s (mem_of_mem_erase hs)) (Ne.symm (ne_of_mem_erase hs))
      · rw [insert_erase hmem]; exact hns
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  · -- spread full-size stops
    have h1 : ∀ d ∈ B.filter (fun d => ¬ ¬ spreadR M ε d), pr d ≤ 2 * (1 / ∏ s ∈ d, (s : ℝ)) := by
      intro d hd
      have hdB := (mem_filter.1 hd).1
      obtain ⟨_, _, _, _, hcase⟩ := hdata' d hdB
      have hs : spreadR M ε d := by have := (mem_filter.1 hd).2; push_neg at this; exact this
      rcases hcase with h | ⟨_, hc⟩
      · exact absurd hs h
      · exact hsp d (mem_filter.1 hdB).1 hs hc
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      have hdB := (mem_filter.1 hd).1
      obtain ⟨_, _, _, hdP, hcase⟩ := hdata' d hdB
      have hs : spreadR M ε d := by have := (mem_filter.1 hd).2; push_neg at this; exact this
      rcases hcase with h | ⟨_, hc⟩
      · exact absurd hs h
      · simp only [mem_filter, mem_powerset]; exact ⟨hdP, hc⟩
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma pS_mul_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    MS.pS S * ((∏ p ∈ S, p : ℕ) : ℝ) = 1 := by
  unfold MS.pS
  rw [Nat.cast_prod, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have : (0 : ℝ) < p := by exact_mod_cast hS p hp
  field_simp

lemma pS_eq_inv (S : Finset ℕ) : MS.pS S = 1 / ∏ s ∈ S, (s : ℝ) := by
  unfold MS.pS; exact prod_inv_eq S

lemma pS_nonneg (S : Finset ℕ) : 0 ≤ MS.pS S := by
  unfold MS.pS; exact prod_nonneg (fun _ _ => by positivity)

/-- Relative level error from `|N·pr − 1| ≤ η`. -/
lemma rel_err {pr N g η : ℝ} (hgN : g * N = 1) (hg : 0 ≤ g) (h : |N * pr - 1| ≤ η) :
    |pr - g| ≤ η * g := by
  have e : pr - g = g * (N * pr - 1) := by
    have : g * N * pr = pr := by rw [hgN, one_mul]
    linarith [this]
  rw [e, abs_mul, abs_of_nonneg hg]
  nlinarith [abs_nonneg (N * pr - 1)]

lemma rpow_neg_nat_eq (L : ℝ) (hL : 0 < L) (k : ℕ) : L ^ (-(k : ℝ)) = (L⁻¹) ^ k := by
  rw [Real.rpow_neg hL.le, Real.rpow_natCast, inv_pow]

/-- Real-number bookkeeping of the assemblies. -/
lemma bookkeeping (V Pi NS SZ η εF L A B : ℝ) (hL : 10 ≤ L) (hV : 1 / L ≤ V)
    (hNS : NS ≤ L ^ (-(6 : ℝ))) (hSZ : SZ ≤ L ^ (-(6 : ℝ))) (hPi : Pi ≤ L) (hPi0 : 0 ≤ Pi)
    (hη : η ≤ 1 / 1000 * L ^ (-(2 : ℝ))) (hεF : εF ≤ 1 / 200) (hB : B ≤ 2 * NS + 2 * SZ) :
    εF * V + (NS + SZ) * Pi + η * Pi + B ≤ 1 / 100 * V := by
  have hL0 : 0 < L := by linarith
  set u := L⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hL0
  have hu1 : u ≤ 1 / 10 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hPiu : Pi * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hL0]; exact hPi
  have h6 : L ^ (-(6 : ℝ)) = u ^ 6 := by exact_mod_cast rpow_neg_nat_eq L hL0 6
  have h2 : L ^ (-(2 : ℝ)) = u ^ 2 := by exact_mod_cast rpow_neg_nat_eq L hL0 2
  rw [h6] at hNS hSZ; rw [h2] at hη
  have hVu : u ≤ V := by rw [hu, ← one_div]; exact hV
  have hNS0 : NS + SZ ≤ 2 * u ^ 6 := by linarith
  have c1 : (NS + SZ) * Pi ≤ 2 * u ^ 5 := by
    calc (NS + SZ) * Pi ≤ (2 * u ^ 6) * Pi := mul_le_mul_of_nonneg_right hNS0 hPi0
      _ = 2 * u ^ 5 * (Pi * u) := by ring
      _ ≤ 2 * u ^ 5 * 1 := mul_le_mul_of_nonneg_left hPiu (by positivity)
      _ = 2 * u ^ 5 := by ring
  have c2 : η * Pi ≤ u / 1000 := by
    calc η * Pi ≤ (1 / 1000 * u ^ 2) * Pi := mul_le_mul_of_nonneg_right hη hPi0
      _ = u / 1000 * (Pi * u) := by ring
      _ ≤ u / 1000 * 1 := mul_le_mul_of_nonneg_left hPiu (by positivity)
      _ = u / 1000 := by ring
  have c3 : B ≤ 4 * u ^ 6 := by linarith
  have hV0 : 0 ≤ V := le_trans hu0.le hVu
  have c4 : εF * V ≤ 1 / 200 * V := mul_le_mul_of_nonneg_right hεF hV0
  have hu4 : u ^ 4 ≤ 1 / 10000 := by
    calc u ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ hu0.le hu1 4
      _ = 1 / 10000 := by norm_num
  have hu5 : u ^ 5 ≤ u * (1 / 10000) := by
    calc u ^ 5 = u * u ^ 4 := by ring
      _ ≤ u * (1 / 10000) := mul_le_mul_of_nonneg_left hu4 hu0.le
  have hu6 : u ^ 6 ≤ u * (1 / 10000) := by
    have : u ^ 6 ≤ u ^ 5 := by
      calc u ^ 6 = u ^ 5 * u := by ring
        _ ≤ u ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = u ^ 5 := by ring
    linarith
  linarith

/-- Choice of `c₀` and the analytic side conditions on `E`. -/
lemma fl_params (Kd : ℝ) (hKd : 1 ≤ Kd) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 100 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
      2 ≤ (⌊(E : ℝ) ^ c⌋₊ : ℝ) + 1 ∧
      ((⌊(E : ℝ) ^ c⌋₊ : ℝ) + 1) ^ (10 : ℝ) ≤ (E : ℝ) ^ ((3 : ℝ) / 20) ∧
      Real.exp (10 - Real.log ((E : ℝ) ^ ((3 : ℝ) / 20)) / Real.log ((⌊(E : ℝ) ^ c⌋₊ : ℝ) + 1)) * Kd ^ 10
        ≤ 1 / 200 ∧
      (E : ℝ) ^ c ≤ (E : ℝ) ^ ((3 : ℝ) / 20) ∧
      ((E : ℝ) ^ ((3 : ℝ) / 20) * (E : ℝ) ^ c) ^ 3 ≤ (E : ℝ) ^ ((3 : ℝ) / 5) ∧
      140 ≤ Real.log E := by
  have hlK : 0 ≤ Real.log Kd := Real.log_nonneg hKd
  have hl200 : 0 < Real.log 200 := Real.log_pos (by norm_num)
  set Q : ℝ := 10 + 10 * Real.log Kd + Real.log 200 with hQ
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  refine ⟨min (1 / 100) (3 / 40 / Q), lt_min (by norm_num) (by positivity), min_le_left _ _, fun c hc hcc => ?_⟩
  refine ⟨Real.exp (max 140 (1 / c)) + 1, fun E hE => ?_⟩
  have hE0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) hE
  have hlog : max 140 (1 / c) ≤ Real.log E := by
    rw [Real.le_log_iff_exp_le hE0]; linarith
  have hL140 : 140 ≤ Real.log E := le_trans (le_max_left _ _) hlog
  have hLc : 1 / c ≤ Real.log E := le_trans (le_max_right _ _) hlog
  have hE1 : (1 : ℝ) ≤ E := by
    have := Real.add_one_le_exp (max 140 (1 / c)); have := Real.exp_pos (max 140 (1 / c)); linarith
  have hc100 : c ≤ 1 / 100 := hcc.trans (min_le_left _ _)
  have hcQ : c ≤ 3 / 40 / Q := hcc.trans (min_le_right _ _)
  set x : ℝ := (E : ℝ) ^ c with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hE1 hc.le
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 with hz
  have hfl1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hx1
  have hz2 : 2 ≤ z := by rw [hz]; linarith
  have hzx : z ≤ 2 * x := by have := Nat.floor_le (by linarith : (0:ℝ) ≤ x); rw [hz]; linarith
  have hz0 : 0 < z := by linarith
  set L := Real.log E with hL
  -- z^10 ≤ D
  have hD : z ^ (10 : ℝ) ≤ (E : ℝ) ^ ((3 : ℝ) / 20) := by
    have h1 : z ^ (10 : ℝ) ≤ (2 * x) ^ (10 : ℝ) := Real.rpow_le_rpow hz0.le hzx (by norm_num)
    have h2 : (2 * x) ^ (10 : ℝ) = 1024 * (E : ℝ) ^ (10 * c) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), hx, ← Real.rpow_mul hE0.le]
      norm_num; ring_nf
    have h3 : (E : ℝ) ^ (10 * c) ≤ (E : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
    have h4 : (1024 : ℝ) ≤ (E : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hE0]
      have h5 : (7 : ℝ) ≤ Real.log E * (1 / 20) := by rw [← hL]; linarith
      have h6 : Real.exp 7 ≤ Real.exp (Real.log E * (1 / 20)) := Real.exp_le_exp.2 h5
      have h7 : (1024 : ℝ) ≤ Real.exp 7 := by
        have he := Real.exp_one_gt_d9
        have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have : (2.7182818283 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
        nlinarith
      linarith
    have h8 : (E : ℝ) ^ ((3 : ℝ) / 20) = (E : ℝ) ^ ((1 : ℝ) / 20) * (E : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hE0]; norm_num
    rw [h8]
    calc z ^ (10 : ℝ) ≤ 1024 * (E : ℝ) ^ (10 * c) := h1.trans h2.le
      _ ≤ (E : ℝ) ^ ((1 : ℝ) / 20) * (E : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
  -- FL error
  have hFL : Real.exp (10 - Real.log ((E : ℝ) ^ ((3 : ℝ) / 20)) / Real.log z) * Kd ^ 10 ≤ 1 / 200 := by
    have hlD : Real.log ((E : ℝ) ^ ((3 : ℝ) / 20)) = 3 / 20 * L := by rw [Real.log_rpow hE0]
    have hlz0 : 0 < Real.log z := Real.log_pos (by linarith)
    have hlz : Real.log z ≤ 2 * c * L := by
      have h1 : Real.log z ≤ Real.log (2 * x) := Real.log_le_log hz0 hzx
      have h2 : Real.log (2 * x) = Real.log 2 + c * L := by
        rw [Real.log_mul (by norm_num) (by linarith), hx, Real.log_rpow hE0]
      have h3 : Real.log 2 ≤ c * L := by
        have := Real.log_two_lt_d9
        have : 1 ≤ c * L := by rw [div_le_iff₀ hc] at hLc; linarith
        linarith
      linarith
    have hratio : 3 / (40 * c) ≤ Real.log ((E : ℝ) ^ ((3 : ℝ) / 20)) / Real.log z := by
      rw [hlD, le_div_iff₀ hlz0]
      have hL0 : 0 < L := by linarith
      calc 3 / (40 * c) * Real.log z ≤ 3 / (40 * c) * (2 * c * L) :=
            mul_le_mul_of_nonneg_left hlz (by positivity)
        _ = 3 / 20 * L := by field_simp; ring
    have hQc : Q ≤ 3 / (40 * c) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hQ0] at hcQ; linarith
    have hexp : Real.exp (10 - Real.log ((E : ℝ) ^ ((3 : ℝ) / 20)) / Real.log z)
        ≤ Real.exp (-(10 * Real.log Kd) - Real.log 200) := Real.exp_le_exp.2 (by rw [hQ] at hQc; linarith)
    have hK10 : Real.exp (-(10 * Real.log Kd) - Real.log 200) * Kd ^ 10 = 1 / 200 := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num)]
      rw [show 10 * Real.log Kd = Real.log (Kd ^ 10) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      have : (0 : ℝ) < Kd ^ 10 := by positivity
      field_simp
    calc _ ≤ Real.exp (-(10 * Real.log Kd) - Real.log 200) * Kd ^ 10 :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = 1 / 200 := hK10
  refine ⟨hz2, hD, hFL, Real.rpow_le_rpow_of_exponent_le hE1 (by linarith), ?_, hL140⟩
  rw [← Real.rpow_add hE0, ← Real.rpow_natCast, ← Real.rpow_mul hE0.le]
  exact Real.rpow_le_rpow_of_exponent_le hE1 (by push_cast; linarith)

lemma Ptail_mem {E : ℕ} {ε₁ c : ℝ} {p : ℕ} (hp : p ∈ Ptail E ε₁ c) :
    p.Prime ∧ Ypar E < p ∧ p ≤ ⌊(E : ℝ) ^ c⌋₊ := by
  unfold Ptail at hp
  rw [mem_filter, mem_range] at hp
  exact ⟨hp.2.1, hp.2.2.1, by omega⟩

lemma probJ_mono {K : ℕ} (J : ℕ) (e₁ e₂ : (Fin K → ℕ) → Prop) [DecidablePred e₁] [DecidablePred e₂]
    (h : ∀ j, e₁ j → e₂ j) :
    probJ J e₁ ≤ probJ J e₂ := by
  unfold probJ
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun j _ hj => h j hj))

lemma probJ_nonneg {K : ℕ} (J : ℕ) (e : (Fin K → ℕ) → Prop) [DecidablePred e] : 0 ≤ probJ J e := by
  unfold probJ; positivity

set_option maxHeartbeats 2000000 in
open Classical in
/-- **`TailSieveR`** from Bourgain, the β-sieve fundamental lemma and the masses. -/
theorem tailSieve_of (hB : BourgainArbitrary) (hFL : MS.BetaSieveFL) (hMass : TRMassR) : TailSieveR := by
  intro ε₁ hε₁ hε₁'
  have hε : 0 < epsR ε₁ := by unfold epsR; positivity
  obtain ⟨δ, hδ, hδ1, hlev⟩ := level_box hB (epsR ε₁) hε
  refine ⟨2 * ⌈10 / δ⌉₊, fun K hK hKe => ?_⟩
  have hδK : 10 ≤ δ * K := by
    have h1 : 10 / δ ≤ (⌈10 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2 * ⌈10 / δ⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
    push_cast at h2
    have h3 : 10 / δ ≤ K := by
      have : (0 : ℝ) ≤ ⌈10 / δ⌉₊ := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hδ] at h3; linarith
  obtain ⟨Kd, hKd1, hKd⟩ := MS.refMertens_filter_bounds
  obtain ⟨c₀, hc₀, hc₀1, hpar⟩ := fl_params (1 + Kd / Real.log 2)
    (le_add_of_nonneg_right (div_nonneg (by linarith) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le))
  refine ⟨c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨E₁, hE₁⟩ := hMass ε₁ hε₁ hε₁' c hc (hcc.trans hc₀1)
  obtain ⟨E₂, hE₂⟩ := eta_small K δ hδK (1 / 1000) (by norm_num)
  obtain ⟨E₃, hE₃⟩ := hpar c hc hcc
  refine ⟨max (max E₁ E₂) E₃, fun E hE n β => ?_⟩
  obtain ⟨hNS, hSZ, hEU, hVL, hJL⟩ := hE₁ E (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hE)
  have hη := hE₂ E (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hE)
  obtain ⟨hz2, hzD, hεF, hxD, hcube, hL140⟩ := hE₃ E (le_trans (le_max_right _ _) hE)
  -- notation
  set P := Ptail E ε₁ c with hPdef
  set Y := Ypar E with hYdef
  set Mm := Mlcm Y with hMm
  set J := Jlen E with hJdef
  set sm := smaxR E with hsm
  set ε := epsR ε₁ with hεdef
  set D : ℝ := (E : ℝ) ^ ((3 : ℝ) / 20) with hDdef
  set x : ℝ := (E : ℝ) ^ c with hxdef
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 with hzdef
  set L := Real.log E with hLdef
  set η : ℝ := (2 : ℝ) ^ K * (2 ^ sm * (Y : ℝ) ^ (1 - δ * K)) with hηdef
  set T := treeR P D 1 Mm ε sm with hTdef
  set G := P.powerset.filter (MS.GateOK 10 D D 0 1) with hGdef
  set pr : Finset ℕ → ℝ := fun S => probJ J (fun j => ∀ p ∈ S, hitR p n Mm β j) with hprdef
  set NS := ∑ S ∈ P.powerset.filter (fun S => spreadR Mm ε S ∧ S.card < sm),
      ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR Mm ε (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ) with hNSdef
  set SZ := ∑ d ∈ P.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) with hSZdef
  set Pi := ∏ p ∈ P, (1 + 1 / (p : ℝ)) with hPidef
  set V := Vprod P with hVdef
  set εF := Real.exp (10 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10 with hεFdef
  -- basic facts
  have hE0 : (0 : ℝ) < E := by
    by_contra h; push_neg at h
    have : Real.log E ≤ 0 := Real.log_nonpos (by positivity) (by linarith); linarith
  have hE1 : (1 : ℝ) ≤ E := by
    by_contra h; push_neg at h
    have : Real.log E < 0 := Real.log_neg hE0 h; linarith
  have hY := Ypar_ge E (by linarith)
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := by linarith
    exact_mod_cast this
  have hsm0 : 0 < sm := by
    rw [hsm]; unfold smaxR
    apply Nat.ceil_pos.2
    have : 1 < Real.log E := by linarith
    have := Real.log_pos this
    positivity
  have hPp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ Y < p ∧ (p : ℝ) ≤ x ∧ (p : ℝ) < z := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Ptail_mem hp
    have h4 : (p : ℝ) ≤ x := le_trans (by exact_mod_cast h3) (Nat.floor_le (by positivity))
    have h5 : (p : ℝ) < z := by rw [hzdef]; exact_mod_cast Nat.lt_succ_of_le h3
    exact ⟨h1, by omega, h2, h4, h5⟩
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hPp p hp).1.one_lt.le
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := le_trans (Real.one_le_rpow hE1 (by norm_num)) hJL
    exact_mod_cast this
  have hM0 : 0 < Mm := by
    rw [hMm]; unfold Mlcm
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]; simp
  have hxD' : x ≤ D := hxD
  have hD1 : 1 ≤ D := Real.one_le_rpow hE1 (by norm_num)
  have hcubeJ : (D * x) ^ 3 ≤ J := le_trans hcube hJL
  have hL0 : 0 < L := by linarith
  -- level on spread sets with small product
  have hlevS : ∀ S ⊆ P, spreadR Mm ε S → S.card ≤ sm → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D * x →
      |pr S - MS.pS S| ≤ η * MS.pS S := by
    intro S hSP hsp hcard hprod
    have hSodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hPp p (hSP hp)).1, (hPp p (hSP hp)).2.1⟩
    have hcube' : ((∏ p ∈ S, p : ℕ) : ℝ) ^ 3 ≤ J :=
      le_trans (pow_le_pow_left₀ (by positivity) hprod 3) hcubeJ
    have h1 := hlev K Mm J n β S hM0 hJ1 hSodd hsp hcube'
    have h2 := node_err_le S (Y : ℝ) (δ * K) hY1 (by linarith) (fun p hp => by exact_mod_cast (hPp p (hSP hp)).2.2.1)
    have h3 : (2 : ℝ) ^ S.card ≤ 2 ^ sm := pow_le_pow_right₀ (by norm_num) hcard
    have h4 : (2 : ℝ) ^ K * ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - δ * K) ≤ η := by
      rw [hηdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    exact rel_err (pS_mul_prod S (fun p hp => (hSodd p hp).1.pos)) (pS_nonneg S) (h1.trans h4)
  -- tree nodes
  have hTP : ∀ S ∈ T, S ⊆ P := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hTprod : ∀ S ∈ T, (∏ p ∈ S, (p : ℝ)) ≤ D := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hD1
    · have hch := (mem_filter.1 hS).2
      exact (prod_le_D D x 1 (by norm_num) hxD' S
        (fun p hp => ⟨hP1 p (hTP S hS hp), (hPp p (hTP S hS hp)).2.2.2.1⟩)
        (fun q hq => (hch q hq).1)).1 hne
  have hTlev : ∀ S ∈ T, |pr S - MS.pS S| ≤ η * MS.pS S := by
    intro S hS
    obtain ⟨hsp, hcard⟩ := treeR_spread hsm0 hS
    apply hlevS S (hTP S hS) hsp hcard.le
    rw [Nat.cast_prod]
    exact (hTprod S hS).trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hE1 hc.le))
  have hη1 : η ≤ 1 := by
    have : (1 : ℝ) / 1000 * L ^ (-(2 : ℝ)) ≤ 1 := by
      have : L ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      linarith
    linarith
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  -- step 1: tree inequality
  have hA := E3.RT.avg_lower P T (treeR_prefixClosed P D 1 Mm ε sm) (box K J) (fun _ => 1 / (J : ℝ) ^ K)
    (fun _ _ => by positivity) (hitSet P n Mm β) (fun j _ => hitSet_sub P n Mm β j)
  rw [← probJ_avoid] at hA
  have hT1 : ∑ S ∈ T, (-1 : ℝ) ^ S.card * ∑ j ∈ box K J, (if S ⊆ hitSet P n Mm β j then 1 / (J : ℝ) ^ K else 0)
      = ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S := by
    refine sum_congr rfl (fun S hS => ?_)
    rw [hprdef]; simp only; rw [probJ_sub P S (hTP S hS)]
  have hB1 : ∑ d ∈ (E3.RT.bdry P T).filter (fun d => Odd d.card),
        ∑ j ∈ box K J, (if d ⊆ hitSet P n Mm β j then 1 / (J : ℝ) ^ K else 0)
      = ∑ d ∈ (E3.RT.bdry P T).filter (fun d => Odd d.card), pr d := by
    refine sum_congr rfl (fun d hd => ?_)
    have hdP : d ⊆ P := (bdry_fail (mem_filter.1 hd).1).1
    rw [hprdef]; simp only; rw [probJ_sub P d hdP]
  rw [hT1, hB1] at hA
  -- step 2: main term
  have hmain : (1 - εF) * V - (NS + SZ) * Pi - η * Pi ≤ ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S := by
    have hFLb := (hFL P z D Kd (fun p hp => ⟨(hPp p hp).1, (hPp p hp).2.2.2.2⟩) hz2 hzD hKd1
      (MS.sub_of_uniform Kd (fun R z₁ hR w hw hwz => (hKd R w z₁ hw hwz.le
        (fun p hp => ⟨(hR p hp).1, (hR p hp).2.le⟩)).1) P z
        (fun p hp => ⟨(hPp p hp).1, (hPp p hp).2.2.2.2⟩))).2
    have hsub : T ⊆ G := treeR_sub_gate P D 1 Mm ε sm
    have hsplit : ∑ S ∈ G, (-1 : ℝ) ^ S.card * MS.pS S
        = ∑ S ∈ G \ T, (-1 : ℝ) ^ S.card * MS.pS S + ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S :=
      (sum_sdiff hsub).symm
    have hGT : ∑ S ∈ G \ T, (-1 : ℝ) ^ S.card * MS.pS S ≤ ∑ S ∈ G \ T, MS.pS S := by
      apply sum_le_sum; intro S _
      have h0 := pS_nonneg S
      rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith
    have hprune : ∑ S ∈ G \ T, MS.pS S ≤ (NS + SZ) * Pi := by
      have h1 := gate_minus_tree_le P D 1 Mm ε sm
      have h2 := failPairs_le P hP1 D 1 Mm ε sm hsm0
      calc ∑ S ∈ G \ T, MS.pS S = ∑ S ∈ G \ T, ∏ q ∈ S, (1 / (q : ℝ)) := rfl
        _ ≤ _ := h1
        _ ≤ (NS + SZ) * Pi := mul_le_mul_of_nonneg_right h2 (prod_nonneg (fun p _ => by positivity))
    have hsumT : ∑ S ∈ T, MS.pS S ≤ Pi := by
      calc ∑ S ∈ T, MS.pS S ≤ ∑ S ∈ P.powerset, MS.pS S :=
            sum_le_sum_of_subset_of_nonneg (fun S hS => (mem_filter.1 hS).1) (fun S _ _ => pS_nonneg S)
        _ = Pi := by rw [hPidef, prod_one_add]; rfl
    have hlevsum : ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S - η * Pi ≤ ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S := by
      have : ∀ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S - η * MS.pS S ≤ (-1 : ℝ) ^ S.card * pr S := by
        intro S hS
        have h := abs_le.1 (hTlev S hS)
        rcases neg_one_pow_eq_or ℝ S.card with e | e <;> rw [e] <;> linarith
      have h2 := sum_le_sum this
      rw [sum_sub_distrib, ← mul_sum] at h2
      have : η * ∑ S ∈ T, MS.pS S ≤ η * Pi := mul_le_mul_of_nonneg_left hsumT hη0
      linarith
    linarith
  -- step 3: stops
  have hstops : ∑ d ∈ (E3.RT.bdry P T).filter (fun d => Odd d.card), pr d ≤ 2 * NS + 2 * SZ := by
    apply stops_le P hP1 D Mm ε sm hsm0 pr (fun d => by rw [hprdef]; exact probJ_nonneg _ _)
    · intro d a ha
      rw [hprdef]
      exact probJ_mono J _ _ (fun j hj p hp => hj p (mem_of_mem_erase hp))
    · intro S hS
      have h := abs_le.1 (hTlev S hS)
      rw [← pS_eq_inv]
      have h0 := pS_nonneg S
      nlinarith
    · intro d hd hsp hcard
      obtain ⟨hdP, a, ha, _, haT, _⟩ := bdry_fail hd
      have hprod : ((∏ p ∈ d, p : ℕ) : ℝ) ≤ D * x := by
        rw [Nat.cast_prod, ← insert_erase ha, prod_insert (notMem_erase a d)]
        have h1 := hTprod _ haT
        have h2 : (a : ℝ) ≤ x := (hPp a (hdP ha)).2.2.2.1
        have h3 : 0 ≤ ∏ p ∈ d.erase a, (p : ℝ) := prod_nonneg (fun _ _ => by positivity)
        nlinarith
      have h := abs_le.1 (hlevS d hdP hsp hcard.le hprod)
      rw [← pS_eq_inv]
      have h0 := pS_nonneg d
      nlinarith
  -- step 4: bookkeeping
  have hbk := bookkeeping V Pi NS SZ η εF L 0 _ (by linarith) hVL hNS hSZ hEU
    (prod_nonneg (fun p _ => by positivity)) hη hεF hstops
  have hV0 : 0 ≤ V := le_trans (by positivity) hVL
  show 99 / 100 * V ≤ probJ J (fun j => ∀ p ∈ P, ¬ hitR p n Mm β j)
  linarith

end R

end E3
