import E7.Cyclo

/-!
# E7 / Theorem 10.4, `k = 3`: the density of covered triples is `1/4` (3-adic route)

`cond3_iff`: for `u, v > 0`, `3 ∣ (u+v)/gcd(u,v)` iff for some `j`, `u ≡ r₁3^j`, `v ≡ r₂3^j (mod 3^{j+1})`
with `{r₁, r₂} = {1, 2}` (equivalently `ν₃(u) = ν₃(v)` and `u/3^ν + v/3^ν ≡ 0 (mod 3)`). This avoids
the paper's coprimality sieve (the alternative proof noted in THEOREMS.md).
-/

open Finset

namespace E7.Cyclo3

lemma not_three_dvd_of_mod {c r : ℕ} (h : c % 3 = r) (hr : r = 1 ∨ r = 2) : ¬ 3 ∣ c := by
  rcases hr with rfl | rfl <;> omega

theorem cond3_iff (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    3 ∣ (u + v) / Nat.gcd u v ↔ ∃ j : ℕ, 3 ^ j ∣ u ∧ 3 ^ j ∣ v ∧
      ((u / 3 ^ j) % 3 = 1 ∧ (v / 3 ^ j) % 3 = 2 ∨ (u / 3 ^ j) % 3 = 2 ∧ (v / 3 ^ j) % 3 = 1) := by
  constructor
  · intro h
    have hg0 : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v hu
    have hcop0 := Nat.coprime_div_gcd_div_gcd hg0
    obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u v
    obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right u v
    generalize hgg : Nat.gcd u v = g at hg0 hcop0 hu' hv' h
    subst hu' hv'
    have hcop : Nat.Coprime u' v' := by
      rwa [Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at hcop0
    have huv : (g * u' + g * v') / g = u' + v' := by rw [← mul_add, Nat.mul_div_cancel_left _ hg0]
    rw [huv] at h
    have h3u : ¬ 3 ∣ u' := by
      intro h3
      have : 3 ∣ v' := (Nat.dvd_add_right h3).mp h
      exact absurd (Nat.dvd_gcd h3 this) (by rw [hcop.gcd_eq_one]; norm_num)
    have h3v : ¬ 3 ∣ v' := by
      intro h3
      have : 3 ∣ u' := (Nat.dvd_add_left h3).mp h
      exact absurd (Nat.dvd_gcd this h3) (by rw [hcop.gcd_eq_one]; norm_num)
    -- g = 3^j g₁ with 3 ∤ g₁
    obtain ⟨j, g₁, hg₁, hg⟩ : ∃ j g₁, ¬ 3 ∣ g₁ ∧ g = 3 ^ j * g₁ :=
      ⟨(g.factorization 3), g / 3 ^ (g.factorization 3), Nat.not_dvd_ordCompl Nat.prime_three hg0.ne',
        (Nat.ordProj_mul_ordCompl_eq_self g 3).symm⟩
    refine ⟨j, ⟨g₁ * u', by rw [hg]; ring⟩, ⟨g₁ * v', by rw [hg]; ring⟩, ?_⟩
    have e1 : g * u' / 3 ^ j = g₁ * u' := by rw [hg, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    have e2 : g * v' / 3 ^ j = g₁ * v' := by rw [hg, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    rw [e1, e2]
    have hs : (g₁ * u' + g₁ * v') % 3 = 0 := by
      rw [← mul_add]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h g₁)
    have hu3 : (g₁ * u') % 3 ≠ 0 := by
      intro h0
      have := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h1 | h1
      · exact hg₁ h1
      · exact h3u h1
    have hv3 : (g₁ * v') % 3 ≠ 0 := by
      intro h0
      have := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h1 | h1
      · exact hg₁ h1
      · exact h3v h1
    omega
  · rintro ⟨j, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩, hr⟩
    have hpos : 0 < 3 ^ j := by positivity
    rw [Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos] at hr
    rw [Nat.gcd_mul_left, ← mul_add, Nat.mul_div_mul_left _ _ hpos]
    set h := Nat.gcd c₁ c₂
    have hh3 : ¬ 3 ∣ h := fun h3 =>
      not_three_dvd_of_mod rfl (by omega : c₁ % 3 = 1 ∨ c₁ % 3 = 2) (h3.trans (Nat.gcd_dvd_left _ _))
    have hsum : 3 ∣ c₁ + c₂ := by omega
    obtain ⟨m, hm⟩ : h ∣ c₁ + c₂ := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ (by
      rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (by_contra h0; push_neg at h0; interval_cases c₁; simp at h1))
    rw [hm, Nat.mul_div_cancel_left _ hh0]
    rw [hm] at hsum
    exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hh3) hsum)

/-! ### ordered triples and residue classes -/

/-- ordered triples `a < b < c < H` -/
def Tr (H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range H) ×ˢ (range H) ×ˢ (range H)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

/-- triples whose gaps lie in fixed classes modulo `M` -/
def TrR (M ρ₁ ρ₂ H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Tr H).filter (fun t => (t.2.1 - t.1) % M = ρ₁ ∧ (t.2.2 - t.1) % M = ρ₂)

lemma mem_Tr {H : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ Tr H ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < H := by
  simp only [Tr, mem_filter, mem_product, mem_range]; omega

lemma TrR_mono (M ρ₁ ρ₂ : ℕ) {H H' : ℕ} (h : H ≤ H') : TrR M ρ₁ ρ₂ H ⊆ TrR M ρ₁ ρ₂ H' := by
  intro t ht; simp only [TrR, mem_filter, mem_Tr] at ht ⊢; omega

lemma Tr_mono {H H' : ℕ} (h : H ≤ H') : Tr H ⊆ Tr H' := by
  intro t ht; rw [mem_Tr] at ht ⊢; omega

lemma sub_mod_eq {a b M ρ : ℕ} (hab : a ≤ b) (hρ : ρ < M) (h : b % M = (a + ρ) % M) : (b - a) % M = ρ := by
  have h1 : (a + (b - a)) % M = (a + ρ) % M := by rw [Nat.add_sub_cancel' hab]; exact h
  have := Nat.ModEq.add_left_cancel' a h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hρ] at this; exact this

lemma lower_count (M ρ₁ ρ₂ m : ℕ) (hM : 0 < M) (h1 : ρ₁ < M) (h2 : ρ₂ < M) :
    M * (Tr m).card ≤ (TrR M ρ₁ ρ₂ (M * m)).card := by
  have hc : ((range M) ×ˢ Tr m).card = M * (Tr m).card := by rw [card_product, card_range]
  rw [← hc]
  apply card_le_card_of_injOn (fun p => (p.1 + M * p.2.1, (p.1 + ρ₁) % M + M * p.2.2.1, (p.1 + ρ₂) % M + M * p.2.2.2))
  · intro p hp
    rw [mem_coe, mem_product, mem_range, mem_Tr] at hp
    obtain ⟨hx, hi, hj, hk⟩ := hp
    have hy : (p.1 + ρ₁) % M < M := Nat.mod_lt _ hM
    have hz : (p.1 + ρ₂) % M < M := Nat.mod_lt _ hM
    rw [mem_coe]; simp only [TrR, mem_filter, mem_Tr]
    have e1 : M * p.2.1 + M ≤ M * p.2.2.1 := by nlinarith
    have e2 : M * p.2.2.1 + M ≤ M * p.2.2.2 := by nlinarith
    have e3 : M * p.2.2.2 + M ≤ M * m := by nlinarith
    refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_⟩
    · apply sub_mod_eq (by omega) h1
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, show p.1 + M * p.2.1 + ρ₁ = p.1 + ρ₁ + M * p.2.1 by ring,
        Nat.add_mul_mod_self_left]
    · apply sub_mod_eq (by omega) h2
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, show p.1 + M * p.2.1 + ρ₂ = p.1 + ρ₂ + M * p.2.1 by ring,
        Nat.add_mul_mod_self_left]
  · intro p hp q hq hpq
    rw [mem_coe, mem_product, mem_range] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨ha, hb, hc⟩ := hpq
    have hx : p.1 = q.1 := by
      have := congrArg (· % M) ha; simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1,
        Nat.mod_eq_of_lt hq.1] at this; exact this
    have hi : p.2.1 = q.2.1 := by
      rw [hx] at ha; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hj : p.2.2.1 = q.2.2.1 := by
      rw [hx] at hb; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hk : p.2.2.2 = q.2.2.2 := by
      rw [hx] at hc; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    exact Prod.ext hx (Prod.ext hi (Prod.ext hj hk))

lemma upper_count (M ρ₁ ρ₂ m : ℕ) (hM : 0 < M) :
    (TrR M ρ₁ ρ₂ (M * m)).card ≤ M * (Tr (m + 2)).card := by
  have hc : ((range M) ×ˢ Tr (m + 2)).card = M * (Tr (m + 2)).card := by rw [card_product, card_range]
  rw [← hc]
  apply card_le_card_of_injOn (fun t => (t.1 % M, t.1 / M, t.2.1 / M + 1, t.2.2 / M + 2))
  · intro t ht
    rw [mem_coe] at ht; simp only [TrR, mem_filter, mem_Tr] at ht
    rw [mem_coe, mem_product, mem_range, mem_Tr]
    obtain ⟨⟨hab, hbc, hcH⟩, _, _⟩ := ht
    refine ⟨Nat.mod_lt _ hM, ?_, ?_, ?_⟩
    · show t.1 / M < t.2.1 / M + 1
      have := Nat.div_le_div_right (c := M) hab.le; omega
    · show t.2.1 / M + 1 < t.2.2 / M + 2
      have := Nat.div_le_div_right (c := M) hbc.le; omega
    · show t.2.2 / M + 2 < m + 2
      have : t.2.2 / M < m := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hcH)
      omega
  · intro t ht s hs hts
    rw [mem_coe] at ht hs; simp only [TrR, mem_filter, mem_Tr] at ht hs
    simp only [Prod.mk.injEq] at hts
    obtain ⟨h1, h2, h3, h4⟩ := hts
    have ha : t.1 = s.1 := by rw [← Nat.div_add_mod t.1 M, ← Nat.div_add_mod s.1 M, h1, h2]
    have hbm : t.2.1 % M = s.2.1 % M := by
      have e1 : t.2.1 % M = (t.1 + ρ₁) % M := by
        rw [← ht.2.1, Nat.add_mod_mod, Nat.add_sub_cancel' ht.1.1.le]
      have e2 : s.2.1 % M = (s.1 + ρ₁) % M := by
        rw [← hs.2.1, Nat.add_mod_mod, Nat.add_sub_cancel' hs.1.1.le]
      rw [e1, e2, ha]
    have hcm : t.2.2 % M = s.2.2 % M := by
      have e1 : t.2.2 % M = (t.1 + ρ₂) % M := by
        rw [← ht.2.2, Nat.add_mod_mod, Nat.add_sub_cancel' (ht.1.1.trans ht.1.2.1).le]
      have e2 : s.2.2 % M = (s.1 + ρ₂) % M := by
        rw [← hs.2.2, Nat.add_mod_mod, Nat.add_sub_cancel' (hs.1.1.trans hs.1.2.1).le]
      rw [e1, e2, ha]
    have hq1 : t.2.1 / M = s.2.1 / M := by omega
    have hq2 : t.2.2 / M = s.2.2 / M := by omega
    have hb : t.2.1 = s.2.1 := by rw [← Nat.div_add_mod t.2.1 M, ← Nat.div_add_mod s.2.1 M, hbm, hq1]
    have hc : t.2.2 = s.2.2 := by rw [← Nat.div_add_mod t.2.2 M, ← Nat.div_add_mod s.2.2 M, hcm, hq2]
    exact Prod.ext ha (Prod.ext hb hc)

lemma choose3_bounds (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) - 2) ^ 3 / 6 ≤ (n.choose 3 : ℝ) ∧ (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hd : (n.descFactorial 3 : ℝ) = n * (n - 1) * (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [Nat.descFactorial_succ]; push_cast; ring
  have hc : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
    have : (n.descFactorial 3 : ℝ) = 6 * n.choose 3 := by rw [h]; push_cast; norm_num [Nat.factorial]
    rw [hd] at this; linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [hc]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith [sq_nonneg ((n:ℝ) - 2)]
  · apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith [sq_nonneg (n:ℝ)]

lemma card_Tr (H : ℕ) : (Tr H).card = (powersetCard 3 (range H)).card := by
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset ℕ))
  · intro t ht
    rw [mem_Tr] at ht
    rw [mem_powersetCard]
    constructor
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_singleton]
  · intro t ht s hs h
    rw [mem_Tr] at ht hs
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have h1 := (h t.1).mp (Or.inl rfl); have h2 := (h t.2.1).mp (Or.inr (Or.inl rfl))
    have h3 := (h t.2.2).mp (Or.inr (Or.inr rfl))
    have h4 := (h s.1).mpr (Or.inl rfl); have h5 := (h s.2.1).mpr (Or.inr (Or.inl rfl))
    have h6 := (h s.2.2).mpr (Or.inr (Or.inr rfl))
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · intro A hA
    rw [mem_powersetCard] at hA
    set e := A.orderEmbOfFin hA.2
    refine ⟨(e 0, e 1, e 2), ?_, ?_⟩
    · rw [mem_Tr]
      have h01 : e 0 < e 1 := e.strictMono (by decide)
      have h12 : e 1 < e 2 := e.strictMono (by decide)
      have h2 : e 2 ∈ A := Finset.orderEmbOfFin_mem A hA.2 2
      exact ⟨h01, h12, mem_range.mp (hA.1 h2)⟩
    · rw [← Finset.image_orderEmbOfFin_univ A hA.2]
      ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]

lemma card_Tr_eq (H : ℕ) : (Tr H).card = H.choose 3 := by
  rw [card_Tr, card_powersetCard, card_range]

/-- `#TrR(M,ρ₁,ρ₂,H)/#Tr(H) → 1/M²` -/
theorem tendsto_TrR (M ρ₁ ρ₂ : ℕ) (hM : 0 < M) (h1 : ρ₁ < M) (h2 : ρ₂ < M) :
    Filter.Tendsto (fun H => ((TrR M ρ₁ ρ₂ H).card : ℝ) / (Tr H).card) Filter.atTop (nhds (1 / (M : ℝ) ^ 2)) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  -- lower and upper envelopes
  set lo : ℕ → ℝ := fun H => (1 / (M : ℝ) ^ 2) * (1 - 3 * M / H) ^ 3
  set hi : ℕ → ℝ := fun H => (1 / (M : ℝ) ^ 2) * ((H + 3 * M) / ((H : ℝ) - 2)) ^ 3
  have hlo : Filter.Tendsto lo Filter.atTop (nhds (1 / (M : ℝ) ^ 2)) := by
    have : Filter.Tendsto (fun H : ℕ => (1 - 3 * (M : ℝ) / H)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have := (this.pow 3).const_mul (1 / (M : ℝ) ^ 2)
    rw [sub_zero, one_pow, mul_one] at this; exact this
  have hhi : Filter.Tendsto hi Filter.atTop (nhds (1 / (M : ℝ) ^ 2)) := by
    have : Filter.Tendsto (fun H : ℕ => ((H : ℝ) + 3 * M) / ((H : ℝ) - 2)) Filter.atTop (nhds 1) := by
      have h' : Filter.Tendsto (fun H : ℕ => (1 + 3 * (M : ℝ) / H) / (1 - 2 / H)) Filter.atTop (nhds ((1 + 0) / (1 - 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      rw [show ((1:ℝ) + 0) / (1 - 0) = 1 by norm_num] at h'
      apply h'.congr'
      filter_upwards [Filter.eventually_ge_atTop 3] with H hH
      have : (3:ℝ) ≤ H := by exact_mod_cast hH
      field_simp
    have := (this.pow 3).const_mul (1 / (M : ℝ) ^ 2)
    rw [one_pow, mul_one] at this; exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [Filter.eventually_ge_atTop (3 * M + 2)] with H hH
    set m := H / M
    have hm : M * m ≤ H := Nat.mul_div_le H M
    have hm2 : H < M * (m + 1) := by
      have := Nat.lt_mul_div_succ H hM; simp only [m]; linarith [Nat.mul_comm M (H / M + 1)]
    have hHr : (3 * (M : ℝ) + 2) ≤ H := by exact_mod_cast hH
    have hc1 := lower_count M ρ₁ ρ₂ m hM h1 h2
    have hc2 := card_le_card (TrR_mono M ρ₁ ρ₂ hm)
    have hT := choose3_bounds H (by omega)
    rw [← card_Tr_eq] at hT
    have hm3 : 2 ≤ m := by
      have : 2 * M ≤ H / M * M := by
        have := (Nat.le_div_iff_mul_le hM).mpr (show 2 * M ≤ H by omega)
        nlinarith
      exact (Nat.le_div_iff_mul_le hM).mpr (by omega)
    have hTm := choose3_bounds m hm3
    rw [← card_Tr_eq] at hTm
    have hmr : (H : ℝ) / M - 1 ≤ m := by
      have : (H : ℝ) < M * (m + 1) := by exact_mod_cast hm2
      rw [div_sub_one hMr.ne', div_le_iff₀ hMr]; linarith
    have hTpos : (0 : ℝ) < (Tr H).card := by
      have : (0:ℝ) < ((H : ℝ) - 2) ^ 3 / 6 := by apply div_pos _ (by norm_num); apply pow_pos; linarith
      linarith [hT.1]
    simp only [lo]
    rw [le_div_iff₀ hTpos]
    have hcnt : (M : ℝ) * (((m : ℝ) - 2) ^ 3 / 6) ≤ (TrR M ρ₁ ρ₂ H).card := by
      have : (M : ℝ) * (Tr m).card ≤ (TrR M ρ₁ ρ₂ H).card := by exact_mod_cast hc1.trans hc2
      have := mul_le_mul_of_nonneg_left hTm.1 hMr.le
      linarith
    have hbase : 0 ≤ 1 - 3 * (M : ℝ) / H := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hx : (H : ℝ) - 3 * M ≤ M * ((m : ℝ) - 2) := by
      have := mul_le_mul_of_nonneg_left hmr hMr.le
      rw [mul_sub, mul_div_cancel₀ _ hMr.ne'] at this; nlinarith
    have hx0 : 0 ≤ (H : ℝ) - 3 * M := by linarith
    have hH0 : (H : ℝ) ≠ 0 := by linarith
    have key : 1 / (M : ℝ) ^ 2 * (1 - 3 * M / H) ^ 3 * ((H : ℝ) ^ 3 / 6) = M * (((H : ℝ) - 3 * M) / M) ^ 3 / 6 := by
      field_simp
    have hpow : (((H : ℝ) - 3 * M) / M) ^ 3 ≤ ((m : ℝ) - 2) ^ 3 := by
      apply pow_le_pow_left₀ (div_nonneg hx0 hMr.le)
      rw [div_le_iff₀ hMr]; linarith
    calc 1 / (M : ℝ) ^ 2 * (1 - 3 * M / H) ^ 3 * (Tr H).card ≤ 1 / (M : ℝ) ^ 2 * (1 - 3 * M / H) ^ 3 * ((H : ℝ) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hT.2 (by positivity)
      _ = M * (((H : ℝ) - 3 * M) / M) ^ 3 / 6 := key
      _ ≤ M * (((m : ℝ) - 2) ^ 3 / 6) := by
          rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ hMr.le
          exact div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ _ := hcnt
  · filter_upwards [Filter.eventually_ge_atTop (3 * M + 3)] with H hH
    set m := H / M
    have hm2 : H ≤ M * (m + 1) := by
      have := Nat.lt_mul_div_succ H hM; simp only [m]; linarith [Nat.mul_comm M (H / M + 1)]
    have hHr : (3 * (M : ℝ) + 3) ≤ H := by exact_mod_cast hH
    have hc1 := upper_count M ρ₁ ρ₂ (m + 1) hM
    have hc2 := card_le_card (TrR_mono M ρ₁ ρ₂ hm2)
    have hT := choose3_bounds H (by omega)
    rw [← card_Tr_eq] at hT
    have hTm := choose3_bounds (m + 1 + 2) (Nat.le_add_left 2 (m + 1))
    rw [← card_Tr_eq] at hTm
    have hmr : (m : ℝ) ≤ (H : ℝ) / M := by
      rw [le_div_iff₀ hMr]; have := Nat.div_mul_le_self H M; exact_mod_cast this
    have hTpos : (0 : ℝ) < (Tr H).card := by
      have : (0:ℝ) < ((H : ℝ) - 2) ^ 3 / 6 := by apply div_pos _ (by norm_num); apply pow_pos; linarith
      linarith [hT.1]
    simp only [hi]
    rw [div_le_iff₀ hTpos]
    have hcnt : ((TrR M ρ₁ ρ₂ H).card : ℝ) ≤ M * ((((m + 1 + 2 : ℕ) : ℝ)) ^ 3 / 6) := by
      have : ((TrR M ρ₁ ρ₂ H).card : ℝ) ≤ M * (Tr (m + 1 + 2)).card := by exact_mod_cast hc2.trans hc1
      have := mul_le_mul_of_nonneg_left hTm.2 hMr.le
      linarith
    have hH2 : (0:ℝ) < (H : ℝ) - 2 := by linarith
    have key : 1 / (M : ℝ) ^ 2 * (((H : ℝ) + 3 * M) / ((H : ℝ) - 2)) ^ 3 * (((H : ℝ) - 2) ^ 3 / 6) =
        M * (((H : ℝ) + 3 * M) / M) ^ 3 / 6 := by
      field_simp
    have hpow : (((m + 1 + 2 : ℕ) : ℝ)) ^ 3 ≤ (((H : ℝ) + 3 * M) / M) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      rw [le_div_iff₀ hMr]
      have := mul_le_mul_of_nonneg_right hmr hMr.le
      rw [div_mul_cancel₀ _ hMr.ne'] at this
      have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
    calc ((TrR M ρ₁ ρ₂ H).card : ℝ) ≤ M * ((((m + 1 + 2 : ℕ) : ℝ)) ^ 3 / 6) := hcnt
      _ ≤ M * ((((H : ℝ) + 3 * M) / M) ^ 3 / 6) := by
          apply mul_le_mul_of_nonneg_left _ hMr.le
          exact div_le_div_of_nonneg_right hpow (by norm_num)
      _ = 1 / (M : ℝ) ^ 2 * (((H : ℝ) + 3 * M) / ((H : ℝ) - 2)) ^ 3 * (((H : ℝ) - 2) ^ 3 / 6) := by
          rw [key]; ring
      _ ≤ 1 / (M : ℝ) ^ 2 * (((H : ℝ) + 3 * M) / ((H : ℝ) - 2)) ^ 3 * (Tr H).card :=
          mul_le_mul_of_nonneg_left hT.1 (by positivity)

/-! ### assembling `c₃ = 1/4` -/

lemma mod_pow_iff (u j r : ℕ) (hr : r < 3) : u % 3 ^ (j + 1) = r * 3 ^ j ↔ 3 ^ j ∣ u ∧ (u / 3 ^ j) % 3 = r := by
  rw [Nat.mod_pow_succ]
  have hpos : 0 < 3 ^ j := by positivity
  constructor
  · intro h
    have h1 : u % 3 ^ j = 0 := by
      have := congrArg (· % 3 ^ j) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mul_mod_left] at this
      exact this
    refine ⟨Nat.dvd_of_mod_eq_zero h1, ?_⟩
    rw [h1, zero_add, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right hpos h
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_eq_zero_of_dvd h1, h2]; ring

/-- the two patterns at level `j` -/
def P1 (j : ℕ) (t : ℕ × ℕ × ℕ) : Prop := (t.2.1 - t.1) % 3 ^ (j + 1) = 3 ^ j ∧ (t.2.2 - t.1) % 3 ^ (j + 1) = 2 * 3 ^ j
def P2 (j : ℕ) (t : ℕ × ℕ × ℕ) : Prop := (t.2.1 - t.1) % 3 ^ (j + 1) = 2 * 3 ^ j ∧ (t.2.2 - t.1) % 3 ^ (j + 1) = 3 ^ j
def covT (t : ℕ × ℕ × ℕ) : Prop := 3 ∣ ((t.2.1 - t.1) + (t.2.2 - t.1)) / Nat.gcd (t.2.1 - t.1) (t.2.2 - t.1)

instance (j : ℕ) : DecidablePred (P1 j) := fun _ => by unfold P1; infer_instance
instance (j : ℕ) : DecidablePred (P2 j) := fun _ => by unfold P2; infer_instance
instance : DecidablePred covT := fun _ => by unfold covT; infer_instance

lemma covT_iff (t : ℕ × ℕ × ℕ) (ht : t ∈ Tr H) : covT t ↔ ∃ j, P1 j t ∨ P2 j t := by
  rw [mem_Tr] at ht
  unfold covT P1 P2
  rw [cond3_iff _ _ (by omega) (by omega)]
  constructor
  · rintro ⟨j, h1, h2, (⟨r1, r2⟩ | ⟨r1, r2⟩)⟩
    · refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
      · rw [show 3 ^ j = 1 * 3 ^ j by ring, mod_pow_iff _ _ _ (by norm_num)]; exact ⟨h1, r1⟩
      · rw [mod_pow_iff _ _ _ (by norm_num)]; exact ⟨h2, r2⟩
    · refine ⟨j, Or.inr ⟨?_, ?_⟩⟩
      · rw [mod_pow_iff _ _ _ (by norm_num)]; exact ⟨h1, r1⟩
      · rw [show 3 ^ j = 1 * 3 ^ j by ring, mod_pow_iff _ _ _ (by norm_num)]; exact ⟨h2, r2⟩
  · rintro ⟨j, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · rw [show 3 ^ j = 1 * 3 ^ j by ring, mod_pow_iff _ _ _ (by norm_num)] at h1
      rw [mod_pow_iff _ _ _ (by norm_num)] at h2
      exact ⟨j, h1.1, h2.1, Or.inl ⟨h1.2, h2.2⟩⟩
    · rw [mod_pow_iff _ _ _ (by norm_num)] at h1
      rw [show 3 ^ j = 1 * 3 ^ j by ring, mod_pow_iff _ _ _ (by norm_num)] at h2
      exact ⟨j, h1.1, h2.1, Or.inr ⟨h1.2, h2.2⟩⟩

/-- the level of a pattern is `ν₃(u)`: `u % 3^{j+1} = r 3^j` (`r ∈ {1,2}`) pins `j` -/
lemma level_unique (u j j' r r' : ℕ) (hr : r = 1 ∨ r = 2) (hr' : r' = 1 ∨ r' = 2)
    (h : u % 3 ^ (j + 1) = r * 3 ^ j) (h' : u % 3 ^ (j' + 1) = r' * 3 ^ j') : j = j' ∧ r = r' := by
  rw [mod_pow_iff _ _ _ (by omega)] at h h'
  have hjj : ∀ a b, a < b → 3 ^ b ∣ u → (u / 3 ^ a) % 3 = 0 := by
    intro a b hab hb
    have : 3 ^ (a + 1) ∣ u := (Nat.pow_dvd_pow 3 hab).trans hb
    obtain ⟨c, hc⟩ := this
    rw [hc, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]; simp
  rcases lt_trichotomy j j' with hl | he | hg
  · have := hjj j j' hl h'.1; omega
  · subst he; exact ⟨rfl, by omega⟩
  · have := hjj j' j hg h.1; omega

lemma ind_lower (J : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ Tr H) :
    ∑ j ∈ range J, ((if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0)) ≤ if covT t then 1 else 0 := by
  by_cases hex : ∃ j ∈ range J, P1 j t ∨ P2 j t
  · obtain ⟨j₀, hj₀, hP⟩ := hex
    have hc : covT t := (covT_iff t ht).mpr ⟨j₀, hP⟩
    rw [if_pos hc]
    -- the level is unique
    have hlev : ∀ j, (P1 j t ∨ P2 j t) → j = j₀ := by
      intro j hj
      unfold P1 P2 at hj hP
      rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hP with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact (level_unique _ _ _ 1 1 (by omega) (by omega) (by rw [one_mul]; exact h1) (by rw [one_mul]; exact h2)).1
      · exact (level_unique _ _ _ 1 2 (by omega) (by omega) (by rw [one_mul]; exact h1) h2).1
      · exact (level_unique _ _ _ 2 1 (by omega) (by omega) h1 (by rw [one_mul]; exact h2)).1
      · exact (level_unique _ _ _ 2 2 (by omega) (by omega) h1 h2).1
    rw [sum_eq_single j₀]
    · -- not both patterns
      have hnb : ¬ (P1 j₀ t ∧ P2 j₀ t) := by
        rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
        have := (level_unique _ _ _ 1 2 (by omega) (by omega) (by rw [one_mul]; exact h1) h2).2
        omega
      by_cases h1 : P1 j₀ t
      · have h2 : ¬ P2 j₀ t := fun h2 => hnb ⟨h1, h2⟩
        simp [h1, h2]
      · by_cases h2 : P2 j₀ t <;> simp [h1, h2]
    · intro j _ hne
      have h1 : ¬ P1 j t := fun h => hne (hlev j (Or.inl h))
      have h2 : ¬ P2 j t := fun h => hne (hlev j (Or.inr h))
      simp [h1, h2]
    · intro h; exact absurd hj₀ h
  · push_neg at hex
    have : ∑ j ∈ range J, ((if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0)) = 0 := by
      apply sum_eq_zero; intro j hj
      have := hex j hj
      simp [this.1, this.2]
    rw [this]; split_ifs <;> norm_num

lemma ind_upper (J : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ Tr H) :
    (if covT t then (1:ℝ) else 0) ≤ ∑ j ∈ range J, ((if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0)) +
      (if (t.2.1 - t.1) % 3 ^ J = 0 then 1 else 0) := by
  have hnn : ∀ j, 0 ≤ (if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0) := by
    intro j; split_ifs <;> norm_num
  by_cases hc : covT t
  · rw [if_pos hc]
    obtain ⟨j, hj⟩ := (covT_iff t ht).mp hc
    by_cases hJ : j < J
    · have hterm : 1 ≤ (if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0) := by
        rcases hj with h | h <;> simp [h] <;> split_ifs <;> norm_num
      have := single_le_sum (fun j _ => hnn j) (mem_range.mpr hJ)
      have : (0:ℝ) ≤ if (t.2.1 - t.1) % 3 ^ J = 0 then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · have hdvd : (t.2.1 - t.1) % 3 ^ J = 0 := by
        have hu : 3 ^ j ∣ t.2.1 - t.1 := by
          rcases hj with ⟨h1, -⟩ | ⟨h1, -⟩
          · rw [show 3 ^ j = 1 * 3 ^ j by ring, mod_pow_iff _ _ _ (by norm_num)] at h1; exact h1.1
          · rw [mod_pow_iff _ _ _ (by norm_num)] at h1; exact h1.1
        exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 3 (by omega)).trans hu)
      rw [if_pos hdvd]
      have := sum_nonneg (fun j (_ : j ∈ range J) => hnn j)
      linarith
  · rw [if_neg hc]
    have := sum_nonneg (fun j (_ : j ∈ range J) => hnn j)
    have : (0:ℝ) ≤ if (t.2.1 - t.1) % 3 ^ J = 0 then 1 else 0 := by split_ifs <;> norm_num
    linarith

lemma count_P1 (j H : ℕ) : ∑ t ∈ Tr H, (if P1 j t then (1:ℝ) else 0) = (TrR (3 ^ (j + 1)) (3 ^ j) (2 * 3 ^ j) H).card := by
  rw [sum_boole]; congr 2

lemma count_P2 (j H : ℕ) : ∑ t ∈ Tr H, (if P2 j t then (1:ℝ) else 0) = (TrR (3 ^ (j + 1)) (2 * 3 ^ j) (3 ^ j) H).card := by
  rw [sum_boole]; congr 2

lemma count_div (J H : ℕ) : ∑ t ∈ Tr H, (if (t.2.1 - t.1) % 3 ^ J = 0 then (1:ℝ) else 0) =
    ∑ ρ ∈ range (3 ^ J), ((TrR (3 ^ J) 0 ρ H).card : ℝ) := by
  have : ∀ t ∈ Tr H, (if (t.2.1 - t.1) % 3 ^ J = 0 then (1:ℝ) else 0) =
      ∑ ρ ∈ range (3 ^ J), (if (t.2.1 - t.1) % 3 ^ J = 0 ∧ (t.2.2 - t.1) % 3 ^ J = ρ then (1:ℝ) else 0) := by
    intro t _
    by_cases h : (t.2.1 - t.1) % 3 ^ J = 0
    · rw [if_pos h]
      simp only [h, true_and]
      rw [sum_ite_eq (range (3 ^ J)) ((t.2.2 - t.1) % 3 ^ J), if_pos (mem_range.mpr (Nat.mod_lt _ (by positivity)))]
    · rw [if_neg h]; simp [h]
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl; intro ρ _
  rw [sum_boole]; congr 2

lemma geom_sum_nine (J : ℕ) : ∑ j ∈ range J, (1 / ((3 : ℝ) ^ (j + 1)) ^ 2 + 1 / ((3 : ℝ) ^ (j + 1)) ^ 2) =
    (1 - (1 / 9 : ℝ) ^ J) / 4 := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have : ((3 : ℝ) ^ (n + 1)) ^ 2 = 9 * 9 ^ n := by
      rw [← pow_mul, show (n + 1) * 2 = 2 * (n + 1) by ring, pow_mul]; norm_num; rw [pow_succ]; ring
    rw [this, pow_succ, one_div_pow]
    field_simp
    ring

lemma sum_div_level (J : ℕ) (T : ℝ) (a b : ℕ → ℝ) :
    ∑ j ∈ range J, (a j / T + b j / T) = (∑ j ∈ range J, (a j + b j)) / T := by
  rw [sum_div]; apply sum_congr rfl; intro j _; rw [add_div]

/-- **Theorem 10.4, `c₃ = 1/4`** (triple form): the proportion of covered triples `a < b < c < H` tends to `1/4`. -/
theorem density_three_triples :
    Filter.Tendsto (fun H => (((Tr H).filter covT).card : ℝ) / (Tr H).card) Filter.atTop (nhds (1 / 4)) := by
  set A : ℕ → ℕ → ℝ := fun j H => ((TrR (3 ^ (j + 1)) (3 ^ j) (2 * 3 ^ j) H).card : ℝ)
  set B : ℕ → ℕ → ℝ := fun j H => ((TrR (3 ^ (j + 1)) (2 * 3 ^ j) (3 ^ j) H).card : ℝ)
  set C : ℕ → ℕ → ℝ := fun J H => ∑ ρ ∈ range (3 ^ J), ((TrR (3 ^ J) 0 ρ H).card : ℝ)
  have hcount : ∀ H, ((((Tr H).filter covT).card : ℝ)) = ∑ t ∈ Tr H, (if covT t then (1:ℝ) else 0) := by
    intro H; rw [sum_boole]
  have hlow : ∀ J H, ∑ j ∈ range J, (A j H + B j H) ≤ (((Tr H).filter covT).card : ℝ) := by
    intro J H
    rw [hcount]
    calc ∑ j ∈ range J, (A j H + B j H)
        = ∑ t ∈ Tr H, ∑ j ∈ range J, ((if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0)) := by
          rw [sum_comm]; apply sum_congr rfl; intro j _
          rw [sum_add_distrib, count_P1, count_P2]
      _ ≤ _ := sum_le_sum (fun t ht => ind_lower J t ht)
  have hupp : ∀ J H, (((Tr H).filter covT).card : ℝ) ≤ ∑ j ∈ range J, (A j H + B j H) + C J H := by
    intro J H
    rw [hcount]
    calc ∑ t ∈ Tr H, (if covT t then (1:ℝ) else 0)
        ≤ ∑ t ∈ Tr H, (∑ j ∈ range J, ((if P1 j t then (1:ℝ) else 0) + (if P2 j t then 1 else 0)) +
            (if (t.2.1 - t.1) % 3 ^ J = 0 then 1 else 0)) := sum_le_sum (fun t ht => ind_upper J t ht)
      _ = _ := by
          rw [sum_add_distrib, count_div, sum_comm]
          congr 1
          apply sum_congr rfl; intro j _
          rw [sum_add_distrib, count_P1, count_P2]
  -- limits of the envelopes
  have hAlim : ∀ j, Filter.Tendsto (fun H => A j H / (Tr H).card) Filter.atTop (nhds (1 / ((3 : ℝ) ^ (j + 1)) ^ 2)) := by
    intro j
    have h3 : 0 < 3 ^ j := by positivity
    have := tendsto_TrR (3 ^ (j + 1)) (3 ^ j) (2 * 3 ^ j) (by positivity) (Nat.pow_lt_pow_succ (by norm_num))
      (by rw [pow_succ]; omega)
    simpa [A] using this
  have hBlim : ∀ j, Filter.Tendsto (fun H => B j H / (Tr H).card) Filter.atTop (nhds (1 / ((3 : ℝ) ^ (j + 1)) ^ 2)) := by
    intro j
    have h3 : 0 < 3 ^ j := by positivity
    have := tendsto_TrR (3 ^ (j + 1)) (2 * 3 ^ j) (3 ^ j) (by positivity) (by rw [pow_succ]; omega)
      (Nat.pow_lt_pow_succ (by norm_num))
    simpa [B] using this
  have hLlim : ∀ J, Filter.Tendsto (fun H => (∑ j ∈ range J, (A j H + B j H)) / (Tr H).card) Filter.atTop
      (nhds ((1 - (1 / 9 : ℝ) ^ J) / 4)) := by
    intro J
    rw [← geom_sum_nine]
    have := tendsto_finsetSum (range J) (fun j _ => (hAlim j).add (hBlim j))
    refine this.congr (fun H => ?_)
    rw [sum_div_level]
  have hClim : ∀ J, Filter.Tendsto (fun H => C J H / (Tr H).card) Filter.atTop (nhds ((1 / 3 : ℝ) ^ J)) := by
    intro J
    have := tendsto_finsetSum (range (3 ^ J)) (fun ρ hρ =>
      tendsto_TrR (3 ^ J) 0 ρ (by positivity) (by positivity) (mem_range.mp hρ))
    have e : ∑ ρ ∈ range (3 ^ J), (1 / ((3 ^ J : ℕ) : ℝ) ^ 2) = (1 / 3 : ℝ) ^ J := by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast
      rw [one_div_pow, ← pow_mul]; field_simp; ring
    rw [e] at this
    refine this.congr (fun H => ?_)
    simp only [C]; rw [sum_div]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - 4 * a by linarith) (show (1 / 9 : ℝ) < 1 by norm_num)
    have hlt : a < (1 - (1 / 9 : ℝ) ^ J) / 4 := by linarith
    filter_upwards [(tendsto_order.1 (hLlim J)).1 a hlt] with H hH
    exact lt_of_lt_of_le hH (div_le_div_of_nonneg_right (hlow J H) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < b - 1 / 4 by linarith) (show (1 / 3 : ℝ) < 1 by norm_num)
    have hlt : (1 - (1 / 9 : ℝ) ^ J) / 4 + (1 / 3 : ℝ) ^ J < b := by
      have : 0 ≤ (1 / 9 : ℝ) ^ J := by positivity
      linarith
    filter_upwards [(tendsto_order.1 ((hLlim J).add (hClim J))).2 b hlt] with H hH
    refine lt_of_le_of_lt ?_ hH
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hupp J H) (Nat.cast_nonneg _)

/-- bridge: covered 3-sets ↔ covered triples -/
lemma card_covered_three (H : ℕ) :
    ((powersetCard 3 (range H)).filter E7.Cyclo.covered).card = ((Tr H).filter covT).card := by
  symm
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2} : Finset ℕ))
  · intro t ht
    rw [mem_filter, mem_Tr] at ht
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := ht
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_singleton]
    · have e : ({t.1, t.2.1, t.2.2} : Finset ℕ) = {t.1, t.1 + (t.2.1 - t.1), t.1 + (t.2.2 - t.1)} := by
        rw [Nat.add_sub_cancel' h1.le, Nat.add_sub_cancel' (h1.trans h2).le]
      rw [e, E7.Cyclo.covered_triple_iff _ _ _ (by omega) (by omega)]
      exact hc
  · intro t ht s hs h
    rw [mem_filter, mem_Tr] at ht hs
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have h1 := (h t.1).mp (Or.inl rfl); have h2 := (h t.2.1).mp (Or.inr (Or.inl rfl))
    have h3 := (h t.2.2).mp (Or.inr (Or.inr rfl))
    have h4 := (h s.1).mpr (Or.inl rfl); have h5 := (h s.2.1).mpr (Or.inr (Or.inl rfl))
    have h6 := (h s.2.2).mpr (Or.inr (Or.inr rfl))
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := ht; obtain ⟨⟨b1, b2, b3⟩, -⟩ := hs
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨hA1, hA2⟩, hcov⟩ := hA
    set e := A.orderEmbOfFin hA2
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have hAe : ({e 0, e 1, e 2} : Finset ℕ) = A := by
      rw [← Finset.image_orderEmbOfFin_univ A hA2]
      ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    refine ⟨(e 0, e 1, e 2), ?_, hAe⟩
    rw [mem_filter, mem_Tr]
    have h2 : e 2 ∈ A := Finset.orderEmbOfFin_mem A hA2 2
    refine ⟨⟨h01, h12, mem_range.mp (hA1 h2)⟩, ?_⟩
    have e' : A = {e 0, e 0 + (e 1 - e 0), e 0 + (e 2 - e 0)} := by
      rw [Nat.add_sub_cancel' h01.le, Nat.add_sub_cancel' (h01.trans h12).le, hAe]
    rw [e', E7.Cyclo.covered_triple_iff _ _ _ (by omega) (by omega)] at hcov
    exact hcov

/-- **Theorem 10.4, `c₃ = 1/4`**: the proportion of algebraically covered sets among the 3-subsets of
`[0, H)` tends to `1/4`. -/
theorem density_three :
    Filter.Tendsto (fun H => (((powersetCard 3 (range H)).filter E7.Cyclo.covered).card : ℝ) /
      (powersetCard 3 (range H)).card) Filter.atTop (nhds (1 / 4)) := by
  refine density_three_triples.congr (fun H => ?_)
  rw [card_covered_three, card_Tr]

end E7.Cyclo3
