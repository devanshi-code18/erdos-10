import E7.Cyclo4
import E7.Cyclo3

/-!
# E7 / Theorem 10.4, `k = 4`: equidistribution of gap triples

`tendsto_QdR`: `#{a<b<c<d<H : (b−a, c−a, d−a) ≡ (ρ₁,ρ₂,ρ₃) (mod M)}/C(H,4) → 1/M³`.
-/

open Finset

namespace E7.Cyclo4

/-- ordered quadruples `a < b < c < d < H` -/
def Qd (H : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range H) ×ˢ (range H) ×ˢ (range H) ×ˢ (range H)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)

/-- quadruples whose gaps lie in fixed classes modulo `M` -/
def QdR (M ρ₁ ρ₂ ρ₃ H : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Qd H).filter (fun t => (t.2.1 - t.1) % M = ρ₁ ∧ (t.2.2.1 - t.1) % M = ρ₂ ∧ (t.2.2.2 - t.1) % M = ρ₃)

lemma mem_Qd {H : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Qd H ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.2.2.2 < H := by
  simp only [Qd, mem_filter, mem_product, mem_range]; omega

lemma QdR_mono (M ρ₁ ρ₂ ρ₃ : ℕ) {H H' : ℕ} (h : H ≤ H') : QdR M ρ₁ ρ₂ ρ₃ H ⊆ QdR M ρ₁ ρ₂ ρ₃ H' := by
  intro t ht; simp only [QdR, mem_filter, mem_Qd] at ht ⊢; omega

lemma lower_count4 (M ρ₁ ρ₂ ρ₃ m : ℕ) (hM : 0 < M) (h1 : ρ₁ < M) (h2 : ρ₂ < M) (h3 : ρ₃ < M) :
    M * (Qd m).card ≤ (QdR M ρ₁ ρ₂ ρ₃ (M * m)).card := by
  have hc : ((range M) ×ˢ Qd m).card = M * (Qd m).card := by rw [card_product, card_range]
  rw [← hc]
  apply card_le_card_of_injOn (fun p => (p.1 + M * p.2.1, (p.1 + ρ₁) % M + M * p.2.2.1,
    (p.1 + ρ₂) % M + M * p.2.2.2.1, (p.1 + ρ₃) % M + M * p.2.2.2.2))
  · intro p hp
    rw [mem_coe, mem_product, mem_range, mem_Qd] at hp
    obtain ⟨hx, hi, hj, hk, hl⟩ := hp
    have hy : (p.1 + ρ₁) % M < M := Nat.mod_lt _ hM
    have hz : (p.1 + ρ₂) % M < M := Nat.mod_lt _ hM
    have hw : (p.1 + ρ₃) % M < M := Nat.mod_lt _ hM
    rw [mem_coe]; simp only [QdR, mem_filter, mem_Qd]
    have e1 : M * p.2.1 + M ≤ M * p.2.2.1 := by nlinarith
    have e2 : M * p.2.2.1 + M ≤ M * p.2.2.2.1 := by nlinarith
    have e3 : M * p.2.2.2.1 + M ≤ M * p.2.2.2.2 := by nlinarith
    have e4 : M * p.2.2.2.2 + M ≤ M * m := by nlinarith
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
    · apply E7.Cyclo3.sub_mod_eq (by omega) h1
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, show p.1 + M * p.2.1 + ρ₁ = p.1 + ρ₁ + M * p.2.1 by ring,
        Nat.add_mul_mod_self_left]
    · apply E7.Cyclo3.sub_mod_eq (by omega) h2
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, show p.1 + M * p.2.1 + ρ₂ = p.1 + ρ₂ + M * p.2.1 by ring,
        Nat.add_mul_mod_self_left]
    · apply E7.Cyclo3.sub_mod_eq (by omega) h3
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod, show p.1 + M * p.2.1 + ρ₃ = p.1 + ρ₃ + M * p.2.1 by ring,
        Nat.add_mul_mod_self_left]
  · intro p hp q hq hpq
    rw [mem_coe, mem_product, mem_range] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨ha, hb, hc, hd⟩ := hpq
    have hx : p.1 = q.1 := by
      have := congrArg (· % M) ha; simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1,
        Nat.mod_eq_of_lt hq.1] at this; exact this
    have hi : p.2.1 = q.2.1 := by rw [hx] at ha; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hj : p.2.2.1 = q.2.2.1 := by rw [hx] at hb; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hk : p.2.2.2.1 = q.2.2.2.1 := by rw [hx] at hc; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    have hl : p.2.2.2.2 = q.2.2.2.2 := by rw [hx] at hd; exact Nat.eq_of_mul_eq_mul_left hM (by omega)
    exact Prod.ext hx (Prod.ext hi (Prod.ext hj (Prod.ext hk hl)))

lemma res_eq {M ρ a b : ℕ} (hab : a ≤ b) (h : (b - a) % M = ρ) : b % M = (a + ρ) % M := by
  rw [← h, Nat.add_mod_mod, Nat.add_sub_cancel' hab]

lemma upper_count4 (M ρ₁ ρ₂ ρ₃ m : ℕ) (hM : 0 < M) :
    (QdR M ρ₁ ρ₂ ρ₃ (M * m)).card ≤ M * (Qd (m + 3)).card := by
  have hc : ((range M) ×ˢ Qd (m + 3)).card = M * (Qd (m + 3)).card := by rw [card_product, card_range]
  rw [← hc]
  apply card_le_card_of_injOn (fun t => (t.1 % M, t.1 / M, t.2.1 / M + 1, t.2.2.1 / M + 2, t.2.2.2 / M + 3))
  · intro t ht
    rw [mem_coe] at ht; simp only [QdR, mem_filter, mem_Qd] at ht
    rw [mem_coe, mem_product, mem_range, mem_Qd]
    obtain ⟨⟨hab, hbc, hcd, hdH⟩, _, _, _⟩ := ht
    refine ⟨Nat.mod_lt _ hM, ?_, ?_, ?_, ?_⟩
    · show t.1 / M < t.2.1 / M + 1
      have := Nat.div_le_div_right (c := M) hab.le; omega
    · show t.2.1 / M + 1 < t.2.2.1 / M + 2
      have := Nat.div_le_div_right (c := M) hbc.le; omega
    · show t.2.2.1 / M + 2 < t.2.2.2 / M + 3
      have := Nat.div_le_div_right (c := M) hcd.le; omega
    · show t.2.2.2 / M + 3 < m + 3
      have : t.2.2.2 / M < m := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hdH)
      omega
  · intro t ht s hs hts
    rw [mem_coe] at ht hs; simp only [QdR, mem_filter, mem_Qd] at ht hs
    simp only [Prod.mk.injEq] at hts
    obtain ⟨h1, h2, h3, h4, h5⟩ := hts
    have ha : t.1 = s.1 := by rw [← Nat.div_add_mod t.1 M, ← Nat.div_add_mod s.1 M, h1, h2]
    have hbm : t.2.1 % M = s.2.1 % M := by
      rw [res_eq ht.1.1.le ht.2.1, res_eq hs.1.1.le hs.2.1, ha]
    have hcm : t.2.2.1 % M = s.2.2.1 % M := by
      rw [res_eq (ht.1.1.trans ht.1.2.1).le ht.2.2.1, res_eq (hs.1.1.trans hs.1.2.1).le hs.2.2.1, ha]
    have hdm : t.2.2.2 % M = s.2.2.2 % M := by
      rw [res_eq ((ht.1.1.trans ht.1.2.1).trans ht.1.2.2.1).le ht.2.2.2,
        res_eq ((hs.1.1.trans hs.1.2.1).trans hs.1.2.2.1).le hs.2.2.2, ha]
    have hq1 : t.2.1 / M = s.2.1 / M := by omega
    have hq2 : t.2.2.1 / M = s.2.2.1 / M := by omega
    have hq3 : t.2.2.2 / M = s.2.2.2 / M := by omega
    have hb : t.2.1 = s.2.1 := by rw [← Nat.div_add_mod t.2.1 M, ← Nat.div_add_mod s.2.1 M, hbm, hq1]
    have hc : t.2.2.1 = s.2.2.1 := by rw [← Nat.div_add_mod t.2.2.1 M, ← Nat.div_add_mod s.2.2.1 M, hcm, hq2]
    have hd : t.2.2.2 = s.2.2.2 := by rw [← Nat.div_add_mod t.2.2.2 M, ← Nat.div_add_mod s.2.2.2 M, hdm, hq3]
    exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

lemma choose4_bounds (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℝ) - 3) ^ 4 / 24 ≤ (n.choose 4 : ℝ) ∧ (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 / 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hd : (n.descFactorial 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp [Nat.descFactorial_succ]; push_cast; ring
  have hc : (n.choose 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
    have : (n.descFactorial 4 : ℝ) = 24 * n.choose 4 := by rw [h]; push_cast; norm_num [Nat.factorial]
    rw [hd] at this; linarith
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [hc]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    have a1 : ((n:ℝ) - 3) ^ 2 ≤ ((n:ℝ) - 1) * ((n:ℝ) - 3) := by nlinarith
    have a2 : ((n:ℝ) - 3) ^ 2 ≤ (n:ℝ) * ((n:ℝ) - 2) := by nlinarith
    have a3 : 0 ≤ ((n:ℝ) - 3) ^ 2 := sq_nonneg _
    calc ((n:ℝ) - 3) ^ 4 = ((n:ℝ) - 3) ^ 2 * ((n:ℝ) - 3) ^ 2 := by ring
      _ ≤ ((n:ℝ) * ((n:ℝ) - 2)) * (((n:ℝ) - 1) * ((n:ℝ) - 3)) := mul_le_mul a2 a1 a3 (by nlinarith)
      _ = _ := by ring
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    have b1 : ((n:ℝ) - 1) * ((n:ℝ) - 2) ≤ (n:ℝ) ^ 2 := by nlinarith
    have b2 : (n:ℝ) * ((n:ℝ) - 3) ≤ (n:ℝ) ^ 2 := by nlinarith
    have b3 : 0 ≤ ((n:ℝ) - 1) * ((n:ℝ) - 2) := by nlinarith
    calc (n:ℝ) * ((n:ℝ) - 1) * ((n:ℝ) - 2) * ((n:ℝ) - 3) = ((n:ℝ) * ((n:ℝ) - 3)) * (((n:ℝ) - 1) * ((n:ℝ) - 2)) := by ring
      _ ≤ (n:ℝ) ^ 2 * (n:ℝ) ^ 2 := mul_le_mul b2 b1 b3 (by positivity)
      _ = _ := by ring

lemma card_Qd (H : ℕ) : (Qd H).card = (powersetCard 4 (range H)).card := by
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ))
  · intro t ht
    rw [mem_Qd] at ht
    rw [mem_powersetCard]
    constructor
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_singleton]
  · intro t ht s hs h
    rw [mem_Qd] at ht hs
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have h1 := (h t.1).mp (Or.inl rfl); have h2 := (h t.2.1).mp (Or.inr (Or.inl rfl))
    have h3 := (h t.2.2.1).mp (Or.inr (Or.inr (Or.inl rfl))); have h4 := (h t.2.2.2).mp (Or.inr (Or.inr (Or.inr rfl)))
    have h5 := (h s.1).mpr (Or.inl rfl); have h6 := (h s.2.1).mpr (Or.inr (Or.inl rfl))
    have h7 := (h s.2.2.1).mpr (Or.inr (Or.inr (Or.inl rfl))); have h8 := (h s.2.2.2).mpr (Or.inr (Or.inr (Or.inr rfl)))
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · intro A hA
    rw [mem_powersetCard] at hA
    set e := A.orderEmbOfFin hA.2
    refine ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
    · rw [mem_Qd]
      have h01 : e 0 < e 1 := e.strictMono (by decide)
      have h12 : e 1 < e 2 := e.strictMono (by decide)
      have h23 : e 2 < e 3 := e.strictMono (by decide)
      have h3 : e 3 ∈ A := Finset.orderEmbOfFin_mem A hA.2 3
      exact ⟨h01, h12, h23, mem_range.mp (hA.1 h3)⟩
    · rw [← Finset.image_orderEmbOfFin_univ A hA.2]
      ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]

lemma card_Qd_eq (H : ℕ) : (Qd H).card = H.choose 4 := by
  rw [card_Qd, card_powersetCard, card_range]

end E7.Cyclo4
