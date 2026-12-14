import E7.Cyclo4c

/-!
# E7 / Theorem 10.4, `c₄ = 3/7`

`density_four`: the proportion of algebraically covered sets among the 4-subsets of `[0,H)` tends to `3/7`.
Route (the paper's): at the first 2-adic level `j` where the gaps are not all `≡ 0 (mod 2^{j+1})` the four
elements split `2+2` (covered) or `3+1` (not covered); three of the eight residue patterns of the gaps
mod `2^{j+1}` are `2+2`, one goes deeper; `Σ_j 3/8^{j+1} = 3/7`, tail `≤ 2^{−J}`.
-/

open Finset

namespace E7.Cyclo4

def gu (t : ℕ × ℕ × ℕ × ℕ) : ℕ := t.2.1 - t.1
def gv (t : ℕ × ℕ × ℕ × ℕ) : ℕ := t.2.2.1 - t.1
def gw (t : ℕ × ℕ × ℕ × ℕ) : ℕ := t.2.2.2 - t.1

def PA (j : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  gu t % 2 ^ (j + 1) = 2 ^ j ∧ gv t % 2 ^ (j + 1) = 2 ^ j ∧ gw t % 2 ^ (j + 1) = 0
def PB (j : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  gu t % 2 ^ (j + 1) = 2 ^ j ∧ gv t % 2 ^ (j + 1) = 0 ∧ gw t % 2 ^ (j + 1) = 2 ^ j
def PC (j : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  gu t % 2 ^ (j + 1) = 0 ∧ gv t % 2 ^ (j + 1) = 2 ^ j ∧ gw t % 2 ^ (j + 1) = 2 ^ j
def covT4 (t : ℕ × ℕ × ℕ × ℕ) : Prop := ∃ j, Pat j (gu t) (gv t) (gw t)

instance (j : ℕ) : DecidablePred (PA j) := fun _ => by unfold PA; infer_instance
instance (j : ℕ) : DecidablePred (PB j) := fun _ => by unfold PB; infer_instance
instance (j : ℕ) : DecidablePred (PC j) := fun _ => by unfold PC; infer_instance
noncomputable instance : DecidablePred covT4 := Classical.decPred _

lemma pat_iff3 (j : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Pat j (gu t) (gv t) (gw t) ↔ PA j t ∨ PB j t ∨ PC j t := Iff.rfl

/-- a pattern pins the level -/
lemma pat_level (j : ℕ) (x y z : ℕ) (h : Pat j x y z) :
    (2 ^ j ∣ x ∧ 2 ^ j ∣ y ∧ 2 ^ j ∣ z) ∧ ¬ (2 ^ (j + 1) ∣ x ∧ 2 ^ (j + 1) ∣ y ∧ 2 ^ (j + 1) ∣ z) := by
  unfold Pat at h
  rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact ⟨⟨dvd_of_mod_cases j x (Or.inl a1), dvd_of_mod_cases j y (Or.inl a2), dvd_of_mod_cases j z (Or.inr a3)⟩,
      fun h => not_dvd_of_mod j x a1 h.1⟩
  · exact ⟨⟨dvd_of_mod_cases j x (Or.inl a1), dvd_of_mod_cases j y (Or.inr a2), dvd_of_mod_cases j z (Or.inl a3)⟩,
      fun h => not_dvd_of_mod j x a1 h.1⟩
  · exact ⟨⟨dvd_of_mod_cases j x (Or.inr a1), dvd_of_mod_cases j y (Or.inl a2), dvd_of_mod_cases j z (Or.inl a3)⟩,
      fun h => not_dvd_of_mod j y a2 h.2.1⟩

lemma level_eq (j j' : ℕ) (x y z : ℕ) (h : Pat j x y z) (h' : Pat j' x y z) : j = j' := by
  obtain ⟨d1, n1⟩ := pat_level j x y z h
  obtain ⟨d2, n2⟩ := pat_level j' x y z h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact n1 ⟨(Nat.pow_dvd_pow 2 hl).trans d2.1, (Nat.pow_dvd_pow 2 hl).trans d2.2.1, (Nat.pow_dvd_pow 2 hl).trans d2.2.2⟩
  · exact n2 ⟨(Nat.pow_dvd_pow 2 hl).trans d1.1, (Nat.pow_dvd_pow 2 hl).trans d1.2.1, (Nat.pow_dvd_pow 2 hl).trans d1.2.2⟩

lemma pow_ne_zero' (j : ℕ) : (2 : ℕ) ^ j ≠ 0 := by positivity

/-- at most one pattern holds -/
lemma ind_lower4 (J : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :
    ∑ j ∈ range J, ((if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0)) ≤
      if covT4 t then 1 else 0 := by
  by_cases hex : ∃ j ∈ range J, PA j t ∨ PB j t ∨ PC j t
  · obtain ⟨j₀, hj₀, hP⟩ := hex
    have hc : covT4 t := ⟨j₀, hP⟩
    rw [if_pos hc]
    have hlev : ∀ j, (PA j t ∨ PB j t ∨ PC j t) → j = j₀ := fun j hj =>
      level_eq j j₀ _ _ _ hj hP
    rw [sum_eq_single j₀]
    · have n1 : ¬ (PA j₀ t ∧ PB j₀ t) := fun ⟨h1, h2⟩ => pow_ne_zero' j₀ (h1.2.1.symm.trans h2.2.1)
      have n2 : ¬ (PA j₀ t ∧ PC j₀ t) := fun ⟨h1, h2⟩ => pow_ne_zero' j₀ (h1.1.symm.trans h2.1)
      have n3 : ¬ (PB j₀ t ∧ PC j₀ t) := fun ⟨h1, h2⟩ => pow_ne_zero' j₀ (h1.1.symm.trans h2.1)
      by_cases a : PA j₀ t <;> by_cases b : PB j₀ t <;> by_cases c : PC j₀ t <;> simp_all
    · intro j _ hne
      have h1 : ¬ PA j t := fun h => hne (hlev j (Or.inl h))
      have h2 : ¬ PB j t := fun h => hne (hlev j (Or.inr (Or.inl h)))
      have h3 : ¬ PC j t := fun h => hne (hlev j (Or.inr (Or.inr h)))
      simp [h1, h2, h3]
    · intro h; exact absurd hj₀ h
  · push_neg at hex
    have : ∑ j ∈ range J, ((if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0)) = 0 := by
      apply sum_eq_zero; intro j hj
      have := hex j hj
      simp [this.1, this.2.1, this.2.2]
    rw [this]; split_ifs <;> norm_num

lemma ind_upper4 (J : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :
    (if covT4 t then (1:ℝ) else 0) ≤
      ∑ j ∈ range J, ((if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0)) +
        (if gu t % 2 ^ J = 0 then 1 else 0) := by
  have hnn : ∀ j, 0 ≤ (if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0) := by
    intro j; split_ifs <;> norm_num
  have hlast : (0:ℝ) ≤ if gu t % 2 ^ J = 0 then 1 else 0 := by split_ifs <;> norm_num
  have hsum := sum_nonneg (fun j (_ : j ∈ range J) => hnn j)
  by_cases hc : covT4 t
  · rw [if_pos hc]
    obtain ⟨j, hj⟩ := hc
    by_cases hJ : j < J
    · have hterm : 1 ≤ (if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0) := by
        rcases (pat_iff3 j t).mp hj with h | h | h
        · rw [if_pos h]; split_ifs <;> norm_num
        · rw [if_pos h]; split_ifs <;> norm_num
        · rw [if_pos h]; split_ifs <;> norm_num
      have := single_le_sum (fun j _ => hnn j) (mem_range.mpr hJ)
      linarith
    · have hdvd : gu t % 2 ^ J = 0 :=
        Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by omega)).trans (pat_level j _ _ _ hj).1.1)
      rw [if_pos hdvd]
      linarith
  · rw [if_neg hc]; linarith

lemma count_PA (j H : ℕ) : ∑ t ∈ Qd H, (if PA j t then (1:ℝ) else 0) = (QdR (2 ^ (j + 1)) (2 ^ j) (2 ^ j) 0 H).card := by
  rw [sum_boole]; congr 2
lemma count_PB (j H : ℕ) : ∑ t ∈ Qd H, (if PB j t then (1:ℝ) else 0) = (QdR (2 ^ (j + 1)) (2 ^ j) 0 (2 ^ j) H).card := by
  rw [sum_boole]; congr 2
lemma count_PC (j H : ℕ) : ∑ t ∈ Qd H, (if PC j t then (1:ℝ) else 0) = (QdR (2 ^ (j + 1)) 0 (2 ^ j) (2 ^ j) H).card := by
  rw [sum_boole]; congr 2

lemma count_div4 (J H : ℕ) : ∑ t ∈ Qd H, (if gu t % 2 ^ J = 0 then (1:ℝ) else 0) =
    ∑ ρ ∈ range (2 ^ J), ∑ σ ∈ range (2 ^ J), ((QdR (2 ^ J) 0 ρ σ H).card : ℝ) := by
  have : ∀ t ∈ Qd H, (if gu t % 2 ^ J = 0 then (1:ℝ) else 0) =
      ∑ ρ ∈ range (2 ^ J), ∑ σ ∈ range (2 ^ J),
        (if gu t % 2 ^ J = 0 ∧ gv t % 2 ^ J = ρ ∧ gw t % 2 ^ J = σ then (1:ℝ) else 0) := by
    intro t _
    have hv : gv t % 2 ^ J ∈ range (2 ^ J) := mem_range.mpr (Nat.mod_lt _ (by positivity))
    have hw : gw t % 2 ^ J ∈ range (2 ^ J) := mem_range.mpr (Nat.mod_lt _ (by positivity))
    by_cases h : gu t % 2 ^ J = 0
    · rw [if_pos h]
      simp only [h, true_and]
      rw [sum_eq_single (gv t % 2 ^ J)]
      · simp [Nat.mod_lt _ (show 0 < 2 ^ J by positivity)]
      · intro ρ _ hne; apply sum_eq_zero; intro σ _; rw [if_neg]; rintro ⟨h1, -⟩; exact hne h1.symm
      · intro h'; exact absurd hv h'
    · rw [if_neg h]; simp [h]
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl; intro ρ _
  rw [sum_comm]
  apply sum_congr rfl; intro σ _
  rw [sum_boole]; congr 2

lemma geom_sum_eight (J : ℕ) : ∑ j ∈ range J, (1 / ((2 : ℝ) ^ (j + 1)) ^ 3 + 1 / ((2 : ℝ) ^ (j + 1)) ^ 3 +
    1 / ((2 : ℝ) ^ (j + 1)) ^ 3) = 3 / 7 * (1 - (1 / 8 : ℝ) ^ J) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have : ((2 : ℝ) ^ (n + 1)) ^ 3 = 8 * 8 ^ n := by
      rw [← pow_mul, show (n + 1) * 3 = 3 * (n + 1) by ring, pow_mul]; norm_num; rw [pow_succ]; ring
    rw [this, pow_succ, one_div_pow]
    field_simp
    ring

/-- **Theorem 10.4, `c₄ = 3/7`** (quadruple form) -/
theorem density_four_quads :
    Filter.Tendsto (fun H => (((Qd H).filter covT4).card : ℝ) / (Qd H).card) Filter.atTop (nhds (3 / 7)) := by
  set A : ℕ → ℕ → ℝ := fun j H => ((QdR (2 ^ (j + 1)) (2 ^ j) (2 ^ j) 0 H).card : ℝ)
  set B : ℕ → ℕ → ℝ := fun j H => ((QdR (2 ^ (j + 1)) (2 ^ j) 0 (2 ^ j) H).card : ℝ)
  set C : ℕ → ℕ → ℝ := fun j H => ((QdR (2 ^ (j + 1)) 0 (2 ^ j) (2 ^ j) H).card : ℝ)
  set D : ℕ → ℕ → ℝ := fun J H => ∑ ρ ∈ range (2 ^ J), ∑ σ ∈ range (2 ^ J), ((QdR (2 ^ J) 0 ρ σ H).card : ℝ)
  have hcount : ∀ H, ((((Qd H).filter covT4).card : ℝ)) = ∑ t ∈ Qd H, (if covT4 t then (1:ℝ) else 0) := by
    intro H; rw [sum_boole]
  have hsplit : ∀ J H, ∑ t ∈ Qd H, ∑ j ∈ range J,
      ((if PA j t then (1:ℝ) else 0) + (if PB j t then 1 else 0) + (if PC j t then 1 else 0)) =
      ∑ j ∈ range J, (A j H + B j H + C j H) := by
    intro J H
    rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [sum_add_distrib, sum_add_distrib, count_PA, count_PB, count_PC]
  have hlow : ∀ J H, ∑ j ∈ range J, (A j H + B j H + C j H) ≤ (((Qd H).filter covT4).card : ℝ) := by
    intro J H
    rw [hcount, ← hsplit]
    exact sum_le_sum (fun t _ => ind_lower4 J t)
  have hupp : ∀ J H, (((Qd H).filter covT4).card : ℝ) ≤ ∑ j ∈ range J, (A j H + B j H + C j H) + D J H := by
    intro J H
    rw [hcount, ← hsplit]
    refine le_trans (sum_le_sum (fun t _ => ind_upper4 J t)) (le_of_eq ?_)
    rw [sum_add_distrib, count_div4]
  have h2 : ∀ j, (2 : ℕ) ^ j < 2 ^ (j + 1) := fun j => Nat.pow_lt_pow_succ (by norm_num)
  have hpos : ∀ j, 0 < (2 : ℕ) ^ (j + 1) := fun j => by positivity
  have hlimA : ∀ (j : ℕ) (ρ₁ ρ₂ ρ₃ : ℕ), ρ₁ < 2 ^ (j + 1) → ρ₂ < 2 ^ (j + 1) → ρ₃ < 2 ^ (j + 1) →
      Filter.Tendsto (fun H => ((QdR (2 ^ (j + 1)) ρ₁ ρ₂ ρ₃ H).card : ℝ) / (Qd H).card) Filter.atTop
        (nhds (1 / ((2 : ℝ) ^ (j + 1)) ^ 3)) := by
    intro j ρ₁ ρ₂ ρ₃ a b c
    have := tendsto_QdR (2 ^ (j + 1)) ρ₁ ρ₂ ρ₃ (hpos j) a b c
    simpa using this
  have hLlim : ∀ J, Filter.Tendsto (fun H => (∑ j ∈ range J, (A j H + B j H + C j H)) / (Qd H).card) Filter.atTop
      (nhds (3 / 7 * (1 - (1 / 8 : ℝ) ^ J))) := by
    intro J
    rw [← geom_sum_eight]
    have := tendsto_finsetSum (range J) (fun j _ =>
      ((hlimA j _ _ _ (h2 j) (h2 j) (hpos j)).add (hlimA j _ _ _ (h2 j) (hpos j) (h2 j))).add
        (hlimA j _ _ _ (hpos j) (h2 j) (h2 j)))
    refine this.congr (fun H => ?_)
    rw [sum_div]; apply sum_congr rfl; intro j _; simp only [A, B, C]; rw [add_div, add_div]
  have hDlim : ∀ J, Filter.Tendsto (fun H => D J H / (Qd H).card) Filter.atTop (nhds ((1 / 2 : ℝ) ^ J)) := by
    intro J
    have hJ : 0 < (2 : ℕ) ^ J := by positivity
    have := tendsto_finsetSum (range (2 ^ J)) (fun ρ hρ => tendsto_finsetSum (range (2 ^ J)) (fun σ hσ =>
      tendsto_QdR (2 ^ J) 0 ρ σ hJ hJ (mem_range.mp hρ) (mem_range.mp hσ)))
    have e : ∑ ρ ∈ range (2 ^ J), ∑ σ ∈ range (2 ^ J), (1 / ((2 ^ J : ℕ) : ℝ) ^ 3) = (1 / 2 : ℝ) ^ J := by
      rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; push_cast
      rw [one_div_pow, ← pow_mul]
      have : (2 : ℝ) ^ (J * 3) = 2 ^ J * 2 ^ J * 2 ^ J := by rw [← pow_add, ← pow_add]; ring_nf
      rw [this]; field_simp
    rw [e] at this
    refine this.congr (fun H => ?_)
    simp only [D]; rw [sum_div]; apply sum_congr rfl; intro ρ _; rw [sum_div]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - 7 / 3 * a by linarith) (show (1 / 8 : ℝ) < 1 by norm_num)
    have hlt : a < 3 / 7 * (1 - (1 / 8 : ℝ) ^ J) := by linarith
    filter_upwards [(tendsto_order.1 (hLlim J)).1 a hlt] with H hH
    exact lt_of_lt_of_le hH (div_le_div_of_nonneg_right (hlow J H) (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < b - 3 / 7 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hlt : 3 / 7 * (1 - (1 / 8 : ℝ) ^ J) + (1 / 2 : ℝ) ^ J < b := by
      have : 0 ≤ (1 / 8 : ℝ) ^ J := by positivity
      linarith
    filter_upwards [(tendsto_order.1 ((hLlim J).add (hDlim J))).2 b hlt] with H hH
    refine lt_of_le_of_lt ?_ hH
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hupp J H) (Nat.cast_nonneg _)

/-- bridge: covered 4-sets ↔ covered quadruples -/
lemma card_covered_four (H : ℕ) :
    ((powersetCard 4 (range H)).filter E7.Cyclo.covered).card = ((Qd H).filter covT4).card := by
  symm
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ))
  · intro t ht
    rw [mem_filter, mem_Qd] at ht
    obtain ⟨⟨h1, h2, h3, h4⟩, hc⟩ := ht
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
    · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_singleton]
    · have e : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset ℕ) =
          {t.1, t.1 + gu t, t.1 + gv t, t.1 + gw t} := by
        simp only [gu, gv, gw]
        rw [Nat.add_sub_cancel' h1.le, Nat.add_sub_cancel' (h1.trans h2).le, Nat.add_sub_cancel' ((h1.trans h2).trans h3).le]
      rw [e, covered_quad_iff_pat _ _ _ _ (by simp only [gu]; omega) (by simp only [gu, gv]; omega)
        (by simp only [gv, gw]; omega)]
      exact hc
  · intro t ht s hs h
    rw [mem_filter, mem_Qd] at ht hs
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have h1 := (h t.1).mp (Or.inl rfl); have h2 := (h t.2.1).mp (Or.inr (Or.inl rfl))
    have h3 := (h t.2.2.1).mp (Or.inr (Or.inr (Or.inl rfl))); have h4 := (h t.2.2.2).mp (Or.inr (Or.inr (Or.inr rfl)))
    have h5 := (h s.1).mpr (Or.inl rfl); have h6 := (h s.2.1).mpr (Or.inr (Or.inl rfl))
    have h7 := (h s.2.2.1).mpr (Or.inr (Or.inr (Or.inl rfl))); have h8 := (h s.2.2.2).mpr (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := ht; obtain ⟨⟨b1, b2, b3, b4⟩, -⟩ := hs
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨hA1, hA2⟩, hcov⟩ := hA
    set e := A.orderEmbOfFin hA2
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have hAe : ({e 0, e 1, e 2, e 3} : Finset ℕ) = A := by
      rw [← Finset.image_orderEmbOfFin_univ A hA2]
      ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    refine ⟨(e 0, e 1, e 2, e 3), ?_, hAe⟩
    rw [mem_filter, mem_Qd]
    have h3 : e 3 ∈ A := Finset.orderEmbOfFin_mem A hA2 3
    refine ⟨⟨h01, h12, h23, mem_range.mp (hA1 h3)⟩, ?_⟩
    have e' : A = {e 0, e 0 + (e 1 - e 0), e 0 + (e 2 - e 0), e 0 + (e 3 - e 0)} := by
      rw [Nat.add_sub_cancel' h01.le, Nat.add_sub_cancel' (h01.trans h12).le,
        Nat.add_sub_cancel' ((h01.trans h12).trans h23).le, hAe]
    rw [e', covered_quad_iff_pat _ _ _ _ (by omega) (by omega) (by omega)] at hcov
    exact hcov

/-- **Theorem 10.4, `c₄ = 3/7`**: the proportion of algebraically covered sets among the 4-subsets of
`[0, H)` tends to `3/7`. -/
theorem density_four :
    Filter.Tendsto (fun H => (((powersetCard 4 (range H)).filter E7.Cyclo.covered).card : ℝ) /
      (powersetCard 4 (range H)).card) Filter.atTop (nhds (3 / 7)) := by
  refine density_four_quads.congr (fun H => ?_)
  rw [card_covered_four, card_Qd]

end E7.Cyclo4
