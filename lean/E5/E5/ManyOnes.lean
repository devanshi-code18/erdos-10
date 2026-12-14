import E5.Cylinder
import E5.TransferW

/-!
# Theorem 6.11, first consequence: primes with a proportion `3/4 − o(1)` of ones (under GRH mod `2^K`)

The cylinder: digit `0` and all digits above the block `[1, 1+h)` equal to `1`, `h = ⌈L/2 + 4 log₂ L⌉`.
All its members have `L − h` prescribed ones; by the binomial tail, all but `exp(h·h₂(1/2+η/2))` of them have
more than `(1/2 − η)h` ones in the block, fewer than its `≫ 2^h/L` primes.
(The paper states the error as `O(log L / L)`; the argument gives `O(√(log L / L))`, see THEOREMS.md.)
-/

namespace E5.Cyl

open Finset Real E5.Transfer

lemma logb_le_three_sqrt (x : ℝ) (hx : 1 ≤ x) : Real.logb 2 x ≤ 3 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log x = 2 * Real.log (√x) := by
    rw [← Real.log_rpow hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by linarith)]
  have h2 : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos hs
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg x]

/-- the asymptotic conditions -/
lemma eventually_ones (ε κ C₁ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (L : ℝ) * Real.log 2 < Real.exp ((L : ℝ) / 2 * κ) ∧ C₁ / L ≤ 1 / 2 ∧
      (L : ℝ) / 2 + 4 * Real.logb 2 L + 3 ≤ L ∧ (3 / 4) * (4 * Real.logb 2 L + 1) ≤ ε * L / 2 ∧ 16 ≤ L := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set B : ℝ := 8 * Real.log 2 / κ ^ 2 + 2 * |C₁| + (24 * 3 / 1) ^ 2 + (12 * 3 / ε) ^ 2 * 4 + 3 / ε + 16
  refine ⟨⌈B⌉₊, fun L hL => ?_⟩
  have hB := Nat.le_ceil B
  have hLB : B ≤ L := le_trans hB (by exact_mod_cast hL)
  have hb1 : 0 ≤ 8 * Real.log 2 / κ ^ 2 := by positivity
  have hb2 : 0 ≤ (24 * 3 / 1 : ℝ) ^ 2 := by positivity
  have hb3 : 0 ≤ (12 * 3 / ε) ^ 2 * 4 := by positivity
  have hb4 : 0 ≤ 3 / ε := by positivity
  have hL16 : (16 : ℝ) ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
  have hL0 : (0 : ℝ) < L := by linarith
  have hsq := logb_le_three_sqrt L (by linarith)
  have hs0 : 0 ≤ √(L : ℝ) := Real.sqrt_nonneg _
  have hss : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL0.le
  refine ⟨?_, ?_, ?_, ?_, by exact_mod_cast hL16⟩
  · have hy : 0 ≤ (L : ℝ) / 2 * κ := by positivity
    have hexp := Real.quadratic_le_exp_of_nonneg hy
    have : 8 * Real.log 2 / κ ^ 2 < L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  · rw [div_le_iff₀ hL0]
    have : 2 * |C₁| ≤ L := by simp only [B] at hLB; linarith
    linarith [le_abs_self C₁]
  · -- `4 log₂ L + 3 ≤ L/2` from `12 √L + 3 ≤ L/2`
    have h1 : (24 * 3 / 1 : ℝ) ^ 2 ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    have h2 : (72 : ℝ) ≤ √(L : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hL0.le]; norm_num at h1 ⊢; linarith
    nlinarith
  · -- `3 log₂ L + 3/4 ≤ εL/2`
    have h1 : (12 * 3 / ε) ^ 2 * 4 ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    have h2 : 12 * 3 / ε * 2 ≤ √(L : ℝ) := by
      rw [Real.le_sqrt (by positivity) hL0.le]; nlinarith
    have h3 : 3 / ε ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    rw [div_le_iff₀ hε] at h3
    have h4 : 72 ≤ ε * √(L : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      have e : ε * (12 * 3 / ε * 2) = 72 := by field_simp; ring
      linarith
    have h5 : 72 * √(L : ℝ) ≤ ε * L := by
      have := mul_le_mul_of_nonneg_right h4 hs0
      nlinarith
    nlinarith

end E5.Cyl

namespace E5.Cyl

open Finset Real E5.Transfer

lemma two_pow_sub_one_eq (q m : ℕ) (hq : q < 2 ^ m) (hbits : ∀ i < m, q.testBit i = true) : q = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · rw [hbits i hi]; simp [hi]
  · push Not at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi))]; simp; omega

set_option maxHeartbeats 2000000 in
/-- **Theorem 6.11, first consequence.** Under GRH for the Dirichlet `L`-functions modulo powers of `2`, for
every `ε > 0` and all large `L` there is a prime `p ∈ [2^{L−1}, 2^L)` with at least `(3/4 − ε)L` ones. -/
theorem many_ones (hG : GRHpow2) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ p : ℕ, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧
      (3 / 4 - ε) * L ≤ (E4.wt p : ℝ) := by
  classical
  obtain ⟨C₁, hC₁⟩ := cylinder_count hG
  set η : ℝ := min ε (1 / 4)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  set α' : ℝ := 1 / 2 + η / 2
  have hα'1 : α' < 1 := by simp only [α']; linarith
  have hα'h : 1 / 2 ≤ α' := by simp only [α']; linarith
  set κ : ℝ := Real.log 2 - Real.binEntropy α'
  have hκ : 0 < κ := by
    have : Real.binEntropy α' < Real.log 2 := Real.binEntropy_lt_log_two.2 (by simp only [α']; intro h; linarith)
    simp only [κ]; linarith
  obtain ⟨L₁, hL₁⟩ := eventually_ones η κ C₁ hη hκ
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hexpL, hC1L, hhfit, hlogε, hL16⟩ := hL₁ L hL
  have hL16r : (16 : ℝ) ≤ L := by exact_mod_cast hL16
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  set h := ⌈(L : ℝ) / 2 + 4 * Real.logb 2 L⌉₊
  have hh1 := Nat.le_ceil ((L : ℝ) / 2 + 4 * Real.logb 2 L)
  have hh2 := Nat.ceil_lt_add_one (show 0 ≤ (L : ℝ) / 2 + 4 * Real.logb 2 L by positivity)
  have hhL : h + 2 ≤ L := by
    have : (h : ℝ) + 2 < L + 1 := by linarith
    have : h + 2 < L + 1 := by exact_mod_cast this
    omega
  have hhr : (L : ℝ) / 2 ≤ h := by linarith
  -- the cylinder
  set P : Finset ℕ := insert 0 (Ico (1 + h) L)
  set val : ℕ → Bool := fun _ => true
  have hPsub : P ⊆ range L := by
    intro i hi; simp only [P, mem_insert, mem_Ico] at hi; rcases hi with rfl | hi <;> exact mem_range.2 (by omega)
  have hP0 : 0 ∈ P := mem_insert_self _ _
  have hPL : L - 1 ∈ P := by simp only [P, mem_insert, mem_Ico]; right; omega
  have hblock : ∀ i ∈ P, ¬ (1 ≤ i ∧ i < 1 + h) := by
    intro i hi; simp only [P, mem_insert, mem_Ico] at hi; omega
  have hcnt := hC₁ L (by omega) P val 1 h hPsub hP0 hPL rfl rfl le_rfl (by omega) hblock hh1
  set Cy := cyl L P val
  have hPcard : P.card = L - h := by
    simp only [P]; rw [card_insert_of_notMem (by simp), Nat.card_Ico]; omega
  have hCy : (Cy.card : ℝ) = 2 ^ h := by
    rw [card_cyl L P val hPsub, hPcard]; push_cast; congr 1; omega
  have hMpos : (0 : ℝ) < L * Real.log 2 := by positivity
  have hprimes : (2 : ℝ) ^ h / (L * Real.log 2) ≤ ((Cy.filter Nat.Prime).card : ℝ) := by
    have := (abs_le.1 hcnt).1
    rw [hCy] at this
    have h2 : C₁ / L * (2 * 2 ^ h / (L * Real.log 2)) ≤ 1 / 2 * (2 * 2 ^ h / (L * Real.log 2)) :=
      mul_le_mul_of_nonneg_right hC1L (by positivity)
    have e : (2 : ℝ) ^ h / (L * Real.log 2) = 2 * 2 ^ h / (L * Real.log 2) - 1 / 2 * (2 * 2 ^ h / (L * Real.log 2)) := by ring
    linarith
  -- members of the cylinder
  have hmemb : ∀ x ∈ Cy, x < 2 ^ L ∧ ∀ i ∈ P, x.testBit i = true := by
    intro x hx; simp only [Cy, cyl, mem_filter, mem_range] at hx; exact hx
  -- the bad set: few ones in the block
  set k := ⌊(1 / 2 - η) * h⌋₊
  set Bd := (Cy.filter Nat.Prime).filter (fun p => E4.wt (blk 1 h p) ≤ k)
  have hBd : (Bd.card : ℝ) ≤ Real.exp (h * Real.binEntropy α') := by
    set φ : ℕ → ℕ := fun p => 2 ^ h - 1 - blk 1 h p
    have hblk_lt : ∀ p, blk 1 h p < 2 ^ h := fun p => Nat.mod_lt _ (by positivity)
    have hinj : Set.InjOn φ Bd := by
      intro p hp p' hp' he
      simp only [Bd, mem_filter, coe_filter] at hp hp'
      have hb : blk 1 h p = blk 1 h p' := by
        simp only [φ] at he; have := hblk_lt p; have := hblk_lt p'; omega
      obtain ⟨hpL, hpP⟩ := hmemb p hp.1.1
      obtain ⟨hpL', hpP'⟩ := hmemb p' hp'.1.1
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hiL : L ≤ i
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hpL (Nat.pow_le_pow_right (by norm_num) hiL)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpL' (Nat.pow_le_pow_right (by norm_num) hiL))]
      · by_cases hib : 1 ≤ i ∧ i < 1 + h
        · have h1 := testBit_blk 1 h p (i - 1) (by omega)
          have h2 := testBit_blk 1 h p' (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at h1 h2
          rw [← h1, ← h2, hb]
        · have hiP : i ∈ P := by simp only [P, mem_insert, mem_Ico]; omega
          rw [hpP i hiP, hpP' i hiP]
    have hmaps : ∀ p ∈ Bd, φ p ∈ (range (2 ^ h)).filter (fun r => h - k - 1 < E4.wt r) := by
      intro p hp
      simp only [Bd, mem_filter] at hp
      simp only [mem_filter, mem_range, φ]
      have hc := E4.wt_compl h (blk 1 h p) (hblk_lt p)
      refine ⟨by have := hblk_lt p; have := Nat.one_le_two_pow (n := h); omega, ?_⟩
      have hkh : k < h := by
        have : (k : ℝ) ≤ (1 / 2 - η) * h := Nat.floor_le (by nlinarith)
        have : (k : ℝ) < h := by nlinarith
        exact_mod_cast this
      have h2 := hp.2
      omega
    have hc1 := card_le_card_of_injOn _ hmaps hinj
    rw [E4.card_wt_gt] at hc1
    have hsub : (range (h + 1)).filter (fun j => h - k - 1 < j) ⊆ (range (h + 1)).filter (fun j : ℕ => α' * h < j) := by
      intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hk : (k : ℝ) ≤ (1 / 2 - η) * h := Nat.floor_le (by nlinarith)
      have hj' : h - k ≤ j := by omega
      have hkh : k ≤ h := by
        have : (k : ℝ) ≤ h := by nlinarith
        exact_mod_cast this
      have : ((h - k : ℕ) : ℝ) ≤ j := by exact_mod_cast hj'
      rw [Nat.cast_sub hkh] at this
      have hh0 : (0 : ℝ) < h := by linarith
      simp only [α']; nlinarith
    have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun j => (h.choose j : ℝ)) (fun _ _ _ => by positivity)
    have := E4.sum_choose_gt_le h α' hα'h hα'1
    calc (Bd.card : ℝ) ≤ ((∑ j ∈ (range (h + 1)).filter (fun j => h - k - 1 < j), h.choose j : ℕ) : ℝ) := by
          exact_mod_cast hc1
      _ = ∑ j ∈ (range (h + 1)).filter (fun j => h - k - 1 < j), (h.choose j : ℝ) := by push_cast; rfl
      _ ≤ _ := hsum.trans this
  have hsmall : Real.exp (h * Real.binEntropy α') < (2 : ℝ) ^ h / (L * Real.log 2) := by
    rw [lt_div_iff₀ hMpos]
    have e : (2 : ℝ) ^ h = Real.exp (h * Real.binEntropy α') * Real.exp (h * κ) := by
      rw [← Real.exp_add, show (h : ℝ) * Real.binEntropy α' + h * κ = h * Real.log 2 by simp only [κ]; ring,
        ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]
    rw [e]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    refine lt_of_lt_of_le hexpL (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right hhr hκ.le
  have hlt : Bd.card < (Cy.filter Nat.Prime).card := by
    have : (Bd.card : ℝ) < ((Cy.filter Nat.Prime).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ Cy.filter Nat.Prime, p ∉ Bd := by
    by_contra hc; push Not at hc
    exact absurd (card_le_card (fun x hx => hc x hx)) (by omega)
  simp only [Bd, mem_filter, not_and, not_le] at hpB
  have hpC := (mem_filter.1 hp).1
  have hpp := (mem_filter.1 hp).2
  have hk := hpB ⟨hpC, hpp⟩
  obtain ⟨hpL, hpP⟩ := hmemb p hpC
  refine ⟨p, hpp, Nat.ge_two_pow_of_testBit (hpP _ hPL), hpL, ?_⟩
  -- the weight
  have hsplit := wt_split 1 h p
  have hlow : E4.wt (p % 2 ^ 1) = 1 := by
    have : p % 2 = 1 := by have := hpP 0 hP0; rw [Nat.testBit_zero] at this; simpa using this
    rw [pow_one, this]
    have := E4.wt_two_mul_add 0 1 (by norm_num); simpa [E4.wt_zero] using this
  have htop : E4.wt (p / 2 ^ (1 + h)) = L - 1 - h := by
    have hq : p / 2 ^ (1 + h) < 2 ^ (L - 1 - h) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L - 1 - h + (1 + h) = L by omega]; exact hpL
    have hbits : ∀ i < L - 1 - h, (p / 2 ^ (1 + h)).testBit i = true := by
      intro i hi
      rw [Nat.testBit_div_two_pow]
      exact hpP _ (by simp only [P, mem_insert, mem_Ico]; right; omega)
    rw [two_pow_sub_one_eq _ _ hq hbits]
    have := E4.wt_compl (L - 1 - h) 0 (by positivity)
    simpa [E4.wt_zero] using this
  have hmid : (1 / 2 - η) * h < (E4.wt (blk 1 h p) : ℝ) := by
    have := Nat.lt_floor_add_one ((1 / 2 - η) * h)
    have : (k : ℝ) + 1 ≤ E4.wt (blk 1 h p) := by exact_mod_cast hk
    linarith
  have hwt : (E4.wt p : ℝ) = 1 + E4.wt (blk 1 h p) + ((L : ℝ) - 1 - h) := by
    rw [hsplit, hlow, htop]; push_cast [Nat.cast_sub (by omega : h ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L)]; ring
  rw [hwt]
  -- `L − (1/2 + η) h ≥ (3/4 − ε) L`
  have hhup : (h : ℝ) ≤ L / 2 + 4 * Real.logb 2 L + 1 := by linarith
  have : (1 / 2 + η) * h ≤ (1 / 2 + η) * (L / 2 + 4 * Real.logb 2 L + 1) :=
    mul_le_mul_of_nonneg_left hhup (by linarith)
  have h34 : (1 / 2 + η) * (L / 2 + 4 * Real.logb 2 L + 1) ≤ L / 4 + ε * L := by
    have e : (1 / 2 + η) * ((L : ℝ) / 2 + 4 * Real.logb 2 L + 1) =
        L / 4 + η * L / 2 + (1 / 2 + η) * (4 * Real.logb 2 L + 1) := by ring
    have h1 : (1 / 2 + η) * (4 * Real.logb 2 L + 1) ≤ 3 / 4 * (4 * Real.logb 2 L + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : η * L / 2 + η * L / 2 ≤ ε * L := by nlinarith
    linarith
  nlinarith

end E5.Cyl
