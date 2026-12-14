import E5.ManyOnes

/-!
# Theorem 6.11, second consequence: `f(n) ≤ L/4 + o(L)` under GRH modulo powers of `2`

The cylinder of `p` (`M = L − 1` bits): digit `0` and the top digit `1`, the free block `[1, 1+h)`,
`h = ⌈M/2 + 4 log₂ M⌉`, the helper bit `1+h`, and `T = [h+2, L−3]` forced to give zeros of `n − p`
(Theorem 6.10's borrow construction). Theorem 6.11's count gives `≫ 2^h/L` primes in it, and the
binomial tail on the block leaves a prime with at most `(1/2+η)h` ones of `n − p` there.
-/

namespace E5.Cyl

open Finset Real E5.Transfer

/-- the asymptotic conditions -/
lemma eventually_quarter (ε κ C₁ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (L : ℝ) * Real.log 2 < Real.exp ((L : ℝ) / 2 * κ) ∧ C₁ / L ≤ 1 / 2 ∧
      (L : ℝ) / 2 + 4 * Real.logb 2 L + 6 ≤ L ∧ 4 + (3 / 4) * (4 * Real.logb 2 L + 1) ≤ ε * L / 2 ∧ 16 ≤ L := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set B : ℝ := 8 * Real.log 2 / κ ^ 2 + 2 * |C₁| + (24 * 3 / 1) ^ 2 + (12 * 3 / ε) ^ 2 * 4 * 4 + 3 / ε + 16 / ε + 32
  refine ⟨⌈B⌉₊, fun L hL => ?_⟩
  have hB := Nat.le_ceil B
  have hLB : B ≤ L := le_trans hB (by exact_mod_cast hL)
  have hb1 : 0 ≤ 8 * Real.log 2 / κ ^ 2 := by positivity
  have hb2 : 0 ≤ (24 * 3 / 1 : ℝ) ^ 2 := by positivity
  have hb3 : 0 ≤ (12 * 3 / ε) ^ 2 * 4 * 4 := by positivity
  have hb5 : 0 ≤ 16 / ε := by positivity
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
    have h3 : (32 : ℝ) ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    nlinarith
  · -- `4 + 3 log₂ L + 3/4 ≤ εL/2`
    have h1 : (12 * 3 / ε) ^ 2 * 4 * 4 ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    have h2 : 12 * 3 / ε * 2 * 2 ≤ √(L : ℝ) := by
      rw [Real.le_sqrt (by positivity) hL0.le]; nlinarith
    have h16 : 16 / ε ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    rw [div_le_iff₀ hε] at h16
    have h3 : 3 / ε ≤ L := by simp only [B] at hLB; linarith [abs_nonneg C₁]
    rw [div_le_iff₀ hε] at h3
    have h4 : 144 ≤ ε * √(L : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      have e : ε * (12 * 3 / ε * 2 * 2) = 144 := by field_simp; ring
      linarith
    have h5 : 144 * √(L : ℝ) ≤ ε * L := by
      have := mul_le_mul_of_nonneg_right h4 hs0
      nlinarith
    nlinarith

end E5.Cyl

namespace E5.Cyl

open Finset Real E5.Transfer

lemma helpers_single (a b : ℕ) (hab : a ≤ b) (ha : 2 ≤ a) : helpers (Icc a b) = {a - 1} := by
  unfold helpers
  ext x
  simp only [mem_image, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨s, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have : s = a := by by_contra hc; exact h4 ⟨by omega, by omega⟩
    rw [this]
  · rintro rfl; exact ⟨a, ⟨⟨le_rfl, hab⟩, ha, fun h => by omega⟩, rfl⟩

lemma wt_le_of_bits (q m : ℕ) (hm : 2 ≤ m) (hq : q < 2 ^ (m + 2)) (hz : ∀ i, 1 ≤ i → i < m → q.testBit i = false) :
    E4.wt q ≤ 3 := by
  have hs := E5.Transfer.wt_split 1 (m - 1) q
  have h1 : E4.wt (q % 2 ^ 1) ≤ 1 := E4.wt_le 1 _ (Nat.mod_lt _ (by positivity)) |>.trans (by simp)
  have h2 : blk 1 (m - 1) q = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < m - 1
    · rw [testBit_blk 1 (m - 1) q j hj]; exact hz _ (by omega) (by omega)
    · unfold blk; rw [Nat.testBit_mod_two_pow]; simp [hj]
  have h3 : E4.wt (q / 2 ^ (1 + (m - 1))) ≤ 2 := by
    apply E4.wt_le 2
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 2 + (1 + (m - 1)) = m + 2 by omega]; exact hq
  rw [hs, h2, E4.wt_zero]; omega

set_option maxHeartbeats 4000000 in
/-- **Theorem 6.11, second consequence.** Under GRH for the Dirichlet `L`-functions modulo powers of `2`,
for every `ε > 0` and every large `n` there is a prime `p ≤ n` with `wt(n − p) ≤ (1/4 + ε) log₂ n`;
so `f(n) ≤ L/4 + o(L)`. -/
theorem f_quarter (hG : GRHpow2) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (E4.wt (n - p) : ℝ) ≤ (1 / 4 + ε) * Real.logb 2 n := by
  classical
  obtain ⟨C₁, hC₁⟩ := cylinder_count hG
  set η : ℝ := min ε (1 / 4)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  set α : ℝ := 1 / 2 + η
  have hα1 : α < 1 := by simp only [α]; linarith
  have hαh : 1 / 2 ≤ α := by simp only [α]; linarith
  set κ : ℝ := Real.log 2 - Real.binEntropy α
  have hκ : 0 < κ := by
    have : Real.binEntropy α < Real.log 2 := Real.binEntropy_lt_log_two.2 (by simp only [α]; intro h; linarith)
    simp only [κ]; linarith
  obtain ⟨M₁, hM₁⟩ := eventually_quarter η κ C₁ hη hκ
  refine ⟨2 ^ (M₁ + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  set L := Nat.log 2 n + 1
  have hnL1 : 2 ^ (L - 1) ≤ n := by simp only [L, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have hnL2 : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  set M := L - 1
  have hMbig : M₁ ≤ M := by
    have : M₁ + 1 ≤ M := by simp only [M, L, Nat.add_sub_cancel]; exact Nat.le_log_of_pow_le (by norm_num) hn
    omega
  obtain ⟨hexpM, hC1M, hfit, hlogε, hM16⟩ := hM₁ M hMbig
  have hM16r : (16 : ℝ) ≤ M := by exact_mod_cast hM16
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogb0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by linarith)
  set h := ⌈(M : ℝ) / 2 + 4 * Real.logb 2 M⌉₊
  have hh1 := Nat.le_ceil ((M : ℝ) / 2 + 4 * Real.logb 2 M)
  have hh2 := Nat.ceil_lt_add_one (show 0 ≤ (M : ℝ) / 2 + 4 * Real.logb 2 M by positivity)
  have hhM : h + 5 ≤ M := by
    have : (h : ℝ) + 5 < M + 1 := by linarith
    have : h + 5 < M + 1 := by exact_mod_cast this
    omega
  have hLM : L = M + 1 := by simp only [M, L]; omega
  have hhr : (M : ℝ) / 2 ≤ h := by linarith
  -- the cylinder
  set T := Icc (h + 2) (L - 3)
  set v : ℕ → Bool := fun _ => false
  set P := posP L T
  set val := valP n L T v
  have hH : helpers T = {h + 1} := by
    rw [helpers_single (h + 2) (L - 3) (by omega) (by omega)]; rfl
  have hPsub : P ⊆ range M := by
    intro i hi
    simp only [P, posP, hH, mem_insert, mem_union, mem_singleton, T, mem_Icc] at hi
    rcases hi with rfl | rfl | hi | rfl
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
  have hP0 : 0 ∈ P := mem_insert_self _ _
  have hPM : M - 1 ∈ P := by simp only [P, posP, mem_insert]; right; left; omega
  have hv0 : val 0 = true := by simp [val, valP]
  have hvM : val (M - 1) = true := by simp only [val, valP]; rw [if_pos (Or.inr (by omega))]
  have hblock : ∀ i ∈ P, ¬ (1 ≤ i ∧ i < 1 + h) := by
    intro i hi
    simp only [P, posP, hH, mem_insert, mem_union, mem_singleton, T, mem_Icc] at hi
    omega
  have hcnt := hC₁ M (by omega) P val 1 h hPsub hP0 hPM hv0 hvM le_rfl (by omega) hblock hh1
  set Cy := cyl M P val
  have hPcard : P.card ≤ M - h := by
    have := posP_card L T
    have hr : runs T ≤ 1 := by
      unfold runs
      apply card_le_one.2
      intro a ha b hb
      simp only [mem_filter, T, mem_Icc] at ha hb
      have : a = h + 2 := by by_contra hc; exact ha.2 ⟨by omega, by omega⟩
      have : b = h + 2 := by by_contra hc; exact hb.2 ⟨by omega, by omega⟩
      omega
    have hT : T.card = L - 3 + 1 - (h + 2) := by simp only [T, Nat.card_Icc]
    have hPc : P.card ≤ T.card + runs T + 2 := this
    omega
  have hCy : (2 : ℝ) ^ h ≤ Cy.card := by
    rw [card_cyl M P val hPsub]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hMpos : (0 : ℝ) < M * Real.log 2 := by positivity
  have hprimes : (2 : ℝ) ^ h / (M * Real.log 2) ≤ ((Cy.filter Nat.Prime).card : ℝ) := by
    have := (abs_le.1 hcnt).1
    have h2 : C₁ / M * (2 * Cy.card / (M * Real.log 2)) ≤ 1 / 2 * (2 * Cy.card / (M * Real.log 2)) :=
      mul_le_mul_of_nonneg_right hC1M (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hMpos.le)
    have h3 : (2 : ℝ) ^ h / (M * Real.log 2) ≤ Cy.card / (M * Real.log 2) := div_le_div_of_nonneg_right hCy hMpos.le
    have e : (Cy.card : ℝ) / (M * Real.log 2) = 2 * Cy.card / (M * Real.log 2) - 1 / 2 * (2 * Cy.card / (M * Real.log 2)) := by ring
    linarith
  -- members
  have hmem : ∀ x ∈ Cy, x < 2 ^ M ∧ InCyl n T v L x ∧ x ≤ n := by
    intro x hx
    simp only [Cy, cyl, mem_filter, mem_range] at hx
    obtain ⟨hxM, hxP⟩ := hx
    have hcyl : InCyl n T v L x := by
      refine ⟨by rw [hxP 0 hP0, hv0], ?_, fun i hi => ?_, fun hh hhh => ?_⟩
      · have := hxP (L - 2) (mem_insert_of_mem (mem_insert_self _ _)); rw [this]; simp [val, valP]
      · have := hxP i (by simp only [P, posP, mem_insert, mem_union]; right; right; left; exact hi)
        rw [this]; simp only [val, valP]
        have := mem_Icc.1 hi
        rw [if_neg (by omega), if_pos hi]
      · have := hxP hh (by simp only [P, posP, mem_insert, mem_union]; right; right; right; exact hhh)
        rw [this]; simp only [val, valP]
        rw [hH, mem_singleton] at hhh
        rw [if_neg (by omega), if_neg (by simp only [T, mem_Icc]; omega)]
    have hnM : 2 ^ M ≤ n := by simp only [M]; exact hnL1
    exact ⟨hxM, hcyl, by omega⟩
  -- the bad set
  set k := ⌊α * h⌋₊
  set Bd := (Cy.filter Nat.Prime).filter (fun p => k < E4.wt (blk 1 h (n - p)))
  have hBd : (Bd.card : ℝ) ≤ Real.exp (h * Real.binEntropy α) := by
    have hinj : Set.InjOn (fun p => blk 1 h (n - p)) Bd := by
      intro p hp p' hp' he
      simp only [Bd, mem_filter, coe_filter] at hp hp'
      obtain ⟨hpM, hpc, hpn⟩ := hmem p hp.1.1
      obtain ⟨hpM', hpc', hpn'⟩ := hmem p' hp'.1.1
      have hbits : ∀ i, i < M → i ∉ Ico 1 (1 + h) → p.testBit i = p'.testBit i := by
        intro i hiM hiF
        simp only [mem_Ico, not_and_or, not_le, not_lt] at hiF
        have hiP : i ∈ P := by
          simp only [P, posP, hH, mem_insert, mem_union, mem_singleton, T, mem_Icc]; omega
        rw [(mem_filter.1 hp.1.1).2 i hiP, (mem_filter.1 hp'.1.1).2 i hiP]
      refine free_inj n M (Ico 1 (1 + h)) p p' hpM hpM' hpn hpn' hbits (fun i hi => ?_)
      simp only [mem_Ico] at hi
      have h1 := testBit_blk 1 h (n - p) (i - 1) (by omega)
      have h2 := testBit_blk 1 h (n - p') (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h1 h2
      rw [← h1, ← h2]; simp only at he; rw [he]
    have hmaps : ∀ p ∈ Bd, blk 1 h (n - p) ∈ (range (2 ^ h)).filter (fun r => k < E4.wt r) := by
      intro p hp
      simp only [Bd, mem_filter] at hp
      simp only [mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ (by positivity), hp.2⟩
    have hc1 := card_le_card_of_injOn _ hmaps hinj
    rw [E4.card_wt_gt] at hc1
    have hfilt : (range (h + 1)).filter (fun j => k < j) = (range (h + 1)).filter (fun j : ℕ => α * h < j) := by
      apply filter_congr; intro j _
      exact Nat.floor_lt (by positivity)
    rw [hfilt] at hc1
    have := E4.sum_choose_gt_le h α hαh hα1
    calc (Bd.card : ℝ) ≤ ((∑ j ∈ (range (h + 1)).filter (fun j : ℕ => α * h < j), h.choose j : ℕ) : ℝ) := by
          exact_mod_cast hc1
      _ = ∑ j ∈ (range (h + 1)).filter (fun j : ℕ => α * h < j), (h.choose j : ℝ) := by push_cast; rfl
      _ ≤ _ := this
  have hsmall : Real.exp (h * Real.binEntropy α) < (2 : ℝ) ^ h / (M * Real.log 2) := by
    rw [lt_div_iff₀ hMpos]
    have e : (2 : ℝ) ^ h = Real.exp (h * Real.binEntropy α) * Real.exp (h * κ) := by
      rw [← Real.exp_add, show (h : ℝ) * Real.binEntropy α + h * κ = h * Real.log 2 by simp only [κ]; ring,
        ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]
    rw [e]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    refine lt_of_lt_of_le hexpM (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right hhr hκ.le
  have hlt : Bd.card < (Cy.filter Nat.Prime).card := by
    have : (Bd.card : ℝ) < ((Cy.filter Nat.Prime).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ Cy.filter Nat.Prime, p ∉ Bd := by
    by_contra hc; push Not at hc
    exact absurd (card_le_card (fun x hx => hc x hx)) (by omega)
  simp only [Bd, mem_filter, not_and, not_lt] at hpB
  have hpC := (mem_filter.1 hp).1
  have hpp := (mem_filter.1 hp).2
  have hk := hpB ⟨hpC, hpp⟩
  obtain ⟨hpM, hpc, hpn⟩ := hmem p hpC
  refine ⟨p, hpp, hpn, ?_⟩
  have hforced := digits_forced n T v L p (fun i hi => by have := mem_Icc.1 hi; omega) hpc hpn
  set r := n - p
  have hrL : r < 2 ^ L := by simp only [r]; omega
  have hsplit := wt_split 1 h r
  have hlow : E4.wt (r % 2 ^ 1) ≤ 1 := E4.wt_le 1 _ (Nat.mod_lt _ (by positivity)) |>.trans (by simp)
  have hhigh : E4.wt (r / 2 ^ (1 + h)) ≤ 3 := by
    apply wt_le_of_bits _ (L - 3 - h) (by omega)
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L - 3 - h + 2 + (1 + h) = L by omega]; exact hrL
    · intro i hi1 hi2
      rw [Nat.testBit_div_two_pow]
      exact hforced _ (by simp only [T, mem_Icc]; omega)
  have hmid : (E4.wt (blk 1 h r) : ℝ) ≤ α * h := by
    have : E4.wt (blk 1 h r) ≤ k := hk
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
  have hlog : (M : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn1), Real.rpow_natCast]
    exact_mod_cast hnL1
  have hhup : (h : ℝ) ≤ M / 2 + 4 * Real.logb 2 M + 1 := by linarith
  have hwt : (E4.wt r : ℝ) ≤ 4 + α * h := by
    rw [hsplit, Nat.cast_add, Nat.cast_add]
    have h1 : (E4.wt (r % 2 ^ 1) : ℝ) ≤ 1 := by exact_mod_cast hlow
    have h3 : (E4.wt (r / 2 ^ (1 + h)) : ℝ) ≤ 3 := by exact_mod_cast hhigh
    have := add_le_add (add_le_add h1 hmid) h3
    calc _ ≤ 1 + α * h + 3 := this
      _ = 4 + α * h := by ring
  have hαh' : α * h ≤ α * (M / 2 + 4 * Real.logb 2 M + 1) := mul_le_mul_of_nonneg_left hhup (by linarith)
  have hfin : 4 + α * (M / 2 + 4 * Real.logb 2 M + 1) ≤ (1 / 4 + ε) * M := by
    have e : α * ((M : ℝ) / 2 + 4 * Real.logb 2 M + 1) = M / 4 + η * M / 2 + α * (4 * Real.logb 2 M + 1) := by
      simp only [α]; ring
    have h1 : α * (4 * Real.logb 2 M + 1) ≤ 3 / 4 * (4 * Real.logb 2 M + 1) :=
      mul_le_mul_of_nonneg_right (by simp only [α]; linarith) (by positivity)
    have h2 : η * M / 2 + η * M / 2 ≤ ε * M := by nlinarith
    linarith
  have hcoef : 0 ≤ 1 / 4 + ε := by linarith
  calc (E4.wt r : ℝ) ≤ 4 + α * h := hwt
    _ ≤ (1 / 4 + ε) * M := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hcoef

end E5.Cyl
