import E4.Exceptional
import E4.Gaps

/-!
# Theorem 6.8 from the mean value (no gap-square step)

`gaps_of_mv`: from `∫_X^{2X}(ψ(x+h) - ψ(x) - h)² ≤ C h X (log X)^m` for all `1 ≤ h ≤ X` (`m ≥ 4`)
and the weak growing bound `f(n) ≤ (1/2) log₂ n` for large `n`, uniformly in `k`,
`E_k(X) ≤ C' X (log X)^m 2^{-k}`.

An `n` whose window `(n - 2^k, n]` contains a prime has `f(n) ≤ k`. In a dyadic block, the `n` with
a prime-free window are counted by the mean value through residue classes mod `2^k` (`poor_count`
with threshold `0`).
-/

namespace E4

open Real Finset Chebyshev Filter

noncomputable section

lemma budget_le_of_window (n k p : ℕ) (hp : p.Prime) (hpn : p ≤ n) (hnp : n - p < 2 ^ k) :
    budget n ≤ k :=
  (budget_le_of n p hp hpn).trans (wt_le k (n - p) hnp)

open Classical in
/-- one dyadic block, fixed budget `k` -/
theorem block_bound_k (C : ℝ) (m j k : ℕ) (hk : 1 ≤ k) (hkj : k + 1 ≤ j)
    (hsel : ∫ x in ((2 : ℝ) ^ j)..2 * (2 : ℝ) ^ j,
        (ψ (x + (2 : ℝ) ^ k / 2) - ψ x - (2 : ℝ) ^ k / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ k / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m)
    (htail : ((0 : ℕ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ) * (Nat.sqrt (2 ^ k) + 1)) *
        log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 4) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n)).card : ℝ) ≤
      (2 : ℝ) ^ k + 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m / (2 : ℝ) ^ k := by
  set P := (Ioc (2 ^ j + 2 ^ k) (2 ^ (j + 1))).filter
    (fun n => ((Ioc (n - 2 ^ k) n).filter Nat.Prime).card ≤ 0) with hP
  have hsub : (Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n) ⊆
      Ioc (2 ^ j) (2 ^ j + 2 ^ k) ∪ P := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    simp only [mem_union, mem_Ioc, hP, mem_filter]
    by_cases h1 : n ≤ 2 ^ j + 2 ^ k
    · left; exact ⟨hn.1.1, h1⟩
    · right
      refine ⟨⟨by omega, hn.1.2⟩, ?_⟩
      by_contra hrich
      push Not at hrich
      obtain ⟨p, hp⟩ := Finset.card_pos.1 hrich
      simp only [mem_filter, mem_Ioc] at hp
      have := budget_le_of_window n k p hp.2 hp.1.2 (by omega)
      omega
  have hpc := poor_count C m j k 0 hk hkj hsel htail
  rw [← hP] at hpc
  have hy2 : (2 : ℝ) ≤ 2 ^ k := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    simpa using this
  have hPc : (P.card : ℝ) ≤ 16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity)]
    have e : (P.card : ℝ) * ((2 : ℝ) ^ k / 2) * ((2 : ℝ) ^ k / 2 / 2) ^ 2 =
        (P.card : ℝ) * (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 2 / 32 := by ring
    have e2 : (2 : ℝ) ^ k * (C * ((2 : ℝ) ^ k / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m) =
        16 * C * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m * ((2 : ℝ) ^ k) ^ 2 / 32 := by ring
    rw [e, e2] at hpc
    have h3 : 0 < ((2 : ℝ) ^ k) ^ 2 / 32 := by positivity
    nlinarith
  calc (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n)).card : ℝ)
      ≤ ((Ioc (2 ^ j) (2 ^ j + 2 ^ k) ∪ P).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ((Ioc (2 ^ j) (2 ^ j + 2 ^ k)).card : ℝ) + P.card := by exact_mod_cast card_union_le _ _
    _ ≤ _ := by
        rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
        push_cast; linarith

lemma Ek_le_X (k : ℕ) (X : ℝ) (hX : 0 ≤ X) : (Ek k X : ℝ) ≤ X := by
  unfold Ek
  have h1 : ((Icc 2 ⌊X⌋₊).filter (fun n => k < budget n)).card ≤ ⌊X⌋₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  calc (((Icc 2 ⌊X⌋₊).filter (fun n => k < budget n)).card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ X := Nat.floor_le hX

lemma log_ge_one_of (X : ℝ) (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  have : Real.exp 1 ≤ X := by have := Real.exp_one_lt_d9; linarith
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this

lemma logb_le_two_log (X : ℝ) (hX : 1 ≤ X) : logb 2 X ≤ 2 * Real.log X := by
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Theorem 6.8 from the mean value**: `E_k(X) ≤ C' X (log X)^m 2^{-k}` uniformly in `k`. -/
theorem gaps_of_mv (m : ℕ) (hm : 4 ≤ m) (hS : SelbergMeanValueK m)
    (hG : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ (1 / 2) * logb 2 n) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (Ek k X : ℝ) ≤ C * X * Real.log X ^ m / 2 ^ k := by
  obtain ⟨C, X0, hC⟩ := hS
  obtain ⟨n₀, hn₀⟩ := hG
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  obtain ⟨j0, hj0⟩ := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop
    X0 |>.exists_forall_of_atTop
  set Cf := 64 * 256 + (n₀ : ℝ) + ((2 : ℝ) ^ j0 + 1) + 5 + 32 * C' with hCf
  refine ⟨Cf, 3, fun X hX k => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL1 := log_ge_one_of X hX
  have hLm : Real.log X ^ 4 ≤ Real.log X ^ m := pow_le_pow_right₀ hL1 hm
  have hLm1 : 1 ≤ Real.log X ^ m := one_le_pow₀ hL1
  have hLLm : Real.log X ≤ Real.log X ^ m := by
    calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
      _ ≤ Real.log X ^ m := pow_le_pow_right₀ hL1 (by omega)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hEX := Ek_le_X k X hX0.le
  have hCf0 : 0 ≤ Cf := by positivity
  set L2 := logb 2 X with hL2
  have hL2le := logb_le_two_log X (by linarith)
  have hL20 : 0 ≤ L2 := Real.logb_nonneg one_lt_two (by linarith)
  -- case 1: small `k`
  by_cases hA : (2 : ℝ) ^ k ≤ 64 * (L2 + 2) ^ 4
  · have h1 : (L2 + 2) ^ 4 ≤ 256 * Real.log X ^ 4 := by
      have : L2 + 2 ≤ 4 * Real.log X := by linarith
      calc (L2 + 2) ^ 4 ≤ (4 * Real.log X) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        _ = 256 * Real.log X ^ 4 := by ring
    rw [le_div_iff₀ h2k]
    calc (Ek k X : ℝ) * 2 ^ k ≤ X * (64 * (L2 + 2) ^ 4) := mul_le_mul hEX hA h2k.le hX0.le
      _ ≤ X * (64 * (256 * Real.log X ^ m)) := by gcongr; linarith
      _ ≤ Cf * X * Real.log X ^ m := by
          have : 64 * 256 ≤ Cf := by
            rw [hCf]; have := hC'0; have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
            have : (0 : ℝ) < 2 ^ j0 := by positivity
            linarith
          nlinarith [mul_nonneg hX0.le (le_trans zero_le_one hLm1)]
  push Not at hA
  -- case 2: large `k`
  by_cases hB : (1 / 2 : ℝ) * L2 ≤ k
  · rw [le_div_iff₀ h2k]
    by_cases hXk : X < 2 ^ k
    · -- no exceptions at all
      have : Ek k X = 0 := by
        unfold Ek
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hn
        simp only [mem_Icc] at hn
        have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hX0.le)
        have : n - 2 < 2 ^ k := by
          have : (n : ℝ) < 2 ^ k := lt_of_le_of_lt hnX hXk
          have : n < 2 ^ k := by exact_mod_cast this
          omega
        have := budget_le_of_window n k 2 Nat.prime_two hn.1 this
        omega
      rw [this]; simp; positivity
    · push Not at hXk
      have hcount : (Ek k X : ℝ) ≤ n₀ := by
        unfold Ek
        have hsub : (Icc 2 ⌊X⌋₊).filter (fun n => k < budget n) ⊆ range n₀ := by
          intro n hn
          simp only [mem_filter, mem_Icc] at hn
          simp only [mem_range]
          by_contra hlt
          push Not at hlt
          obtain ⟨p, hp, hpn, hw⟩ := hn₀ n hlt
          have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hX0.le)
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          have : logb 2 (n : ℝ) ≤ L2 := Real.logb_le_logb_of_le one_lt_two (by linarith) hnX
          have hwk : (wt (n - p) : ℝ) ≤ k := by linarith
          have hb : (budget n : ℝ) ≤ (wt (n - p) : ℝ) := by exact_mod_cast budget_le_of n p hp hpn
          have : (budget n : ℝ) ≤ k := hb.trans hwk
          have : budget n ≤ k := by exact_mod_cast this
          omega
        calc (((Icc 2 ⌊X⌋₊).filter (fun n => k < budget n)).card : ℝ) ≤ ((range n₀).card : ℝ) := by
              exact_mod_cast card_le_card hsub
          _ = n₀ := by simp
      have h1 : (n₀ : ℝ) ≤ Cf := by
        rw [hCf]; have := hC'0; have : (0 : ℝ) < 2 ^ j0 := by positivity
        linarith
      calc (Ek k X : ℝ) * 2 ^ k ≤ n₀ * X := mul_le_mul hcount hXk h2k.le (Nat.cast_nonneg _)
        _ ≤ Cf * X := mul_le_mul_of_nonneg_right h1 hX0.le
        _ ≤ Cf * X * Real.log X ^ m := le_mul_of_one_le_right (by positivity) hLm1
  push Not at hB
  -- case 3: the dyadic blocks
  have hk10 : 1 ≤ k := by
    by_contra h; push Not at h
    have : k = 0 := by omega
    rw [this, pow_zero] at hA
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ L2 + 2 by linarith) 4
    norm_num at this; linarith
  have h22k : (2 : ℝ) ^ k * 2 ^ k < X := by
    have : (2 : ℝ) ^ k * 2 ^ k = 2 ^ ((2 * k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_add]; congr 1; ring
    rw [this]
    have hX' : X = (2 : ℝ) ^ L2 := (Real.rpow_logb (by norm_num) (by norm_num) hX0).symm
    rw [hX']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)
  have h2kX : (2 : ℝ) ^ k ≤ X := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  set N := ⌊X⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ X by linarith))
  set J := Nat.log 2 N with hJ
  have h2J : (2 : ℝ) ^ J ≤ X := by
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have : ((2 ^ J : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this; exact this.trans (Nat.floor_le hX0.le)
  have hJL : (J : ℝ) ≤ L2 := by
    rw [hL2, Real.le_logb_iff_rpow_le one_lt_two hX0, Real.rpow_natCast]; exact h2J
  set J1 := max j0 (k + 1) with hJ1
  -- the cover
  have hsub : (Icc 2 N).filter (fun n => k < budget n) ⊆ range (2 ^ J1 + 1) ∪
      (Icc J1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n)) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    simp only [mem_union, mem_range, mem_biUnion, mem_Icc, mem_filter, mem_Ioc]
    by_cases h : n ≤ 2 ^ J1
    · left; omega
    · right
      have hn1 : n - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := J1); omega
      refine ⟨Nat.log 2 (n - 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩, hn.2⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      · exact Nat.log_mono_right (by omega)
      · have := Nat.pow_log_le_self 2 hn1; omega
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1); omega
  -- each block
  have hblock : ∀ j ∈ Icc J1 J, (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n)).card
      : ℝ) ≤ (2 : ℝ) ^ k + 16 * C' * (2 : ℝ) ^ j * Real.log X ^ m / (2 : ℝ) ^ k := by
    intro j hj
    simp only [mem_Icc] at hj
    have hj0' : j0 ≤ j := le_trans (le_max_left _ _) hj.1
    have hkj : k + 1 ≤ j := le_trans (le_max_right _ _) hj.1
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj.2
    have h2j : (2 : ℝ) ^ j ≤ X := le_trans (pow_le_pow_right₀ (by norm_num) hj.2) h2J
    have hy2 : (2 : ℝ) ≤ 2 ^ k := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk10
      simpa using this
    have hsel := hC ((2 : ℝ) ^ j) ((2 : ℝ) ^ k / 2) (hj0 j hj0') (by linarith) (by
      have : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)
    have htail : ((0 : ℕ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ) * (Nat.sqrt (2 ^ k) + 1)) *
        Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 4 := by
      rw [Nat.log_pow (by norm_num)]
      push_cast
      rw [Real.log_pow]
      push_cast
      set sq := Real.sqrt ((2 : ℝ) ^ k) with hsq
      have hsq2 : sq ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt (by positivity)
      have hsq1 : 1 ≤ sq := by rw [hsq]; exact Real.one_le_sqrt.2 (by linarith)
      have hns : (Nat.sqrt (2 ^ k) : ℝ) ≤ sq := by
        have := Real.nat_sqrt_le_real_sqrt (a := 2 ^ k); push_cast at this; exact this
      have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have hj1 : (j : ℝ) + 1 ≤ L2 + 2 := by linarith
      have h64 : 64 * ((j : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ k := by
        have := pow_le_pow_left₀ (by positivity) hj1 4
        linarith
      have h8 : 8 * ((j : ℝ) + 1) ^ 2 ≤ sq := by
        rw [hsq]; apply Real.le_sqrt_of_sq_le; nlinarith
      calc ((0 : ℝ) + ((j : ℝ) + 1) * ((Nat.sqrt (2 ^ k) : ℝ) + 1)) * (((j : ℝ) + 1) * Real.log 2)
          ≤ ((j : ℝ) + 1) * (2 * sq) * (((j : ℝ) + 1) * 1) := by
            rw [zero_add]
            apply mul_le_mul _ (mul_le_mul_of_nonneg_left hl2 (by positivity)) (by positivity)
              (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * ((j : ℝ) + 1) ^ 2 * sq := by ring
        _ ≤ sq * sq / 4 := by nlinarith
        _ = (2 : ℝ) ^ k / 4 := by rw [← hsq2]; ring
    have hb := block_bound_k C m j k hk10 hkj hsel htail
    refine hb.trans ?_
    have hlog : Real.log ((2 : ℝ) ^ j) ^ m ≤ Real.log X ^ m :=
      pow_le_pow_left₀ (Real.log_nonneg (one_le_pow₀ (by norm_num)))
        (Real.log_le_log (by positivity) h2j) m
    have hCC : C ≤ C' := le_max_left _ _
    have : 16 * C * (2 : ℝ) ^ j * Real.log ((2 : ℝ) ^ j) ^ m ≤
        16 * C' * (2 : ℝ) ^ j * Real.log X ^ m := by
      have h0 : 0 ≤ Real.log ((2 : ℝ) ^ j) ^ m :=
        pow_nonneg (Real.log_nonneg (one_le_pow₀ (by norm_num))) m
      calc 16 * C * (2 : ℝ) ^ j * Real.log ((2 : ℝ) ^ j) ^ m
          ≤ 16 * C' * (2 : ℝ) ^ j * Real.log ((2 : ℝ) ^ j) ^ m := by gcongr
        _ ≤ _ := by gcongr
    have := div_le_div_of_nonneg_right this h2k.le
    linarith
  -- the sum
  have hgeom : ∑ j ∈ Icc J1 J, (2 : ℝ) ^ j ≤ 2 * X := by
    calc ∑ j ∈ Icc J1 J, (2 : ℝ) ^ j ≤ ∑ j ∈ range (J + 1), (2 : ℝ) ^ j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
          · intro j _ _; positivity
      _ = 2 ^ (J + 1) - 1 := by
          have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (J + 1)
          rw [this]; norm_num
      _ ≤ 2 * X := by rw [pow_succ]; linarith
  have hcardJ : ((Icc J1 J).card : ℝ) ≤ J + 1 := by
    rw [Nat.card_Icc]; push_cast
    have : J + 1 - J1 ≤ J + 1 := Nat.sub_le _ _
    exact_mod_cast this
  have hEk : (Ek k X : ℝ) ≤ ((2 : ℝ) ^ j0 + 2 ^ (k + 1) + 1) +
      ((J : ℝ) + 1) * 2 ^ k + 32 * C' * X * Real.log X ^ m / 2 ^ k := by
    unfold Ek
    calc (((Icc 2 N).filter (fun n => k < budget n)).card : ℝ)
        ≤ ((range (2 ^ J1 + 1) ∪ (Icc J1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((range (2 ^ J1 + 1)).card : ℝ) + ((Icc J1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n))).card := by
          exact_mod_cast card_union_le _ _
      _ ≤ ((range (2 ^ J1 + 1)).card : ℝ) + ∑ j ∈ Icc J1 J,
            (((Ioc (2 ^ j) (2 ^ (j + 1))).filter (fun n => k < budget n)).card : ℝ) := by
          gcongr; exact_mod_cast card_biUnion_le
      _ ≤ ((range (2 ^ J1 + 1)).card : ℝ) + ∑ j ∈ Icc J1 J,
            ((2 : ℝ) ^ k + 16 * C' * (2 : ℝ) ^ j * Real.log X ^ m / (2 : ℝ) ^ k) := by
          gcongr with j hj; exact hblock j hj
      _ = ((range (2 ^ J1 + 1)).card : ℝ) + ((Icc J1 J).card : ℝ) * 2 ^ k +
            16 * C' * Real.log X ^ m / 2 ^ k * ∑ j ∈ Icc J1 J, (2 : ℝ) ^ j := by
          have hs : ∑ j ∈ Icc J1 J, ((2 : ℝ) ^ k + 16 * C' * (2 : ℝ) ^ j * Real.log X ^ m /
              (2 : ℝ) ^ k) = ((Icc J1 J).card : ℝ) * 2 ^ k +
              16 * C' * Real.log X ^ m / 2 ^ k * ∑ j ∈ Icc J1 J, (2 : ℝ) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hs]; ring
      _ ≤ ((2 : ℝ) ^ j0 + 2 ^ (k + 1) + 1) + ((J : ℝ) + 1) * 2 ^ k +
            16 * C' * Real.log X ^ m / 2 ^ k * (2 * X) := by
          gcongr
          · rw [card_range]; push_cast
            have : (2 : ℝ) ^ J1 ≤ 2 ^ j0 + 2 ^ (k + 1) := by
              rcases le_total j0 (k + 1) with h | h
              · rw [hJ1, max_eq_right h]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j0]
              · rw [hJ1, max_eq_left h]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k + 1)]
            linarith
      _ = _ := by ring
  -- final arithmetic
  rw [le_div_iff₀ h2k]
  have hXk : 1 ≤ X / 2 ^ k := by rw [le_div_iff₀ h2k]; linarith
  have hJ2 : (J : ℝ) + 3 ≤ 5 * Real.log X := by linarith
  have t1 : ((2 : ℝ) ^ j0 + 1) * 2 ^ k ≤ ((2 : ℝ) ^ j0 + 1) * X * Real.log X ^ m := by
    have : (2 : ℝ) ^ k ≤ X * Real.log X ^ m := by nlinarith
    have h0 : (0 : ℝ) ≤ 2 ^ j0 + 1 := by positivity
    calc ((2 : ℝ) ^ j0 + 1) * 2 ^ k ≤ ((2 : ℝ) ^ j0 + 1) * (X * Real.log X ^ m) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have t2 : ((2 : ℝ) ^ (k + 1) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k ≤ 5 * X * Real.log X ^ m := by
    have e : ((2 : ℝ) ^ (k + 1) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k = ((J : ℝ) + 3) * (2 ^ k * 2 ^ k) := by
      rw [pow_succ]; ring
    rw [e]
    calc ((J : ℝ) + 3) * (2 ^ k * 2 ^ k) ≤ (5 * Real.log X) * X := by
          apply mul_le_mul hJ2 h22k.le (by positivity) (by positivity)
      _ ≤ 5 * Real.log X ^ m * X := by gcongr
      _ = _ := by ring
  have t3 : 32 * C' * X * Real.log X ^ m / 2 ^ k * 2 ^ k = 32 * C' * X * Real.log X ^ m := by
    field_simp
  calc (Ek k X : ℝ) * 2 ^ k ≤ (((2 : ℝ) ^ j0 + 2 ^ (k + 1) + 1) +
        ((J : ℝ) + 1) * 2 ^ k + 32 * C' * X * Real.log X ^ m / 2 ^ k) * 2 ^ k :=
        mul_le_mul_of_nonneg_right hEk h2k.le
    _ = ((2 : ℝ) ^ j0 + 1) * 2 ^ k + ((2 : ℝ) ^ (k + 1) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k +
        32 * C' * X * Real.log X ^ m / 2 ^ k * 2 ^ k := by ring
    _ ≤ ((2 : ℝ) ^ j0 + 1) * X * Real.log X ^ m + 5 * X * Real.log X ^ m +
        32 * C' * X * Real.log X ^ m := by rw [t3]; linarith
    _ ≤ Cf * X * Real.log X ^ m := by
        have hXL : 0 ≤ X * Real.log X ^ m := by positivity
        have e : Cf * X * Real.log X ^ m = (64 * 256 + (n₀ : ℝ)) * (X * Real.log X ^ m) +
            (((2 : ℝ) ^ j0 + 1) * X * Real.log X ^ m + 5 * X * Real.log X ^ m +
              32 * C' * X * Real.log X ^ m) := by rw [hCf]; ring
        rw [e]
        have : 0 ≤ (64 * 256 + (n₀ : ℝ)) * (X * Real.log X ^ m) := by positivity
        linarith

end

end E4
