import E4.GapsMV

/-!
# Theorem 6.8 from the mean value with any `(log X)^m`, `m ≥ 2`

A window `(A, A + y]` with `(y+1)² ≤ A` holds at most one `k`-th power for each `k ≥ 2`
(`card_kth_powers_le_one`), so at most `log₂ N` proper prime powers. With this, the poor-window
count (`poor_count'`) needs only `2^l ≳ (log N)²`, and `gaps_of_mv'` gives
`E_k(X) ≤ C X (log X)^m 2^{-k}` from `SelbergMeanValueK m` for every `m ≥ 2` (with the growing
bound `f(n) ≤ (1/3) log₂ n` for large `n`).
-/

namespace E4

open Real Finset Chebyshev Filter
open ArithmeticFunction hiding log

noncomputable section

/-- a window `(a, a + y]` with `(y + 1)² ≤ a` holds at most one `k`-th power (`k ≥ 2`) -/
lemma card_kth_powers_le_one (a y k : ℕ) (hk : 2 ≤ k) (hya : (y + 1) ^ 2 ≤ a) :
    ((Ioc a (a + y)).filter (fun m => ∃ u, u ^ k = m)).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro m1 hm1 m2 hm2
  simp only [mem_filter, mem_Ioc] at hm1 hm2
  obtain ⟨⟨a1, b1⟩, u, rfl⟩ := hm1
  obtain ⟨⟨a2, b2⟩, v, rfl⟩ := hm2
  -- distinct `k`-th powers in the window are more than `y` apart
  have key : ∀ u v : ℕ, u < v → a < u ^ k → v ^ k ≤ a + y → False := by
    intro u v huv hu hv
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hk' : k = (k - 1) + 1 := by omega
    have h1 : u ^ k ≤ w ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : w ^ (k - 1) ≤ (w + 1) ^ (k - 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : w ^ k + (w + 1) ^ (k - 1) ≤ (w + 1) ^ k := by
      rw [hk', pow_succ, pow_succ, Nat.add_sub_cancel]
      nlinarith
    have h4 : y + 1 ≤ (w + 1) ^ (k - 1) := by
      by_contra hc
      push Not at hc
      have h5 : ((w + 1) ^ (k - 1)) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h6 : (w + 1) ^ k ≤ ((w + 1) ^ (k - 1)) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h7 : y ^ 2 < (y + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    omega
  rcases lt_trichotomy u v with h | h | h
  · exact (key u v h a1 b2).elim
  · rw [h]
  · exact (key v u h a2 b1).elim

lemma card_primePow_le' (a y : ℕ) (hya : (y + 1) ^ 2 ≤ a) :
    ((Ioc a (a + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤ Nat.log 2 (a + y) := by
  set K := Nat.log 2 (a + y)
  have hsub : (Ioc a (a + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      (Icc 2 K).biUnion (fun k => (Ioc a (a + y)).filter (fun m => ∃ u, u ^ k = m)) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, hpp, hnp⟩ := hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 1 := by omega
      subst this; simp at hnp; exact hnp hp
    have hkK : k ≤ K := Nat.le_log_of_pow_le (by norm_num)
      ((Nat.pow_le_pow_left hp.two_le k).trans h2)
    simp only [mem_biUnion, mem_Icc, mem_filter, mem_Ioc]
    exact ⟨k, ⟨hk2, hkK⟩, ⟨h1, h2⟩, p, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ k ∈ Icc 2 K, ((Ioc a (a + y)).filter (fun m => ∃ u, u ^ k = m)).card := card_biUnion_le
    _ ≤ ∑ k ∈ Icc 2 K, 1 := sum_le_sum (fun k hk => card_kth_powers_le_one a y k
        (mem_Icc.1 hk).1 hya)
    _ = K + 1 - 2 := by rw [sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    _ ≤ K := by omega

lemma poor_psi' (n l R N : ℕ) (hyn : 2 ^ l ≤ n) (hnN : n ≤ N) (hwin : (2 ^ l + 1) ^ 2 ≤ n - 2 ^ l)
    (hbad : ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R)
    (htail : ((R : ℝ) + (Nat.log 2 N : ℝ)) * log N ≤ (2 : ℝ) ^ l / 4) :
    ∀ x ∈ Set.Icc ((n : ℝ) - 2 ^ l) ((n : ℝ) - 2 ^ l + (2 : ℝ) ^ l / 2),
      ψ (x + (2 : ℝ) ^ l / 2) - ψ x ≤ (2 : ℝ) ^ l / 2 / 2 := by
  intro x hx
  set y := 2 ^ l with hy
  set A := n - y with hA
  have hyR : ((y : ℕ) : ℝ) = (2 : ℝ) ^ l := by simp [hy]
  have hAR : (A : ℝ) = (n : ℝ) - 2 ^ l := by rw [hA, Nat.cast_sub hyn, hyR]
  have hAy : A + y = n := by omega
  have hy1 : 1 ≤ y := Nat.one_le_two_pow
  have hstep := psi_sub_le_sum x ((2 : ℝ) ^ l / 2) A y (by positivity) (by rw [hAR]; exact hx.1)
    (by rw [hAR, hyR]; linarith [hx.2])
  have hsum := sum_vonMangoldt_le A y (by omega)
  rw [hAy] at hsum hstep
  have hpp := card_primePow_le' A y (by rw [hA]; exact hwin)
  rw [hAy] at hpp
  have hK : Nat.log 2 n ≤ Nat.log 2 N := Nat.log_mono_right hnN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : Real.log n ≤ Real.log N :=
    log_le_log (by linarith) (by exact_mod_cast hnN)
  have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg hn1
  have c1 : (((Ioc A n).filter Nat.Prime).card : ℝ) ≤ R := by exact_mod_cast hbad
  have c2 : (((Ioc A n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      (Nat.log 2 N : ℝ) := by
    have : ((Ioc A n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
        Nat.log 2 N := hpp.trans hK
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R + (Nat.log 2 N : ℝ) := by positivity
  calc ψ (x + (2 : ℝ) ^ l / 2) - ψ x ≤ _ := hstep
    _ ≤ _ := hsum
    _ ≤ ((R : ℝ) + (Nat.log 2 N : ℝ)) * log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add c1 c2) hlog0
    _ ≤ ((R : ℝ) + (Nat.log 2 N : ℝ)) * log N :=
        mul_le_mul_of_nonneg_left hlogn hR0
    _ ≤ (2 : ℝ) ^ l / 4 := htail
    _ = (2 : ℝ) ^ l / 2 / 2 := by ring


lemma add_le_of_mod_eq' (a b m : ℕ) (hab : a < b) (h : a % m = b % m) (hm : 0 < m) : a + m ≤ b := by
  have h1 : (b - a) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have h2 : m ∣ b - a := Nat.dvd_of_mod_eq_zero h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

theorem poor_count' (C : ℝ) (k j l R : ℕ) (hl : 1 ≤ l) (hlj : 2 * l + 2 ≤ j)
    (hsel : ∫ x in ((2 : ℝ) ^ j)..2 * (2 : ℝ) ^ j,
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k)
    (htail : ((R : ℝ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ)) *
        log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ l / 4) :
    (((Ioc (2 ^ j + 2 ^ l) (2 ^ (j + 1))).filter
        (fun n => ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R)).card : ℝ) *
        ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
      (2 : ℝ) ^ l * (C * ((2 : ℝ) ^ l / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k) := by
  set S := (Ioc (2 ^ j + 2 ^ l) (2 ^ (j + 1))).filter
    (fun n => ((Ioc (n - 2 ^ l) n).filter Nat.Prime).card ≤ R) with hS
  set h : ℝ := (2 : ℝ) ^ l / 2 with hh
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    simpa using this
  have hh0 : 0 < h := by rw [hh]; linarith
  have hpos : 0 < 2 ^ l := Nat.two_pow_pos l
  -- residue classes
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := range (2 ^ l)) (f := fun n => n % 2 ^ l)
    (fun n _ => by simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hpos)
  have hclass : ∀ ρ ∈ range (2 ^ l), ((S.filter (fun n => n % 2 ^ l = ρ)).card : ℝ) * h * (h / 2) ^ 2 ≤
      C * h * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k := by
    intro ρ _
    apply card_le_of_selberg C ((2 : ℝ) ^ j) h k (by positivity) hh0 hsel
      (S.filter (fun n => n % 2 ^ l = ρ)) (fun n => (n : ℝ) - 2 ^ l)
    · intro n hn x hx
      simp only [hS, mem_filter, mem_Ioc] at hn
      have h1 : ((2 ^ j + 2 ^ l + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1.1.1
      have h2 : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hn.1.1.2
      push_cast at h1 h2
      rw [pow_succ] at h2
      simp only [Set.mem_Icc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    · intro n hn n' hn' hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hn hn'
      simp only [Set.mem_Icc] at hx hx'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := add_le_of_mod_eq' n n' (2 ^ l) hlt (hn.2.trans hn'.2.symm) hpos
        have : (n : ℝ) + 2 ^ l ≤ n' := by exact_mod_cast this
        rw [hh] at hx hx'; linarith [hx.2, hx'.1]
      · have := add_le_of_mod_eq' n' n (2 ^ l) hlt (hn'.2.trans hn.2.symm) hpos
        have : (n' : ℝ) + 2 ^ l ≤ n := by exact_mod_cast this
        rw [hh] at hx hx'; linarith [hx.1, hx'.2]
    · intro n hn
      simp only [hS, mem_filter, mem_Ioc] at hn
      have hyn : 2 ^ l ≤ n := by omega
      have hwin : (2 ^ l + 1) ^ 2 ≤ n - 2 ^ l := by
        have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
        have h2 : (2 ^ l + 1) ^ 2 ≤ (2 ^ (l + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (2 ^ (l + 1)) ^ 2 = 2 ^ (2 * l + 2) := by rw [← pow_mul]; ring_nf
        have h4 : 2 ^ (2 * l + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlj
        omega
      exact poor_psi' n l R (2 ^ (j + 1)) hyn hn.1.1.2 hwin hn.1.2 htail
  have hsum : (S.card : ℝ) * h * (h / 2) ^ 2 =
      ∑ ρ ∈ range (2 ^ l), ((S.filter (fun n => n % 2 ^ l = ρ)).card : ℝ) * h * (h / 2) ^ 2 := by
    rw [hfib]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
  rw [hsum]
  calc _ ≤ ∑ ρ ∈ range (2 ^ l), C * h * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ k :=
        Finset.sum_le_sum hclass
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring

open Classical in
/-- one dyadic block, fixed budget `k` -/
theorem block_bound_k' (C : ℝ) (m j k : ℕ) (hk : 1 ≤ k) (hkj : 2 * k + 2 ≤ j)
    (hsel : ∫ x in ((2 : ℝ) ^ j)..2 * (2 : ℝ) ^ j,
        (ψ (x + (2 : ℝ) ^ k / 2) - ψ x - (2 : ℝ) ^ k / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ k / 2) * (2 : ℝ) ^ j * log ((2 : ℝ) ^ j) ^ m)
    (htail : ((0 : ℕ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ)) *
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
  have hpc := poor_count' C m j k 0 hk hkj hsel htail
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

open Classical in
set_option maxHeartbeats 1000000 in
/-- **Theorem 6.8 from the mean value**: `E_k(X) ≤ C' X (log X)^m 2^{-k}` uniformly in `k`. -/
theorem gaps_of_mv' (m : ℕ) (hm : 2 ≤ m) (hS : SelbergMeanValueK m)
    (hG : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ (1 / 3) * logb 2 n) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (Ek k X : ℝ) ≤ C * X * Real.log X ^ m / 2 ^ k := by
  obtain ⟨C, X0, hC⟩ := hS
  obtain ⟨n₀, hn₀⟩ := hG
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  obtain ⟨j0, hj0⟩ := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop
    X0 |>.exists_forall_of_atTop
  set Cf := 64 * 256 + (n₀ : ℝ) + ((2 : ℝ) ^ j0 + 1) + 7 + 32 * C' with hCf
  refine ⟨Cf, 3, fun X hX k => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL1 := log_ge_one_of X hX
  have hLm : Real.log X ^ 2 ≤ Real.log X ^ m := pow_le_pow_right₀ hL1 hm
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
  by_cases hA : (2 : ℝ) ^ k ≤ 64 * (L2 + 2) ^ 2
  · have h1 : (L2 + 2) ^ 2 ≤ 256 * Real.log X ^ 2 := by
      have : L2 + 2 ≤ 4 * Real.log X := by linarith
      calc (L2 + 2) ^ 2 ≤ (4 * Real.log X) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
        _ = 16 * Real.log X ^ 2 := by ring
        _ ≤ 256 * Real.log X ^ 2 := by nlinarith
    rw [le_div_iff₀ h2k]
    calc (Ek k X : ℝ) * 2 ^ k ≤ X * (64 * (L2 + 2) ^ 2) := mul_le_mul hEX hA h2k.le hX0.le
      _ ≤ X * (64 * (256 * Real.log X ^ m)) := by gcongr; linarith
      _ ≤ Cf * X * Real.log X ^ m := by
          have : 64 * 256 ≤ Cf := by
            rw [hCf]; have := hC'0; have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
            have : (0 : ℝ) < 2 ^ j0 := by positivity
            linarith
          nlinarith [mul_nonneg hX0.le (le_trans zero_le_one hLm1)]
  push Not at hA
  -- case 2: large `k`
  by_cases hB : (1 / 3 : ℝ) * L2 ≤ k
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
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ L2 + 2 by linarith) 2
    norm_num at this; linarith
  have h222k : (2 : ℝ) ^ k * 2 ^ k * 2 ^ k < X := by
    have : (2 : ℝ) ^ k * 2 ^ k * 2 ^ k = 2 ^ ((3 * k : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_add, ← pow_add]; congr 1; ring
    rw [this]
    have hX' : X = (2 : ℝ) ^ L2 := (Real.rpow_logb (by norm_num) (by norm_num) hX0).symm
    rw [hX']
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h22k : (2 : ℝ) ^ k * 2 ^ k ≤ X := by
    have : (2 : ℝ) ^ k * 2 ^ k ≤ 2 ^ k * 2 ^ k * 2 ^ k :=
      le_mul_of_one_le_right (by positivity) h1k
    linarith
  have h2kX : (2 : ℝ) ^ k ≤ X := by nlinarith
  set N := ⌊X⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ X by linarith))
  set J := Nat.log 2 N with hJ
  have h2J : (2 : ℝ) ^ J ≤ X := by
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have : ((2 ^ J : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this; exact this.trans (Nat.floor_le hX0.le)
  have hJL : (J : ℝ) ≤ L2 := by
    rw [hL2, Real.le_logb_iff_rpow_le one_lt_two hX0, Real.rpow_natCast]; exact h2J
  set J1 := max j0 (2 * k + 2) with hJ1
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
    have hkj : 2 * k + 2 ≤ j := le_trans (le_max_right _ _) hj.1
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj.2
    have h2j : (2 : ℝ) ^ j ≤ X := le_trans (pow_le_pow_right₀ (by norm_num) hj.2) h2J
    have hy2 : (2 : ℝ) ≤ 2 ^ k := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk10
      simpa using this
    have hsel := hC ((2 : ℝ) ^ j) ((2 : ℝ) ^ k / 2) (hj0 j hj0') (by linarith) (by
      have : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith)
    have htail : ((0 : ℕ) + (Nat.log 2 (2 ^ (j + 1)) : ℝ)) *
        Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k / 4 := by
      rw [Nat.log_pow (by norm_num)]
      push_cast
      rw [Real.log_pow]
      push_cast
      have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have hj1 : (j : ℝ) + 1 ≤ L2 + 2 := by linarith
      have hsq : ((j : ℝ) + 1) ^ 2 ≤ (L2 + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hj1 2
      calc ((0 : ℝ) + ((j : ℝ) + 1)) * (((j : ℝ) + 1) * Real.log 2)
          ≤ ((j : ℝ) + 1) * (((j : ℝ) + 1) * 1) := by
            rw [zero_add]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (by positivity))
              (by positivity)
        _ = ((j : ℝ) + 1) ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ k / 4 := by nlinarith
    have hb := block_bound_k' C m j k hk10 hkj hsel htail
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
  have hEk : (Ek k X : ℝ) ≤ ((2 : ℝ) ^ j0 + 2 ^ (2 * k + 2) + 1) +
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
      _ ≤ ((2 : ℝ) ^ j0 + 2 ^ (2 * k + 2) + 1) + ((J : ℝ) + 1) * 2 ^ k +
            16 * C' * Real.log X ^ m / 2 ^ k * (2 * X) := by
          gcongr
          · rw [card_range]; push_cast
            have : (2 : ℝ) ^ J1 ≤ 2 ^ j0 + 2 ^ (2 * k + 2) := by
              rcases le_total j0 (2 * k + 2) with h | h
              · rw [hJ1, max_eq_right h]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j0]
              · rw [hJ1, max_eq_left h]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * k + 2)]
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
  have t2 : ((2 : ℝ) ^ (2 * k + 2) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k ≤ 7 * X * Real.log X ^ m := by
    have e : ((2 : ℝ) ^ (2 * k + 2) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k =
        4 * (2 ^ k * 2 ^ k * 2 ^ k) + ((J : ℝ) + 1) * (2 ^ k * 2 ^ k) := by
      rw [show 2 * k + 2 = k + k + 2 by ring, pow_add, pow_add]; ring
    rw [e]
    have hJ1' : (J : ℝ) + 1 ≤ 3 * Real.log X := by linarith
    have hm1 : Real.log X ≤ Real.log X ^ m := by
      calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
        _ ≤ Real.log X ^ m := pow_le_pow_right₀ hL1 (by omega)
    calc 4 * (2 ^ k * 2 ^ k * 2 ^ k) + ((J : ℝ) + 1) * (2 ^ k * 2 ^ k)
        ≤ 4 * X + (3 * Real.log X) * X := by
          have := mul_le_mul hJ1' h22k (by positivity) (by positivity)
          linarith
      _ ≤ 4 * Real.log X * X + 3 * Real.log X * X := by nlinarith
      _ = 7 * Real.log X * X := by ring
      _ ≤ 7 * Real.log X ^ m * X := by gcongr
      _ = _ := by ring
  have t3 : 32 * C' * X * Real.log X ^ m / 2 ^ k * 2 ^ k = 32 * C' * X * Real.log X ^ m := by
    field_simp
  calc (Ek k X : ℝ) * 2 ^ k ≤ (((2 : ℝ) ^ j0 + 2 ^ (2 * k + 2) + 1) +
        ((J : ℝ) + 1) * 2 ^ k + 32 * C' * X * Real.log X ^ m / 2 ^ k) * 2 ^ k :=
        mul_le_mul_of_nonneg_right hEk h2k.le
    _ = ((2 : ℝ) ^ j0 + 1) * 2 ^ k + ((2 : ℝ) ^ (2 * k + 2) + ((J : ℝ) + 1) * 2 ^ k) * 2 ^ k +
        32 * C' * X * Real.log X ^ m / 2 ^ k * 2 ^ k := by ring
    _ ≤ ((2 : ℝ) ^ j0 + 1) * X * Real.log X ^ m + 7 * X * Real.log X ^ m +
        32 * C' * X * Real.log X ^ m := by rw [t3]; linarith
    _ ≤ Cf * X * Real.log X ^ m := by
        have hXL : 0 ≤ X * Real.log X ^ m := by positivity
        have e : Cf * X * Real.log X ^ m = (64 * 256 + (n₀ : ℝ)) * (X * Real.log X ^ m) +
            (((2 : ℝ) ^ j0 + 1) * X * Real.log X ^ m + 7 * X * Real.log X ^ m +
              32 * C' * X * Real.log X ^ m) := by rw [hCf]; ring
        rw [e]
        have : 0 ≤ (64 * 256 + (n₀ : ℝ)) * (X * Real.log X ^ m) := by positivity
        linarith

end

end E4
