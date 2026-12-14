import E4.Selberg

/-!
# Blocks below `n` (proof of Theorem 6.6, block reduction and bad blocks)

For `y = 2^l` and `s < 2^{L'}` the block `B_s = (n - y(s+1), n - ys]`. A prime `p ∈ B_s` has
`n - p = y s + r` with `r < y`, so `wt (n - p) = wt s + wt r`. A block with more primes than
residues `r < y` of weight `> T` contains a prime with `wt (n - p) ≤ wt s + T`; a block with few
primes has small `ψ`-increments (prime powers `p^k`, `k ≥ 2`, in an interval of length `y` number
at most `log₂(n) (√y + 1)`). `core` combines this with Selberg's mean value.
-/

namespace E4

open Real Finset Chebyshev
open ArithmeticFunction hiding log

/-- the primes in the block `(n - y(s+1), n - ys]` -/
def blockPrimes (n y s : ℕ) : Finset ℕ := (Ioc (n - y * (s + 1)) (n - y * s)).filter Nat.Prime

lemma block_sub (n y s p : ℕ) (hfit : y * (s + 1) ≤ n) (hp : p ∈ blockPrimes n y s) :
    n - p = y * s + (n - y * s - p) ∧ n - y * s - p < y := by
  simp only [blockPrimes, mem_filter, mem_Ioc] at hp
  have e : y * (s + 1) = y * s + y := by ring
  rw [e] at hfit hp
  omega

lemma good_witness (n l s T : ℕ) (hfit : 2 ^ l * (s + 1) ≤ n)
    (hcard : ((range (2 ^ l)).filter (fun r => T < wt r)).card < (blockPrimes n (2 ^ l) s).card) :
    ∃ p ∈ blockPrimes n (2 ^ l) s, wt (n - p) ≤ wt s + T := by
  by_contra hcon
  push_neg at hcon
  apply absurd hcard
  push_neg
  apply Finset.card_le_card_of_injOn (fun p => n - 2 ^ l * s - p)
  · intro p hp
    obtain ⟨e1, e2⟩ := block_sub n (2 ^ l) s p hfit hp
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨mem_range.2 e2, ?_⟩
    have h := hcon p hp
    rw [e1, wt_two_pow_mul_add l s _ e2] at h
    omega
  · intro p1 hp1 p2 hp2 heq
    simp only [coe_filter, blockPrimes, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ioc] at hp1 hp2
    simp only at heq
    omega

lemma psi_sub_le_sum (x h : ℝ) (a y : ℕ) (hh : 0 ≤ h) (hx : (a : ℝ) ≤ x)
    (hxh : x + h ≤ (a : ℝ) + y) :
    ψ (x + h) - ψ x ≤ ∑ m ∈ Ioc a (a + y), Λ m := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx
  have h1 : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have h2 : a ≤ ⌊x⌋₊ := Nat.le_floor hx
  have h3 : ⌊x + h⌋₊ ≤ a + y := by
    have := Nat.floor_le_floor hxh
    rwa [show ((a : ℝ) + y) = ((a + y : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
  unfold psi
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) h1, add_sub_cancel_left]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm; simp only [mem_Ioc] at hm ⊢; omega
  · intro m _ _; exact vonMangoldt_nonneg

lemma sum_vonMangoldt_le (a y : ℕ) (hy : 1 ≤ a + y) :
    ∑ m ∈ Ioc a (a + y), Λ m ≤ ((((Ioc a (a + y)).filter Nat.Prime).card : ℝ) +
      ((Ioc a (a + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card) * log ((a + y : ℕ) : ℝ) := by
  have hlog : 0 ≤ log ((a + y : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hy)
  have pt : ∀ m ∈ Ioc a (a + y), Λ m ≤ ((if m.Prime then (1 : ℝ) else 0) +
      (if IsPrimePow m ∧ ¬ m.Prime then (1 : ℝ) else 0)) * log ((a + y : ℕ) : ℝ) := by
    intro m hm
    simp only [mem_Ioc] at hm
    by_cases hpp : IsPrimePow m
    · have hle : Λ m ≤ log ((a + y : ℕ) : ℝ) :=
        vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast hm.2))
      by_cases hp : m.Prime
      · simp only [hp, ite_true, not_true_eq_false, and_false, ite_false, add_zero, one_mul]
        exact hle
      · simp only [hp, ite_false, hpp, not_false_eq_true, and_self, ite_true, zero_add, one_mul]
        exact hle
    · rw [vonMangoldt_eq_zero_iff.2 hpp]; positivity
  calc ∑ m ∈ Ioc a (a + y), Λ m ≤ ∑ m ∈ Ioc a (a + y), ((if m.Prime then (1 : ℝ) else 0) +
      (if IsPrimePow m ∧ ¬ m.Prime then (1 : ℝ) else 0)) * log ((a + y : ℕ) : ℝ) := sum_le_sum pt
    _ = _ := by rw [← sum_mul, sum_add_distrib, sum_boole, sum_boole]

lemma pow_sub_ge (v d k : ℕ) (hv : 1 ≤ v) (hk : 2 ≤ k) : v ^ k + d * d ≤ (v + d) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add]
  have h1 : v ^ j ≤ (v + d) ^ j := Nat.pow_le_pow_left (by omega) j
  have h2 : 1 ≤ v ^ j := Nat.one_le_pow _ _ (by omega)
  have h3 : v ^ 2 + d * d ≤ (v + d) ^ 2 := by nlinarith
  nlinarith

lemma card_kth_powers (a y k : ℕ) (hk : 2 ≤ k) :
    ((Ioc a (a + y)).filter (fun m => ∃ u, u ^ k = m)).card ≤ Nat.sqrt y + 1 := by
  set U := (range (a + y + 1)).filter (fun u => a < u ^ k ∧ u ^ k ≤ a + y) with hUdef
  have hsub : (Ioc a (a + y)).filter (fun m => ∃ u, u ^ k = m) ⊆ U.image (· ^ k) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, u, rfl⟩ := hm
    simp only [mem_image, hUdef, mem_filter, mem_range]
    refine ⟨u, ⟨?_, h1, h2⟩, rfl⟩
    have : u ≤ u ^ k := Nat.le_self_pow (by omega) u
    omega
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rcases U.eq_empty_or_nonempty with h | hne
  · simp [h]
  · have hU : U ⊆ Icc (U.min' hne) (U.max' hne) := fun u hu =>
      mem_Icc.2 ⟨min'_le _ _ hu, le_max' _ _ hu⟩
    have hc : U.card ≤ U.max' hne + 1 - U.min' hne :=
      (card_le_card hU).trans (by simp [Nat.card_Icc])
    have hu0 := min'_mem U hne
    have hu1 := max'_mem U hne
    simp only [hUdef, mem_filter, mem_range] at hu0 hu1
    have hle : U.min' hne ≤ U.max' hne := min'_le _ _ (max'_mem U hne)
    have hv : 1 ≤ U.min' hne := by
      by_contra h0; push_neg at h0
      have : U.min' hne = 0 := by omega
      rw [this, zero_pow (by omega)] at hu0; omega
    set v := U.min' hne
    set w := U.max' hne
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have key := pow_sub_ge v d k hv hk
    rw [← hd] at key
    have hdd : d * d ≤ y := by omega
    have := Nat.le_sqrt.2 hdd
    omega

lemma card_primePow_le (a y : ℕ) :
    ((Ioc a (a + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.log 2 (a + y) * (Nat.sqrt y + 1) := by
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
    _ ≤ ∑ k ∈ Icc 2 K, (Nat.sqrt y + 1) := sum_le_sum (fun k hk => card_kth_powers a y k
        (mem_Icc.1 hk).1)
    _ = (K + 1 - 2) * (Nat.sqrt y + 1) := by rw [sum_const, Nat.card_Icc, smul_eq_mul]
    _ ≤ K * (Nat.sqrt y + 1) := Nat.mul_le_mul_right _ (by omega)

/-- **The block argument** (proof of Theorem 6.6 for one `n`, explicit hypotheses).
If Selberg's inequality holds at `X = n/2`, `h = 2^l/2`, the blocks fit (`2^l 2^{L'} 8 ≤ n`), the
tail and prime-power mass is small (`htail`) and Selberg's bound on poor windows is smaller than
the number `C(L', k0)` of blocks (`hcount`), then some prime `p ∈ (7n/8, n]` has
`wt (n - p) ≤ k0 + T`. -/
theorem core (C : ℝ) (k n l L' k0 T : ℕ) (hl : 1 ≤ l) (hfit : 2 ^ l * 2 ^ L' * 8 ≤ n)
    (hsel : ∫ x in ((n : ℝ) / 2)..2 * ((n : ℝ) / 2),
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k)
    (htail : ((((range (2 ^ l)).filter (fun r => T < wt r)).card : ℝ) +
        (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log n ≤ (2 : ℝ) ^ l / 4)
    (hcount : C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k <
        (L'.choose k0 : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧ wt (n - p) ≤ k0 + T := by
  set y : ℕ := 2 ^ l with hy
  have hy2 : 2 ≤ y := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    simpa using this
  have hyR : ((y : ℕ) : ℝ) = (2 : ℝ) ^ l := by simp [hy]
  set S' := (range (2 ^ L')).filter (fun s => wt s = k0) with hS'
  have hcardS : S'.card = L'.choose k0 := card_wt_eq L' k0
  set R := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hR
  have hfit' : ∀ s ∈ S', y * (s + 1) ≤ n / 8 ∧ y * (s + 1) * 8 ≤ n := by
    intro s hs
    simp only [hS', mem_filter, mem_range] at hs
    have h1 : y * (s + 1) ≤ y * 2 ^ L' := Nat.mul_le_mul_left _ hs.1
    have h2 : y * (s + 1) * 8 ≤ y * 2 ^ L' * 8 := Nat.mul_le_mul_right 8 h1
    have h3 : y * (s + 1) * 8 ≤ n := le_trans h2 hfit
    exact ⟨(Nat.le_div_iff_mul_le (by norm_num)).2 h3, h3⟩
  by_cases hg : ∃ s ∈ S', R < (blockPrimes n y s).card
  · obtain ⟨s, hs, hRs⟩ := hg
    obtain ⟨hf1, hf2⟩ := hfit' s hs
    obtain ⟨p, hp, hwp⟩ := good_witness n l s T
      (le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) hf2 : y * (s + 1) ≤ n) hRs
    have hws : wt s = k0 := by simp only [hS', mem_filter] at hs; exact hs.2
    simp only [blockPrimes, mem_filter, mem_Ioc] at hp
    refine ⟨p, hp.2, ?_, by omega, by omega⟩
    have e : y * (s + 1) = y * s + y := by ring
    have hlt : n - y * (s + 1) < p := hp.1.1
    have hcast : (n : ℝ) - (y * (s + 1) : ℕ) < p := by
      have : ((n - y * (s + 1) : ℕ) : ℝ) < p := by exact_mod_cast hlt
      rwa [Nat.cast_sub (by omega)] at this
    have h8 : ((y * (s + 1) * 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hf2
    push_cast at h8 hcast
    linarith
  · exfalso
    push_neg at hg
    set h : ℝ := (2 : ℝ) ^ l / 2 with hh
    have hh1 : 1 ≤ h := by
      have : (2 : ℝ) ≤ 2 ^ l := by exact_mod_cast hy2
      rw [hh]; linarith
    set a : ℕ → ℝ := fun s => (n : ℝ) - (y : ℝ) * (s + 1) with ha
    have hcount' := card_le_of_selberg C ((n : ℝ) / 2) h k (by positivity) (by linarith) hsel S' a
      ?_ ?_ ?_
    · rw [hcardS] at hcount'; linarith
    · -- windows lie in `[n/2, n]`
      intro s hs x hx
      obtain ⟨_, hf2⟩ := hfit' s hs
      have h8 : ((y * (s + 1) * 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hf2
      push_cast at h8
      simp only [ha, Set.mem_Icc] at hx ⊢
      rw [hyR] at hx h8
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      constructor <;> nlinarith
    · -- disjoint
      intro s _ t _ hst
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxs hxt
      simp only [ha, Set.mem_Icc] at hxs hxt
      rw [hyR] at hxs hxt
      have hy0 : (0 : ℝ) < 2 ^ l := by positivity
      rcases lt_or_gt_of_ne hst with hlt | hlt
      · have : (s : ℝ) + 1 ≤ t := by exact_mod_cast hlt
        nlinarith
      · have : (t : ℝ) + 1 ≤ s := by exact_mod_cast hlt
        nlinarith
    · -- poor windows
      intro s hs x hx
      obtain ⟨hf1, hf2⟩ := hfit' s hs
      have hle : y * (s + 1) ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) hf2
      set A : ℕ := n - y * (s + 1) with hA
      have e : y * (s + 1) = y * s + y := by ring
      have hAy : A + y = n - y * s := by omega
      have hAR : (A : ℝ) = (n : ℝ) - (y : ℝ) * (s + 1) := by
        rw [hA, Nat.cast_sub hle]; push_cast; ring
      simp only [ha, Set.mem_Icc] at hx
      have hstep := psi_sub_le_sum x h A y (by linarith) (by rw [hAR]; exact hx.1)
        (by rw [hAR]; rw [hyR] at hx ⊢; rw [hh] at hx ⊢; linarith [hx.2])
      have hn1 : 1 ≤ A + y := by omega
      have hsum := sum_vonMangoldt_le A y hn1
      have hblock : blockPrimes n y s = (Ioc A (A + y)).filter Nat.Prime := by
        unfold blockPrimes; rw [hAy]
      have hbad := hg s hs
      rw [hblock] at hbad
      have hpp := card_primePow_le A y
      have hK : Nat.log 2 (A + y) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      have hlogn : Real.log ((A + y : ℕ) : ℝ) ≤ Real.log n :=
        log_le_log (by exact_mod_cast (show 0 < A + y by omega))
          (by exact_mod_cast (show A + y ≤ n by omega))
      have hlog0 : 0 ≤ log ((A + y : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hn1)
      have c1 : (((Ioc A (A + y)).filter Nat.Prime).card : ℝ) ≤ R := by exact_mod_cast hbad
      have c2 : (((Ioc A (A + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
          (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1) := by
        have : ((Ioc A (A + y)).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
            Nat.log 2 n * (Nat.sqrt (2 ^ l) + 1) :=
          hpp.trans (Nat.mul_le_mul_right _ hK)
        exact_mod_cast this
      have hR0 : (0 : ℝ) ≤ R + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1) := by positivity
      calc ψ (x + h) - ψ x ≤ _ := hstep
        _ ≤ _ := hsum
        _ ≤ ((R : ℝ) + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log ((A + y : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add c1 c2) hlog0
        _ ≤ ((R : ℝ) + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log n :=
            mul_le_mul_of_nonneg_left hlogn hR0
        _ ≤ (2 : ℝ) ^ l / 4 := htail
        _ = h / 2 := by rw [hh]; ring

end E4
