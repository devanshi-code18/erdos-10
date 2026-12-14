import E7.TailB

/-!
# E7 / Theorem 10.6 `thm:barriers-tail`: the theorem
-/

open Finset BigOperators Filter Topology E7.Korobov E7.Capacity

namespace E7.Tail

lemma small_over_log (c ε : ℝ) (hε : 0 < ε) : ∀ᶠ H : ℕ in atTop, c / Real.logb 2 H ≤ ε := by
  have h : Tendsto (fun H : ℕ => Real.logb 2 (H : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_const_nhds (x := c)).div_atTop h
  filter_upwards [(Metric.tendsto_nhds.mp h2) ε hε] with H hH
  rw [Real.dist_eq, sub_zero] at hH
  exact (le_abs_self _).trans hH.le

lemma small_over_log_mul (c δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, c / Real.logb 2 (δ * H) ≤ ε := by
  have h : Tendsto (fun H : ℕ => Real.logb 2 (δ * (H : ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  have h2 := (tendsto_const_nhds (x := c)).div_atTop h
  filter_upwards [(Metric.tendsto_nhds.mp h2) ε hε] with H hH
  rw [Real.dist_eq, sub_zero] at hH
  exact (le_abs_self _).trans hH.le

/-- the bad set is covered by the classes -/
lemma bad_le (k H W : ℕ) (θ : ℝ) (r : ℕ → ℤ) :
    ((univ.filter (fun t : Fin k → Fin H => ∃ q ∈ W.primeFactors, (H : ℝ) ^ θ ≤ ordT q ∧
        (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)).card : ℝ) ≤
      ∑ q ∈ W.primeFactors.filter (fun q => (H : ℝ) ^ θ ≤ ordT q), (Nq q k H (r q) : ℝ) := by
  have : univ.filter (fun t : Fin k → Fin H => ∃ q ∈ W.primeFactors, (H : ℝ) ^ θ ≤ ordT q ∧
        (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q) ⊆
      (W.primeFactors.filter (fun q => (H : ℝ) ^ θ ≤ ordT q)).biUnion
        (fun q => univ.filter (fun t : Fin k → Fin H => (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨q, hq, hd, hdiv⟩ := ht
    rw [mem_biUnion]
    exact ⟨q, mem_filter.mpr ⟨hq, hd⟩, mem_filter.mpr ⟨mem_univ _, hdiv⟩⟩
  have h := (card_le_card this).trans card_biUnion_le
  unfold Nq
  exact_mod_cast h

/-- the per-prime bound in the middle range `H^θ ≤ d < H` -/
lemma Nq_mid (hSV : ShparlinskiL3) (q k H : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hk : 3 ≤ k)
    (θ : ℝ) (hH : 1 ≤ (H : ℝ) ^ θ) (hd1 : (H : ℝ) ^ θ ≤ ordT q) (hd2 : ordT q < H) (r : ℤ) (δ : ℝ) :
    (Nq q k H r : ℝ) ≤ (if (ordT q : ℝ) ≤ δ * H then (1 + δ) ^ k * (H : ℝ) ^ k / q else 2 ^ k * (H : ℝ) ^ k / q) +
      2 ^ k * (H : ℝ) ^ k * (73 * (((H : ℝ) ^ θ) ^ (1 / 3 : ℝ)) ^ (-4 : ℤ)) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.out.pos
  have hd2r : (ordT q : ℝ) ≤ H := by exact_mod_cast hd2.le
  have hd0 : (0:ℝ) ≤ ordT q := Nat.cast_nonneg _
  have h1 := Nq_le q k H hq2 hk r
  have h2 := capacity_d hSV hq2 (q := q)
  have h3 := kappa_le q _ hH hd1
  have hM0 : 0 ≤ M q 3 := (le_trans (by unfold conv; positivity) (conv_le_M q 3 0))
  have hHd : ((H : ℝ) + ordT q) ^ k ≤ (2 * H) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  set κ := (8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 + 1) / (ordT q : ℝ) ^ 2
  have hκ0 : 0 ≤ κ := by positivity
  calc (Nq q k H r : ℝ) ≤ ((H : ℝ) + ordT q) ^ k * M q 3 := h1
    _ ≤ ((H : ℝ) + ordT q) ^ k * (1 / q + κ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((H : ℝ) + ordT q) ^ k / q + ((H : ℝ) + ordT q) ^ k * κ := by ring
    _ ≤ _ := by
        apply add_le_add
        · split_ifs with hδ
          · apply div_le_div_of_nonneg_right _ hqr.le
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by linarith) k
          · apply div_le_div_of_nonneg_right _ hqr.le
            rw [← mul_pow]; exact hHd
        · rw [← mul_pow]
          exact mul_le_mul hHd h3 hκ0 (by positivity)

lemma w_bound (H : ℕ) (θ : ℝ) (hθ : 3 / 4 ≤ θ) (hH : 1 ≤ (H : ℝ)) :
    (H : ℝ) * ((((H : ℝ) ^ θ) ^ (1 / 3 : ℝ)) ^ (-4 : ℤ)) ≤ 1 := by
  have hH0 : (0:ℝ) ≤ H := by linarith
  have e : (((H : ℝ) ^ θ) ^ (1 / 3 : ℝ)) ^ (4 : ℤ) = (H : ℝ) ^ (θ * (1 / 3) * 4) := by
    rw [← Real.rpow_mul hH0, zpow_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hH0]; norm_num
  have hge : (H : ℝ) ≤ (H : ℝ) ^ (θ * (1 / 3) * 4) := by
    calc (H : ℝ) = (H : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hpos : 0 < (((H : ℝ) ^ θ) ^ (1 / 3 : ℝ)) ^ (4 : ℤ) := by rw [e]; positivity
  rw [zpow_neg, ← div_eq_mul_inv, div_le_one hpos, e]
  exact hge

set_option maxHeartbeats 1000000 in
/-- **Theorem 10.6** (modulo `Mertens2` and `ShparlinskiL3`), for every `k ≥ 3` -/
theorem tail_cover (hM : Mertens2) (hSV : ShparlinskiL3) (k : ℕ) (hk : 3 ≤ k) (C θ : ℝ) (hC : 0 < C)
    (hθ : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H → ∀ r : ℕ → ℤ,
      ((univ.filter (fun t : Fin k → Fin H => ∃ q ∈ W.primeFactors, (H : ℝ) ^ θ ≤ ordT q ∧
          (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)).card : ℝ) ≤ (Real.log (1 / θ) + ε) * (H : ℝ) ^ k := by
  have hθ0 : 0 < θ := by linarith
  set L := Real.log (1 / θ)
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  -- choose δ
  have hcont : Continuous (fun δ : ℝ => (1 + δ) ^ k * (L + ε / 4)) := by fun_prop
  obtain ⟨η, hη, hηb⟩ := Metric.continuous_iff.mp hcont 0 (ε / 4) (by positivity)
  set δ := min (η / 2) 1
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδk : (1 + δ) ^ k * (L + ε / 4) ≤ L + ε / 2 := by
    have := hηb δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [Real.dist_eq] at this
    simp only [add_zero, one_pow, one_mul] at this
    have := (abs_lt.mp this).2; linarith
  have h1δ : (1 + δ) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  set N₀ := ⌈1 / δ⌉₊
  have hN₀ : 1 ≤ N₀ := Nat.ceil_pos.mpr (by positivity)
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  filter_upwards [mertens_interval hM θ hθ0 hθ1 (ε / 4) (by positivity),
    mertens_ratio hM δ hδ0 hδ1 N₀ hN₀ (ε / (8 * 2 ^ k)) (by positivity),
    small_over_log C (ε / 16) (by positivity),
    small_over_log (2 ^ k * 73 * C / θ) (ε / 16) (by positivity),
    small_over_log (2 ^ k * C / θ) (ε / 16) (by positivity),
    small_over_log_mul (2 ^ k * C / N₀) δ (ε / 16) hδ0 (by positivity),
    eventually_ge_atTop (⌈4 / δ⌉₊ + 4)] with H hS1 hS2 hc3 hc4 hc5 hc6 hH
  intro W hW _ hWC r
  have hH4 : (4:ℝ) ≤ H := by exact_mod_cast (show 4 ≤ H by omega)
  have hHr : (0:ℝ) < H := by linarith
  have hδH : 4 ≤ δ * H := by
    have h1 : 4 / δ ≤ (H : ℝ) := by
      have := Nat.le_ceil (4 / δ)
      have h2 : ((⌈4 / δ⌉₊ + 4 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH
      push_cast at h2; linarith
    rw [div_le_iff₀ hδ0] at h1; linarith
  have hHθ2 : 2 ≤ (H : ℝ) ^ θ := by
    have h1 : (H : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (2 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hHr.le]; linarith
    linarith
  have hlogH : 0 < Real.logb 2 (H : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hlogδH : 0 < Real.logb 2 (δ * H) := Real.logb_pos (by norm_num) (by linarith)
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hpq : ∀ q ∈ W.primeFactors, q.Prime ∧ q ≠ 2 := by
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    refine ⟨h.1, ?_⟩; rintro rfl
    exact (Nat.not_even_iff_odd.mpr hW) (even_iff_two_dvd.mpr h.2.1)
  refine (bad_le k H W θ r).trans ?_
  set Q := W.primeFactors.filter (fun q => (H : ℝ) ^ θ ≤ ordT q)
  rw [← sum_filter_add_sum_filter_not Q (fun q => H ≤ ordT q)]
  set Q₁ := Q.filter (fun q => H ≤ ordT q)
  set Q₂ := Q.filter (fun q => ¬ H ≤ ordT q)
  -- (A1) large orders
  have hA1 : ∑ q ∈ Q₁, (Nq q k H (r q) : ℝ) ≤ (H : ℝ) ^ k * (ε / 16) := by
    have h1 : ∀ q ∈ Q₁, (Nq q k H (r q) : ℝ) ≤ (H : ℝ) ^ (k - 1) := by
      intro q hq
      have hqW := (mem_filter.mp (mem_filter.mp hq).1).1
      haveI : Fact q.Prime := ⟨(hpq q hqW).1⟩
      exact_mod_cast Nq_le_large q k H (hpq q hqW).2 (by omega) (mem_filter.mp hq).2 (r q)
    have hsub : Q₁ ⊆ W.primeFactors.filter (fun q : ℕ => (H : ℝ) < (q : ℝ)) := by
      intro q hq
      have hqW := (mem_filter.mp (mem_filter.mp hq).1).1
      haveI : Fact q.Prime := ⟨(hpq q hqW).1⟩
      have := prime_gt_ord q (hpq q hqW).2
      have h2 := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨hqW, by exact_mod_cast (show H < q by omega)⟩
    have hcard : (Q₁.card : ℝ) * Real.logb 2 H ≤ C * H := by
      have := card_large_le W H hW0 (by linarith)
      have h3 : (Q₁.card : ℝ) ≤ ((W.primeFactors.filter (fun q : ℕ => (H : ℝ) < (q : ℝ))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      nlinarith
    have hHk : (H : ℝ) ^ (k - 1) * H = (H : ℝ) ^ k := by rw [← pow_succ]; congr 1; omega
    calc ∑ q ∈ Q₁, (Nq q k H (r q) : ℝ) ≤ ∑ _q ∈ Q₁, (H : ℝ) ^ (k - 1) := sum_le_sum h1
      _ = Q₁.card * (H : ℝ) ^ (k - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C * H / Real.logb 2 H) * (H : ℝ) ^ (k - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [le_div_iff₀ hlogH]; exact hcard
      _ = (H : ℝ) ^ k * (C / Real.logb 2 H) := by rw [← hHk]; field_simp
      _ ≤ (H : ℝ) ^ k * (ε / 16) := mul_le_mul_of_nonneg_left hc3 (by positivity)
  -- (A2) the middle range
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (((H : ℝ) ^ θ) ^ (1 / 3 : ℝ)) ^ (-4 : ℤ) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hwH := w_bound H θ hθ (by linarith)
  rw [← hw] at hwH
  have hmid : ∀ q ∈ Q₂, (Nq q k H (r q) : ℝ) ≤ (1 + δ) ^ k * (H : ℝ) ^ k / q +
      2 ^ k * (H : ℝ) ^ k * (if δ * H < q then (1 : ℝ) / q else 0) + 2 ^ k * (H : ℝ) ^ k * (73 * w) := by
    intro q hq
    have hqW := (mem_filter.mp (mem_filter.mp hq).1).1
    haveI : Fact q.Prime := ⟨(hpq q hqW).1⟩
    have hd1 := (mem_filter.mp (mem_filter.mp hq).1).2
    have hd2 : ordT q < H := by have := (mem_filter.mp hq).2; omega
    have h := Nq_mid hSV q k H (hpq q hqW).2 hk θ (by linarith) hd1 hd2 (r q) δ
    rw [← hw] at h
    have hqr : (0:ℝ) < q := by exact_mod_cast (hpq q hqW).1.pos
    have hgt := prime_gt_ord q (hpq q hqW).2
    refine h.trans ?_
    suffices hs : (if (ordT q : ℝ) ≤ δ * H then (1 + δ) ^ k * (H : ℝ) ^ k / q else 2 ^ k * (H : ℝ) ^ k / q) ≤
        (1 + δ) ^ k * (H : ℝ) ^ k / q + 2 ^ k * (H : ℝ) ^ k * (if δ * H < q then (1 : ℝ) / q else 0) by
      linarith
    split_ifs with ha hb hb
    · have : 0 ≤ 2 ^ k * (H : ℝ) ^ k * (1 / q) := by positivity
      linarith
    · simp
    · have : 0 ≤ (1 + δ) ^ k * (H : ℝ) ^ k / q := by positivity
      rw [mul_one_div]; linarith
    · exfalso
      apply hb
      have : (ordT q : ℝ) < q := by exact_mod_cast hgt
      push_neg at ha
      linarith
  have hcard2 : (Q₂.card : ℝ) * (θ * Real.logb 2 H) ≤ C * H := by
    have hsub : Q₂ ⊆ W.primeFactors.filter (fun q : ℕ => (H : ℝ) ^ θ < (q : ℝ)) := by
      intro q hq
      have hqW := (mem_filter.mp (mem_filter.mp hq).1).1
      haveI : Fact q.Prime := ⟨(hpq q hqW).1⟩
      have hgt := prime_gt_ord q (hpq q hqW).2
      have hd1 := (mem_filter.mp (mem_filter.mp hq).1).2
      exact mem_filter.mpr ⟨hqW, lt_of_le_of_lt hd1 (by exact_mod_cast hgt)⟩
    have := card_large_le W _ hW0 (by linarith : (1:ℝ) < (H : ℝ) ^ θ)
    rw [Real.logb_rpow_eq_mul_logb_of_pos hHr] at this
    have h3 : (Q₂.card : ℝ) ≤ ((W.primeFactors.filter (fun q : ℕ => (H : ℝ) ^ θ < (q : ℝ))).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have : 0 ≤ θ * Real.logb 2 H := by positivity
    nlinarith
  have hQ2le : (Q₂.card : ℝ) ≤ C * H / (θ * Real.logb 2 H) := by
    rw [le_div_iff₀ (by positivity)]; exact hcard2
  -- the reciprocal sums
  have hrec1 : ∑ q ∈ Q₂, (1 : ℝ) / q ≤ L + ε / 4 + C / (θ * Real.logb 2 H) := by
    have h := recip_le Q₂ ⌊(H : ℝ) ^ θ⌋₊ H (fun q hq => by
      have hqW := (mem_filter.mp (mem_filter.mp hq).1).1
      haveI : Fact q.Prime := ⟨(hpq q hqW).1⟩
      have hgt := prime_gt_ord q (hpq q hqW).2
      have hd1 := (mem_filter.mp (mem_filter.mp hq).1).2
      refine ⟨(hpq q hqW).1, ?_⟩
      have h1 : (⌊(H : ℝ) ^ θ⌋₊ : ℝ) < q :=
        lt_of_le_of_lt (Nat.floor_le (by positivity)) (lt_of_le_of_lt hd1 (by exact_mod_cast hgt))
      exact_mod_cast h1) (by omega)
    have h2 : (Q₂.card : ℝ) / H ≤ C / (θ * Real.logb 2 H) := by
      rw [div_le_div_iff₀ hHr (by positivity)]; nlinarith
    unfold SP at hS1
    linarith
  have hrec2 : ∑ q ∈ W.primeFactors.filter (fun q : ℕ => δ * H < q), (1 : ℝ) / q ≤
      ε / (8 * 2 ^ k) + C / (N₀ * Real.logb 2 (δ * H)) := by
    set S := W.primeFactors.filter (fun q : ℕ => δ * H < q)
    have h := recip_le S ⌊δ * H⌋₊ (N₀ * H) (fun q hq => by
      refine ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1, ?_⟩
      have h1 : (⌊δ * H⌋₊ : ℝ) < q := lt_of_le_of_lt (Nat.floor_le (by positivity)) (mem_filter.mp hq).2
      exact_mod_cast h1) (Nat.mul_pos (by omega) (by omega))
    have hcS : (S.card : ℝ) * Real.logb 2 (δ * H) ≤ C * H :=
      (card_large_le W _ hW0 (by linarith)).trans hWC
    have hN0r : (1:ℝ) ≤ N₀ := by exact_mod_cast hN₀
    have h2 : (S.card : ℝ) / ((N₀ * H : ℕ) : ℝ) ≤ C / (N₀ * Real.logb 2 (δ * H)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    unfold SP at hS2
    linarith
  -- assemble
  have hA2 : ∑ q ∈ Q₂, (Nq q k H (r q) : ℝ) ≤ (H : ℝ) ^ k * ((1 + δ) ^ k * (L + ε / 4 + C / (θ * Real.logb 2 H)) +
      2 ^ k * (ε / (8 * 2 ^ k) + C / (N₀ * Real.logb 2 (δ * H))) + ε / 16) := by
    refine (sum_le_sum hmid).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    have e1 : ∑ q ∈ Q₂, (1 + δ) ^ k * (H : ℝ) ^ k / q = (1 + δ) ^ k * (H : ℝ) ^ k * ∑ q ∈ Q₂, (1 : ℝ) / q := by
      rw [mul_sum]; apply sum_congr rfl; intro q _; ring
    have e2 : ∑ q ∈ Q₂, 2 ^ k * (H : ℝ) ^ k * (if δ * H < q then (1 : ℝ) / q else 0) ≤
        2 ^ k * (H : ℝ) ^ k * ∑ q ∈ W.primeFactors.filter (fun q : ℕ => δ * H < q), (1 : ℝ) / q := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        rw [mem_filter] at hq ⊢
        exact ⟨(mem_filter.mp (mem_filter.mp hq.1).1).1, hq.2⟩
      · intro _ _ _; positivity
    rw [e1]
    have h3 : (Q₂.card : ℝ) * (2 ^ k * (H : ℝ) ^ k * (73 * w)) ≤ (H : ℝ) ^ k * (ε / 16) := by
      have : (Q₂.card : ℝ) * (2 ^ k * (H : ℝ) ^ k * (73 * w)) ≤
          (C * H / (θ * Real.logb 2 H)) * (2 ^ k * (H : ℝ) ^ k * (73 * w)) :=
        mul_le_mul_of_nonneg_right hQ2le (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hw0))
      have e : (C * H / (θ * Real.logb 2 H)) * (2 ^ k * (H : ℝ) ^ k * (73 * w)) =
          (H : ℝ) ^ k * (2 ^ k * 73 * C / θ / Real.logb 2 H) * (H * w) := by
        field_simp
      rw [e] at this
      have h4 : (H : ℝ) ^ k * (2 ^ k * 73 * C / θ / Real.logb 2 H) * (H * w) ≤
          (H : ℝ) ^ k * (2 ^ k * 73 * C / θ / Real.logb 2 H) * 1 :=
        mul_le_mul_of_nonneg_left hwH (by positivity)
      have h5 : (H : ℝ) ^ k * (2 ^ k * 73 * C / θ / Real.logb 2 H) ≤ (H : ℝ) ^ k * (ε / 16) :=
        mul_le_mul_of_nonneg_left hc4 (by positivity)
      linarith
    have h6 := mul_le_mul_of_nonneg_left hrec1 (show 0 ≤ (1 + δ) ^ k * (H : ℝ) ^ k by positivity)
    have h7 := mul_le_mul_of_nonneg_left hrec2 (show 0 ≤ 2 ^ k * (H : ℝ) ^ k by positivity)
    linarith only [h6, h7, e2, h3]
  -- final arithmetic
  have hfin1 : (1 + δ) ^ k * (C / (θ * Real.logb 2 H)) ≤ ε / 16 := by
    have : (1 + δ) ^ k * (C / (θ * Real.logb 2 H)) ≤ 2 ^ k * (C / (θ * Real.logb 2 H)) :=
      mul_le_mul_of_nonneg_right h1δ (by positivity)
    have e : 2 ^ k * (C / (θ * Real.logb 2 H)) = 2 ^ k * C / θ / Real.logb 2 H := by field_simp
    linarith
  have hfin2 : 2 ^ k * (C / (N₀ * Real.logb 2 (δ * H))) ≤ ε / 16 := by
    have e : 2 ^ k * (C / (N₀ * Real.logb 2 (δ * H))) = 2 ^ k * C / N₀ / Real.logb 2 (δ * H) := by field_simp
    linarith
  have hfin3 : 2 ^ k * (ε / (8 * 2 ^ k)) = ε / 8 := by field_simp
  have hbracket : (1 + δ) ^ k * (L + ε / 4 + C / (θ * Real.logb 2 H)) +
      2 ^ k * (ε / (8 * 2 ^ k) + C / (N₀ * Real.logb 2 (δ * H))) + ε / 16 ≤ L + ε - ε / 16 := by
    have e : (1 + δ) ^ k * (L + ε / 4 + C / (θ * Real.logb 2 H)) =
        (1 + δ) ^ k * (L + ε / 4) + (1 + δ) ^ k * (C / (θ * Real.logb 2 H)) := by ring
    rw [e, mul_add ((2:ℝ) ^ k), hfin3]
    linarith
  have hHk0 : (0:ℝ) ≤ (H : ℝ) ^ k := by positivity
  have := mul_le_mul_of_nonneg_left hbracket hHk0
  nlinarith

/-- `2^{a + Λm} ≡ 2^a (mod q)` when `ord_q(2) ∣ Λ` -/
lemma pow_shift_dvd (q Λ a m : ℕ) (hd : ordT q ∣ Λ) (ρ : ℤ) :
    (q : ℤ) ∣ (2 : ℤ) ^ (a + Λ * m) - ρ ↔ (q : ℤ) ∣ (2 : ℤ) ^ a - ρ := by
  have h1 : (2 : ZMod q) ^ Λ = 1 := by
    obtain ⟨c, rfl⟩ := hd; rw [pow_mul, two_pow_ordT, one_pow]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_add, pow_mul, h1, one_pow, mul_one]

/-- **Corollary 10.7** (deduction; the survivor share `u_Λ` is a hypothesis): heads with orders
dividing `Λ` plus any primes of order `≥ H^θ`, `log(1/θ) < u_Λ`, `θ ≥ 3/4`, cannot cover `[0,H)³`. -/
theorem heads_tail (hM : Mertens2) (hSV : ShparlinskiL3) (Λ : ℕ) (hΛ : 0 < Λ) (head : Finset ℕ)
    (hhead : ∀ q ∈ head, ordT q ∣ Λ) (u : ℝ)
    (hu : ∀ ρ : ℕ → ℤ, u * (Λ : ℝ) ^ 3 ≤ ((univ.filter (fun a : Fin 3 → Fin Λ =>
      ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card : ℝ))
    (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < u) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ head ∨ (H : ℝ) ^ θ ≤ ordT q) → ∀ r : ℕ → ℤ,
      ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q := by
  set L := Real.log (1 / θ)
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  set ε := (u - L) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hu0 : 0 < u := by linarith
  -- (1 − Λ/H)³ → 1
  have hlim : Tendsto (fun H : ℕ => u * (1 - (Λ : ℝ) / H) ^ 3) atTop (𝓝 (u * (1 - 0) ^ 3)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow 3
      |>.const_mul u
  rw [sub_zero, one_pow, mul_one] at hlim
  filter_upwards [tail_cover hM hSV 3 le_rfl C θ hC hθ hθ1 ε hε,
    (Metric.tendsto_nhds.mp hlim) ε hε, eventually_ge_atTop (Λ + 1)] with H hT hl hH
  intro W hW hWsq hWC hWq r
  have hHr : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  -- the tail-covered set
  set T := univ.filter (fun t : Fin 3 → Fin H => ∃ q ∈ W.primeFactors, (H : ℝ) ^ θ ≤ ordT q ∧
    (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)
  have hTc := hT W hW hWsq hWC r
  -- the head-uncovered set
  set U := univ.filter (fun t : Fin 3 → Fin H => ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)
  set A := univ.filter (fun a : Fin 3 → Fin Λ => ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - r q)
  set m := H / Λ
  have hmΛ : Λ * m ≤ H := Nat.mul_div_le H Λ
  have hUc : (A.card : ℝ) * (m : ℝ) ^ 3 ≤ U.card := by
    have : A.card * m ^ 3 ≤ U.card := by
      have hcard : (A ×ˢ (univ : Finset (Fin 3 → Fin m))).card = A.card * m ^ 3 := by
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [← hcard]
      apply card_le_card_of_injOn (fun x i => (⟨(x.1 i : ℕ) + Λ * (x.2 i : ℕ), by
        have h1 := (x.1 i).isLt; have h2 := (x.2 i).isLt
        have : Λ * (x.2 i : ℕ) + Λ ≤ Λ * m := by nlinarith
        omega⟩ : Fin H))
      · intro x hx
        rw [mem_coe, mem_product] at hx
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, fun q hq => ?_⟩
        have hA := (mem_filter.mp hx.1).2 q hq
        intro hdiv; apply hA
        have hsum : ∀ ρ : ℤ, (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ ((x.1 i : ℕ) + Λ * (x.2 i : ℕ))) - ρ ↔
            (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (x.1 i : ℕ)) - ρ := by
          intro ρ
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h1 : (2 : ZMod q) ^ Λ = 1 := by
            obtain ⟨c, hc⟩ := hhead q hq; rw [hc, pow_mul, two_pow_ordT, one_pow]
          simp_rw [pow_add, pow_mul, h1, one_pow, mul_one]
        exact (hsum (r q)).mp hdiv
      · intro x _ y _ hxy
        have hi : ∀ i, (x.1 i : ℕ) + Λ * (x.2 i : ℕ) = (y.1 i : ℕ) + Λ * (y.2 i : ℕ) := fun i => by
          have := congrFun hxy i; simp only [Fin.mk.injEq] at this; exact this
        have h1 : ∀ i, (x.1 i : ℕ) = y.1 i := fun i => by
          have := congrArg (· % Λ) (hi i)
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.1 i).isLt,
            Nat.mod_eq_of_lt (y.1 i).isLt] at this
        have h2 : ∀ i, (x.2 i : ℕ) = y.2 i := fun i => by
          have := hi i; rw [h1 i] at this
          exact Nat.eq_of_mul_eq_mul_left hΛ (by omega)
        exact Prod.ext (funext fun i => Fin.ext (h1 i)) (funext fun i => Fin.ext (h2 i))
    exact_mod_cast this
  have hA := hu r
  -- (Λ m)³ ≥ (H − Λ)³
  have hm : (H : ℝ) - Λ ≤ Λ * m := by
    have : H < Λ * (m + 1) := by
      have := Nat.lt_mul_div_succ H hΛ; simp only [m]; linarith [Nat.mul_comm Λ (H / Λ + 1)]
    have : (H : ℝ) < Λ * (m + 1) := by exact_mod_cast this
    linarith
  have hHΛ : (0:ℝ) ≤ (H : ℝ) - Λ := by
    have : (Λ : ℝ) + 1 ≤ H := by exact_mod_cast hH
    linarith
  have hUlow : u * ((H : ℝ) - Λ) ^ 3 ≤ U.card := by
    calc u * ((H : ℝ) - Λ) ^ 3 ≤ u * ((Λ : ℝ) * m) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHΛ hm 3) hu0.le
      _ = u * (Λ : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
      _ ≤ (A.card : ℝ) * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ U.card := hUc
  -- U is larger than T
  have hlt : (T.card : ℝ) < U.card := by
    rw [Real.dist_eq, abs_lt] at hl
    have e : u * ((H : ℝ) - Λ) ^ 3 = u * (1 - (Λ : ℝ) / H) ^ 3 * (H : ℝ) ^ 3 := by
      field_simp
    have hH3 : (0:ℝ) < (H : ℝ) ^ 3 := by positivity
    have : (L + ε) * (H : ℝ) ^ 3 < u * (1 - (Λ : ℝ) / H) ^ 3 * (H : ℝ) ^ 3 := by
      apply mul_lt_mul_of_pos_right _ hH3
      simp only [ε] at hl ⊢; linarith
    linarith
  obtain ⟨t, htU, htT⟩ : ∃ t ∈ U, t ∉ T := by
    by_contra hcon; push_neg at hcon
    have := card_le_card (fun t ht => hcon t ht)
    have : (U.card : ℝ) ≤ T.card := by exact_mod_cast this
    linarith
  refine ⟨t, fun q hq hdiv => ?_⟩
  rcases hWq q hq with hh | hord
  · exact (mem_filter.mp htU).2 q hh hdiv
  · exact htT (mem_filter.mpr ⟨mem_univ _, q, hq, hord, hdiv⟩)

end E7.Tail
