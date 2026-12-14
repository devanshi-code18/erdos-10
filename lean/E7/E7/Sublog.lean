import E7.SparseDeletion

/-!
# E7 / Prop 10.41 (`prop:barriers-sublog`): deletion against any sublogarithmic budget

Paper v23, Proposition 10.41: for every `b(n) = o(log n)` there is a subset of the primes with
`X^{o(1)}` deletions up to `X` for which infinitely many `n` have no `p` with `wt(n − p) ≤ b(n)`;
and for every fixed `τ > 0`, `O(X^τ)` deletions destroy every sublogarithmic budget at once.

Proof (paper): anchors `n_i = 2^{M_i} − 1`, `M_i = 2^i`; delete the primes `p ≤ n_i` with
`wt(n_i − p) ≤ K_i`; `K_i ≥ b(n_i)`, `K_i = o(M_i)` for the first claim, `K_i = ⌊ηM_i⌋` with
`H₂(η)/(1−η) < τ` for the second. Each deleted prime is `≥ 2^{M_i−K_i} − 1`, and block `i`
deletes at most `2^{M_i H₂(K_i/M_i)}` primes (`block_card_le_exp`; we write
`exp(M·binEntropy(K/M)) = 2^{M·H₂(K/M)}`, `binEntropy` being the natural-log entropy).

Lean: `sublog_one` (first claim) and `sublog_all` (second claim). Tier T1, kernel.
-/

open Finset BigOperators Filter Real

namespace E7.Sublog

open E7.Weight

/-- **entropy bound**: `Σ_{r≤K} C(M,r) ≤ exp(M·binEntropy(K/M)) = 2^{M H₂(K/M)}` for `2K ≤ M` -/
theorem sum_choose_le_exp (M K : ℕ) (hKM : 2 * K ≤ M) :
    (∑ r ∈ range (K + 1), (M.choose r : ℝ)) ≤ Real.exp (M * Real.binEntropy ((K:ℝ) / M)) := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK
  · subst hK0
    simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      zero_div, Real.binEntropy_zero, mul_zero, Real.exp_zero, le_refl]
  set a : ℝ := (K : ℝ) with ha_def
  set m : ℝ := (M : ℝ) with hm_def
  have ha : 0 < a := by rw [ha_def]; exact_mod_cast hK
  have hma : a ≤ m - a := by
    have : (2 * K : ℝ) ≤ M := by exact_mod_cast hKM
    rw [ha_def, hm_def]; linarith
  have hma0 : 0 < m - a := by linarith
  have hm0 : 0 < m := by linarith
  set lam : ℝ := a / (m - a)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [div_le_one hma0]; exact hma
  have h1 : (∑ r ∈ range (K + 1), (M.choose r : ℝ)) * lam ^ K ≤ (1 + lam) ^ M := by
    calc (∑ r ∈ range (K + 1), (M.choose r : ℝ)) * lam ^ K
        = ∑ r ∈ range (K + 1), (M.choose r : ℝ) * lam ^ K := Finset.sum_mul _ _ _
      _ ≤ ∑ r ∈ range (K + 1), (M.choose r : ℝ) * lam ^ r := by
          apply Finset.sum_le_sum
          intro r hr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hlam0.le hlam1 (Nat.le_of_lt_succ (mem_range.mp hr))
      _ ≤ ∑ r ∈ range (M + 1), (M.choose r : ℝ) * lam ^ r := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact range_subset_range.mpr (by omega)
          · intro r _ _; positivity
      _ = (1 + lam) ^ M := by
          rw [show (1 + lam) = lam + 1 from add_comm _ _, add_pow]
          apply Finset.sum_congr rfl
          intro r _
          simp [mul_comm]
  have e1 : 1 + lam = m / (m - a) := by
    simp only [lam]; field_simp; ring
  have e2 : 1 - a / m = (m - a) / m := by field_simp
  have hlog : Real.log ((1 + lam) ^ M / lam ^ K) = m * Real.binEntropy (a / m) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, e1]
    unfold Real.binEntropy
    rw [e2]
    simp only [lam]
    rw [Real.log_inv, Real.log_inv]
    rw [Real.log_div hm0.ne' hma0.ne', Real.log_div ha.ne' hma0.ne', Real.log_div ha.ne' hm0.ne',
      Real.log_div hma0.ne' hm0.ne']
    have hM' : (M:ℝ) ≠ 0 := by rw [← hm_def]; exact hm0.ne'
    simp only [ha_def, hm_def]
    field_simp
    ring
  have h2 : (1 + lam) ^ M / lam ^ K = Real.exp (m * Real.binEntropy (a / m)) := by
    rw [← hlog, Real.exp_log (by positivity)]
  calc (∑ r ∈ range (K + 1), (M.choose r : ℝ)) ≤ (1 + lam) ^ M / lam ^ K := by
        rw [le_div_iff₀ (by positivity)]; exact h1
    _ = _ := by rw [h2]

/-! ### deletion blocks -/

/-- block `(M, K)`: the primes `2^M − 1 − s` with `s < 2^M`, `wt s ≤ K` -/
def block (M K : ℕ) : Finset ℕ :=
  (((range (2 ^ M)).filter (fun s => wt s ≤ K)).image (fun s => 2 ^ M - 1 - s)).filter Nat.Prime

theorem block_card (M K : ℕ) : (block M K).card ≤ ∑ r ∈ range (K + 1), M.choose r := by
  unfold block
  calc _ ≤ (((range (2 ^ M)).filter (fun s => wt s ≤ K)).image (fun s => 2 ^ M - 1 - s)).card :=
        card_filter_le _ _
    _ ≤ ((range (2 ^ M)).filter (fun s => wt s ≤ K)).card := card_image_le
    _ = _ := card_low_weight _ _

theorem block_card_le_exp (M K : ℕ) (hKM : 2 * K ≤ M) :
    ((block M K).card : ℝ) ≤ Real.exp (M * Real.binEntropy ((K:ℝ) / M)) := by
  calc ((block M K).card : ℝ) ≤ ((∑ r ∈ range (K + 1), M.choose r : ℕ) : ℝ) := by
        exact_mod_cast block_card M K
    _ = ∑ r ∈ range (K + 1), (M.choose r : ℝ) := by push_cast; rfl
    _ ≤ _ := sum_choose_le_exp M K hKM

/-- each prime of block `(M, K)` is at least `2^{M−K} − 1` -/
theorem block_ge {M K p : ℕ} (hp : p ∈ block M K) : 2 ^ (M - K) ≤ p + 1 := by
  unfold block at hp
  simp only [mem_filter, mem_image, mem_range] at hp
  obtain ⟨⟨s, ⟨hs, hw⟩, rfl⟩, -⟩ := hp
  obtain ⟨-, hc⟩ := wt_compl M s hs
  have h := two_pow_wt_le (2 ^ M - 1 - s)
  rw [hc] at h
  calc 2 ^ (M - K) ≤ 2 ^ (M - wt s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := h

/-- a prime `p ≤ 2^M − 1` with `wt(2^M − 1 − p) ≤ K` lies in block `(M, K)` -/
theorem mem_block {M K p : ℕ} (hp : p.Prime) (hpM : p ≤ 2 ^ M - 1) (hw : wt (2 ^ M - 1 - p) ≤ K) :
    p ∈ block M K := by
  unfold block
  simp only [mem_filter, mem_image, mem_range]
  have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  exact ⟨⟨2 ^ M - 1 - p, ⟨by omega, hw⟩, by omega⟩, hp⟩

/-- the deletion set of a sequence `K`: blocks `(2^i, K_i)` for all `i` -/
def Del (K : ℕ → ℕ) : Set ℕ := {p | ∃ i, p ∈ block (2 ^ i) (K i)}

lemma Del_prime {K : ℕ → ℕ} {p : ℕ} (h : p ∈ Del K) : p.Prime := by
  obtain ⟨i, hi⟩ := h
  exact (mem_filter.mp hi).2

/-- the anchor `n_i = 2^{2^i} − 1` fails: every remaining prime `p ≤ n_i` has `wt(n_i − p) > K_i` -/
theorem anchor_fails (K : ℕ → ℕ) (i p : ℕ) (hp : p.Prime) (hpD : p ∉ Del K)
    (hpn : p ≤ 2 ^ (2 ^ i) - 1) : K i < wt (2 ^ (2 ^ i) - 1 - p) := by
  by_contra h
  exact hpD ⟨i, mem_block hp hpn (by omega)⟩

open Classical in
noncomputable def delCount (K : ℕ → ℕ) (X : ℕ) : ℕ := ((range (X + 1)).filter (· ∈ Del K)).card

/-- counting: if `2K_i ≤ 2^i` for all `i`, the deletions up to `X` are at most the sum over the
active blocks (`2^i − K_i ≤ ⌊log₂(X+1)⌋`) of `exp(2^i·binEntropy(K_i/2^i))` -/
theorem delCount_le (K : ℕ → ℕ) (hK : ∀ i, 2 * K i ≤ 2 ^ i) (X : ℕ) :
    (delCount K X : ℝ) ≤ ∑ i ∈ (range (Nat.log 2 (X + 1) + 2)).filter
      (fun i => 2 ^ i - K i ≤ Nat.log 2 (X + 1)),
      Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ))) := by
  classical
  set t := Nat.log 2 (X + 1)
  set A := (range (t + 2)).filter (fun i => 2 ^ i - K i ≤ t)
  have hsub : (range (X + 1)).filter (· ∈ Del K) ⊆ A.biUnion (fun i => block (2 ^ i) (K i)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpX, i, hi⟩ := hp
    have h1 := block_ge hi
    have h2 : 2 ^ (2 ^ i - K i) ≤ X + 1 := by omega
    have h3 : 2 ^ i - K i ≤ t := Nat.le_log_of_pow_le (by norm_num) h2
    have h4 : i < t + 2 := by
      rcases Nat.eq_zero_or_pos i with h0 | hi0
      · omega
      have := hK i
      have h5 : i - 1 < 2 ^ (i - 1) := Nat.lt_two_pow_self
      have h6 : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr h4, h3⟩, hi⟩
  calc (delCount K X : ℝ) ≤ ((A.biUnion (fun i => block (2 ^ i) (K i))).card : ℝ) := by
        unfold delCount; exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ A, ((block (2 ^ i) (K i)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun i _ => block_card_le_exp _ _ (hK i))

/-! ### the second claim: `O(X^τ)` deletions destroy every sublogarithmic budget -/

/-- `log y + 1 ≤ C·y^δ` for `y ≥ 1` -/
lemma log_add_one_le_rpow (δ : ℝ) (hδ : 0 < δ) : ∀ y : ℝ, 1 ≤ y → Real.log y + 1 ≤ (1 / δ + 1) * y ^ δ := by
  intro y hy
  have h1 := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ y) hδ
  have h2 : (1:ℝ) ≤ y ^ δ := Real.one_le_rpow hy hδ.le
  have : y ^ δ / δ = (1 / δ) * y ^ δ := by ring
  nlinarith

/-- asymptotic helper: `C + (⌊log₂(X+1)⌋ + 2)(X+1)^a ≤ X^b` eventually, for `0 ≤ a < b` -/
lemma eventually_bound (C a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ X : ℕ in atTop, C + ((Nat.log 2 (X + 1) : ℝ) + 2) * ((X:ℝ) + 1) ^ a ≤ (X:ℝ) ^ b := by
  set δ := (b - a) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C2 : ℝ := (1 / δ + 1) * (1 / Real.log 2 + 2) with hC2def
  have hC2 : 0 < C2 := by positivity
  -- t + 2 ≤ C2 (X+1)^δ
  have ht : ∀ X : ℕ, ((Nat.log 2 (X + 1) : ℝ) + 2) ≤ C2 * ((X:ℝ) + 1) ^ δ := by
    intro X
    have hy : (1:ℝ) ≤ (X:ℝ) + 1 := by have : (0:ℝ) ≤ X := Nat.cast_nonneg X; linarith
    have h1 : (Nat.log 2 (X + 1) : ℝ) * Real.log 2 ≤ Real.log ((X:ℝ) + 1) := by
      have h := Nat.pow_log_le_self 2 (show X + 1 ≠ 0 by omega)
      have h' : ((2:ℝ) ^ (Nat.log 2 (X + 1))) ≤ (X:ℝ) + 1 := by exact_mod_cast h
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow] at this
    have h2 := log_add_one_le_rpow δ hδ0 ((X:ℝ) + 1) hy
    have h3 : (1:ℝ) ≤ ((X:ℝ) + 1) ^ δ := Real.one_le_rpow hy hδ0.le
    have h4 : (Nat.log 2 (X + 1) : ℝ) ≤ Real.log ((X:ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact h1
    have hlog0 : 0 ≤ Real.log ((X:ℝ) + 1) := Real.log_nonneg hy
    calc ((Nat.log 2 (X + 1) : ℝ) + 2) ≤ Real.log ((X:ℝ) + 1) / Real.log 2 + 2 := by linarith
      _ ≤ (1 / Real.log 2 + 2) * (Real.log ((X:ℝ) + 1) + 1) := by
          have : Real.log ((X:ℝ) + 1) / Real.log 2 = (1 / Real.log 2) * Real.log ((X:ℝ) + 1) := by ring
          rw [this]; nlinarith [show (0:ℝ) < 1 / Real.log 2 by positivity]
      _ ≤ (1 / Real.log 2 + 2) * ((1 / δ + 1) * ((X:ℝ) + 1) ^ δ) := by
          apply mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C2 * ((X:ℝ) + 1) ^ δ := by rw [hC2def]; ring
  -- X^δ eventually large
  have hlarge : Tendsto (fun X : ℕ => (X:ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hlarge2 : Tendsto (fun X : ℕ => (X:ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlarge.eventually_ge_atTop (2 * C2 * 2 ^ (a + δ)), hlarge2.eventually_ge_atTop (2 * |C|),
    eventually_ge_atTop 1] with X hX1 hX2 hX3
  have hX : (1:ℝ) ≤ X := by exact_mod_cast hX3
  have hX0 : (0:ℝ) < X := by linarith
  -- (X+1)^{a+δ} ≤ 2^{a+δ} X^{a+δ}
  have hXp : ((X:ℝ) + 1) ^ (a + δ) ≤ 2 ^ (a + δ) * (X:ℝ) ^ (a + δ) := by
    rw [← Real.mul_rpow (by norm_num) hX0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hsplit : (X:ℝ) ^ b = (X:ℝ) ^ (a + δ) * (X:ℝ) ^ δ := by
    rw [← Real.rpow_add hX0]; congr 1; rw [hδ]; ring
  have hmain : ((Nat.log 2 (X + 1) : ℝ) + 2) * ((X:ℝ) + 1) ^ a ≤ (X:ℝ) ^ b / 2 := by
    calc ((Nat.log 2 (X + 1) : ℝ) + 2) * ((X:ℝ) + 1) ^ a ≤ C2 * ((X:ℝ) + 1) ^ δ * ((X:ℝ) + 1) ^ a :=
          mul_le_mul_of_nonneg_right (ht X) (by positivity)
      _ = C2 * ((X:ℝ) + 1) ^ (a + δ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ C2 * (2 ^ (a + δ) * (X:ℝ) ^ (a + δ)) := mul_le_mul_of_nonneg_left hXp hC2.le
      _ ≤ (X:ℝ) ^ (a + δ) * ((X:ℝ) ^ δ / 2) := by
          have : C2 * 2 ^ (a + δ) ≤ (X:ℝ) ^ δ / 2 := by linarith
          calc C2 * (2 ^ (a + δ) * (X:ℝ) ^ (a + δ)) = (C2 * 2 ^ (a + δ)) * (X:ℝ) ^ (a + δ) := by ring
            _ ≤ ((X:ℝ) ^ δ / 2) * (X:ℝ) ^ (a + δ) :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := by ring
      _ = (X:ℝ) ^ b / 2 := by rw [hsplit]; ring
  have hC : C ≤ (X:ℝ) ^ b / 2 := by
    have := le_abs_self C; linarith
  linarith

/-- binary entropy is small near `0`, and monotone on `[0, 1/2]` -/
lemma binEntropy_small (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ Real.binEntropy η ≤ δ := by
  have hc := Real.binEntropy_continuous.tendsto 0
  rw [Real.binEntropy_zero] at hc
  have hev : ∀ᶠ x in nhds (0:ℝ), Real.binEntropy x < δ := hc.eventually (gt_mem_nhds hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (ε / 2) (1 / 2), by positivity, min_le_right _ _, (hball ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  calc min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
    _ < ε := by linarith

lemma binEntropy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    Real.binEntropy x ≤ Real.binEntropy y :=
  Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hxy

/-- anchors grow: `2^{2^i} − 1 → ∞` -/
lemma anchor_tendsto : Tendsto (fun i : ℕ => 2 ^ (2 ^ i) - 1) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨N + 1, fun i hi => ?_⟩
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i < 2 ^ (2 ^ i) := Nat.lt_two_pow_self
  omega

lemma log_anchor_le (i : ℕ) : Real.log ((2 ^ (2 ^ i) - 1 : ℕ) : ℝ) ≤ (2 ^ i : ℕ) * Real.log 2 := by
  rcases Nat.eq_zero_or_pos (2 ^ (2 ^ i) - 1) with h | h
  · rw [h]; simp; positivity
  have : ((2 ^ (2 ^ i) - 1 : ℕ) : ℝ) ≤ (2:ℝ) ^ (2 ^ i) := by
    have : 2 ^ (2 ^ i) - 1 ≤ 2 ^ (2 ^ i) := Nat.sub_le _ _
    exact_mod_cast this
  calc Real.log ((2 ^ (2 ^ i) - 1 : ℕ) : ℝ) ≤ Real.log ((2:ℝ) ^ (2 ^ i)) :=
        Real.log_le_log (by exact_mod_cast h) this
    _ = (2 ^ i : ℕ) * Real.log 2 := by rw [Real.log_pow]

/-- from `b(n) = o(log n)`: for every `c > 0`, eventually in `i`, `b(n_i) ≤ c·2^i` -/
lemma b_anchor_small (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / Real.log n) atTop (nhds 0))
    (c : ℝ) (hc : 0 < c) : ∀ᶠ i in atTop, (b (2 ^ (2 ^ i) - 1) : ℝ) ≤ c * (2 ^ i : ℕ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ n in atTop, (b n : ℝ) / Real.log n < c / Real.log 2 :=
    hb.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact_mod_cast (show 1 < n by omega)
  have h3 := (h1.and h2)
  filter_upwards [anchor_tendsto.eventually h3] with i ⟨hi1, hi2⟩
  set n := 2 ^ (2 ^ i) - 1
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hi2
  rw [div_lt_iff₀ hlogpos] at hi1
  have := log_anchor_le i
  calc (b n : ℝ) ≤ c / Real.log 2 * Real.log n := hi1.le
    _ ≤ c / Real.log 2 * ((2 ^ i : ℕ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = c * (2 ^ i : ℕ) := by field_simp

/-- **Prop 10.41, second claim.** For every `τ > 0` there are blocks `K_i = ⌊η·2^i⌋` (some
`η ∈ (0, 1/2]`) such that (i) the deletions up to `X` are at most `X^τ` for all large `X`, and
(ii) for every budget `b(n) = o(log n)`, every large anchor `n_i = 2^{2^i} − 1` has no remaining
prime `p ≤ n_i` with `wt(n_i − p) ≤ b(n_i)`. -/
theorem sublog_all (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, (delCount K X : ℝ) ≤ (X : ℝ) ^ τ) ∧
      ∀ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / Real.log n) atTop (nhds 0) →
        ∀ᶠ i in atTop, ∀ p, p.Prime → p ∉ Del K → p ≤ 2 ^ (2 ^ i) - 1 →
          b (2 ^ (2 ^ i) - 1) < wt (2 ^ (2 ^ i) - 1 - p) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨η, hη0, hη1, hηh⟩ := binEntropy_small (τ / 4 * Real.log 2) (by positivity)
  set K : ℕ → ℕ := fun i => ⌊η * (2 ^ i : ℕ)⌋₊ with hKdef
  have hKle : ∀ i, (K i : ℝ) ≤ η * (2 ^ i : ℕ) := fun i =>
    Nat.floor_le (by positivity)
  have hK2 : ∀ i, 2 * K i ≤ 2 ^ i := by
    intro i
    have h := hKle i
    have : (2 * K i : ℝ) ≤ (2 ^ i : ℕ) := by push_cast at h ⊢; nlinarith
    exact_mod_cast this
  refine ⟨K, ?_, ?_⟩
  · -- (i) counting
    filter_upwards [eventually_bound 0 (τ / 2) τ (by positivity) (by linarith)] with X hX
    set t := Nat.log 2 (X + 1)
    have hcount := delCount_le K hK2 X
    have hterm : ∀ i ∈ (range (t + 2)).filter (fun i => 2 ^ i - K i ≤ t),
        Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ))) ≤ ((X:ℝ) + 1) ^ (τ / 2) := by
      intro i hi
      simp only [mem_filter] at hi
      have hpow : (0:ℝ) < (2 ^ i : ℕ) := by positivity
      -- K_i/2^i ≤ η
      have hr : (K i : ℝ) / (2 ^ i : ℕ) ≤ η := by rw [div_le_iff₀ hpow]; exact hKle i
      have hh : Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)) ≤ τ / 4 * Real.log 2 :=
        (binEntropy_mono (by positivity) hr hη1).trans hηh
      -- 2^i ≤ 2t (since K_i ≤ 2^i/2)
      have h2t : ((2 ^ i : ℕ) : ℝ) ≤ 2 * t := by
        have := hK2 i
        have h' : 2 ^ i ≤ 2 * t := by omega
        exact_mod_cast h'
      have htlog : (t : ℝ) * Real.log 2 ≤ Real.log ((X:ℝ) + 1) := by
        have h := Nat.pow_log_le_self 2 (show X + 1 ≠ 0 by omega)
        have h' : ((2:ℝ) ^ t) ≤ (X:ℝ) + 1 := by exact_mod_cast h
        have := Real.log_le_log (by positivity) h'
        rwa [Real.log_pow] at this
      have hent0 : 0 ≤ Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)) :=
        Real.binEntropy_nonneg (by positivity) (by linarith)
      calc Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)))
          ≤ Real.exp (2 * t * (τ / 4 * Real.log 2)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul h2t hh hent0 (by positivity)
        _ = Real.exp (τ / 2 * (t * Real.log 2)) := by ring_nf
        _ ≤ Real.exp (τ / 2 * Real.log ((X:ℝ) + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htlog (by positivity))
        _ = ((X:ℝ) + 1) ^ (τ / 2) := by
            rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    calc (delCount K X : ℝ) ≤ _ := hcount
      _ ≤ ∑ i ∈ (range (t + 2)).filter (fun i => 2 ^ i - K i ≤ t), ((X:ℝ) + 1) ^ (τ / 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ((t : ℝ) + 2) * ((X:ℝ) + 1) ^ (τ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_filter_le (range (t + 2)) (fun i => 2 ^ i - K i ≤ t)
          rw [card_range] at this
          exact_mod_cast (show _ ≤ t + 2 from this)
      _ ≤ (X:ℝ) ^ τ := by linarith
  · -- (ii) every sublogarithmic budget
    intro b hb
    filter_upwards [b_anchor_small b hb (η / 2) (by positivity),
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (2 / η)]
      with i hi hi2
    intro p hp hpD hpn
    have hfail := anchor_fails K i p hp hpD hpn
    -- b(n_i) ≤ K_i
    have hbK : b (2 ^ (2 ^ i) - 1) ≤ K i := by
      have h1 : (b (2 ^ (2 ^ i) - 1) : ℝ) + 1 ≤ η * (2 ^ i : ℕ) := by
        have h3 : (2:ℝ) ≤ η * (2:ℝ) ^ i := by
          rw [div_le_iff₀ hη0] at hi2; linarith
        push_cast at hi ⊢; linarith
      have h2 : η * (2 ^ i : ℕ) < (K i : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (b (2 ^ (2 ^ i) - 1) : ℝ) < K i + 1 := by linarith
      exact_mod_cast (show b (2 ^ (2 ^ i) - 1) < K i + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.mp
    omega

/-- **Prop 10.41, first claim.** For every `b(n) = o(log n)` there are blocks `K_i` whose
deletion set `Del K` (a set of primes) has `X^{o(1)}` elements up to `X` (for every `ε > 0`,
eventually `≤ X^ε`), and for which infinitely many `n` have no remaining prime `p ≤ n` with
`wt(n − p) ≤ b(n)`. -/
theorem sublog_one (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / Real.log n) atTop (nhds 0)) :
    ∃ K : ℕ → ℕ, (∀ p ∈ Del K, p.Prime) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (delCount K X : ℝ) ≤ (X : ℝ) ^ ε) ∧
      ∀ N, ∃ n ≥ N, ∀ p, p.Prime → p ∉ Del K → p ≤ n → b n < wt (n - p) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ → ℕ := fun i => min (b (2 ^ (2 ^ i) - 1)) (2 ^ i / 2) with hKdef
  have hK2 : ∀ i, 2 * K i ≤ 2 ^ i := by
    intro i; have : K i ≤ 2 ^ i / 2 := min_le_right _ _; omega
  refine ⟨K, fun p hp => Del_prime hp, ?_, ?_⟩
  · intro ε hε
    -- entropy of the blocks tends to zero
    obtain ⟨η, hη0, hη1, hηh⟩ := binEntropy_small (ε / 8 * Real.log 2) (by positivity)
    obtain ⟨i1, hi1⟩ := eventually_atTop.mp (b_anchor_small b hb η hη0)
    set C0 : ℝ := Real.exp ((2 ^ i1 : ℕ) * Real.log 2)
    filter_upwards [eventually_bound (i1 * C0) (ε / 4) ε (by positivity) (by linarith)] with X hX
    set t := Nat.log 2 (X + 1)
    have htlog : (t : ℝ) * Real.log 2 ≤ Real.log ((X:ℝ) + 1) := by
      have h := Nat.pow_log_le_self 2 (show X + 1 ≠ 0 by omega)
      have h' : ((2:ℝ) ^ t) ≤ (X:ℝ) + 1 := by exact_mod_cast h
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow] at this
    set A := (range (t + 2)).filter (fun i => 2 ^ i - K i ≤ t)
    have hterm : ∀ i ∈ A, Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ))) ≤
        (if i < i1 then C0 else 0) + ((X:ℝ) + 1) ^ (ε / 4) := by
      intro i hi
      simp only [A, mem_filter] at hi
      have hpow : (0:ℝ) < (2 ^ i : ℕ) := by positivity
      have hent0 : 0 ≤ Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)) :=
        Real.binEntropy_nonneg (by positivity) (by
          rw [div_le_one hpow]; exact_mod_cast (show K i ≤ 2 ^ i by have := hK2 i; omega))
      have hX1 : (0:ℝ) ≤ ((X:ℝ) + 1) ^ (ε / 4) := by positivity
      by_cases hii : i < i1
      · rw [if_pos hii]
        have : Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ))) ≤ C0 := by
          apply Real.exp_le_exp.mpr
          have h1 : Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)) ≤ Real.log 2 := Real.binEntropy_le_log_two
          have h2 : ((2 ^ i : ℕ) : ℝ) ≤ (2 ^ i1 : ℕ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hii.le
          exact mul_le_mul h2 h1 hent0 (by positivity)
        linarith
      · rw [if_neg hii, zero_add]
        have hbi := hi1 i (by omega)
        have hr : (K i : ℝ) / (2 ^ i : ℕ) ≤ η := by
          rw [div_le_iff₀ hpow]
          have : (K i : ℝ) ≤ b (2 ^ (2 ^ i) - 1) := by exact_mod_cast min_le_left _ _
          linarith
        have hh : Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)) ≤ ε / 8 * Real.log 2 :=
          (binEntropy_mono (by positivity) hr hη1).trans hηh
        have h2t : ((2 ^ i : ℕ) : ℝ) ≤ 2 * t := by
          have := hK2 i
          have h' : 2 ^ i ≤ 2 * t := by omega
          exact_mod_cast h'
        calc Real.exp ((2 ^ i : ℕ) * Real.binEntropy ((K i : ℝ) / (2 ^ i : ℕ)))
            ≤ Real.exp (2 * t * (ε / 8 * Real.log 2)) :=
              Real.exp_le_exp.mpr (mul_le_mul h2t hh hent0 (by positivity))
          _ = Real.exp (ε / 4 * (t * Real.log 2)) := by ring_nf
          _ ≤ Real.exp (ε / 4 * Real.log ((X:ℝ) + 1)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htlog (by positivity))
          _ = ((X:ℝ) + 1) ^ (ε / 4) := by rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hC0 : 0 ≤ C0 := (Real.exp_pos _).le
    calc (delCount K X : ℝ) ≤ _ := delCount_le K hK2 X
      _ ≤ ∑ i ∈ A, ((if i < i1 then C0 else 0) + ((X:ℝ) + 1) ^ (ε / 4)) := Finset.sum_le_sum hterm
      _ = ∑ i ∈ A, (if i < i1 then C0 else 0) + ∑ i ∈ A, ((X:ℝ) + 1) ^ (ε / 4) := Finset.sum_add_distrib
      _ ≤ i1 * C0 + ((t : ℝ) + 2) * ((X:ℝ) + 1) ^ (ε / 4) := by
          gcongr
          · rw [← Finset.sum_filter]
            rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ hC0
            have : (A.filter (fun i => i < i1)).card ≤ i1 := by
              calc (A.filter (fun i => i < i1)).card ≤ (range i1).card := by
                    apply card_le_card
                    intro i hi
                    exact mem_range.mpr (mem_filter.mp hi).2
                _ = i1 := card_range _
            exact_mod_cast this
          · rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := card_filter_le (range (t + 2)) (fun i => 2 ^ i - K i ≤ t)
            rw [card_range] at this
            exact_mod_cast (show _ ≤ t + 2 from this)
      _ ≤ (X:ℝ) ^ ε := hX
  · intro N
    obtain ⟨i2, hi2⟩ := eventually_atTop.mp ((b_anchor_small b hb (1 / 2) (by norm_num)).and
      (anchor_tendsto.eventually_ge_atTop N))
    refine ⟨2 ^ (2 ^ (i2 + 1)) - 1, (hi2 (i2 + 1) (by omega)).2, ?_⟩
    intro p hp hpD hpn
    have hfail := anchor_fails K (i2 + 1) p hp hpD hpn
    have hb' := (hi2 (i2 + 1) (by omega)).1
    -- b(n) ≤ 2^{i+1}/2, so K = b(n)
    have hbK : b (2 ^ (2 ^ (i2 + 1)) - 1) ≤ 2 ^ (i2 + 1) / 2 := by
      have h1 : (b (2 ^ (2 ^ (i2 + 1)) - 1) : ℝ) ≤ (2 ^ i2 : ℕ) := by
        have e : ((2 ^ (i2 + 1) : ℕ) : ℝ) = 2 * ((2 ^ i2 : ℕ) : ℝ) := by push_cast; ring
        rw [e] at hb'; linarith
      have h2 : b (2 ^ (2 ^ (i2 + 1)) - 1) ≤ 2 ^ i2 := by exact_mod_cast h1
      have h3 : 2 ^ (i2 + 1) / 2 = 2 ^ i2 := by rw [pow_succ]; omega
      omega
    have hKeq : K (i2 + 1) = b (2 ^ (2 ^ (i2 + 1)) - 1) := min_eq_left hbK
    rw [hKeq] at hfail
    exact hfail

end E7.Sublog
