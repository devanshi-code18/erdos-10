import E7.Sublog

/-!
# E7 / Proposition 10.36 (`prop:barriers-digits`): digit-count deletion

Paper v23, Proposition 10.36. Fix `0 < η < 1`, `0 < α < η/2`; delete every prime with at most
`αm` zeros among the `m` bits of its own binary expansion.
1. The remaining set fails at every Mersenne target `2^L − 1` at every budget below `αL`, since
   `wt((2^L − 1) − q) = L − wt(q) > αL`.  (`mersenne_fails`)
2. For some `c > 0`, uniformly over all `L`-bit cylinders `C` with at least `ηL` free bits, the
   number of deleted integers in `C` is `O(2^{−cL}|C|)`.  (`cylinder_bound`)
3. The same holds for every interval of length at least `x^θ` in `[x, 2x]`, `θ ≥ η`.
   (`interval_bound`)
The closing "Hence 𝒬 satisfies every … count whose relative error is at least of order
`L 2^{−cL}`" is an interpretation of 2–3, not a separate statement.

Conventions. An `L`-bit cylinder is `{Σ_{i ∈ B₀ ∪ S} 2^i : S ⊆ F}` with free positions
`F ⊆ [0, L)` and prescribed ones `B₀ ⊆ [0, L) \ F`; `|C| = 2^{|F|}`. The number of bits of `x` is
`Nat.size x`, and `x` is *deleted* (`deleted α x`) when `size x − wt x ≤ α·size x`.
Tier T1, kernel.
-/

open Finset Real Filter

namespace E7.Digits

open E7.Weight E7.Sublog

/-- "at most `αm` zeros among the `m = size x` bits of `x`" -/
def deleted (α : ℝ) (x : ℕ) : Prop := ((Nat.size x : ℝ) - wt x) ≤ α * Nat.size x

noncomputable instance (α : ℝ) : DecidablePred (deleted α) := fun x => by
  unfold deleted; infer_instance

/-- `Σ_{i∈B} 2^i` -/
def tps (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2 ^ i

lemma wt_tps (B : Finset ℕ) : wt (tps B) = B.card := by
  unfold wt tps
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, Finset.toFinset_bitIndices_sum_two_pow]

lemma lt_size_of_mem {B : Finset ℕ} {i : ℕ} (hi : i ∈ B) : i < Nat.size (tps B) := by
  rw [Nat.lt_size]
  exact Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hi

lemma tps_lt {B : Finset ℕ} {L : ℕ} (hB : B ⊆ range L) : tps B < 2 ^ L := by
  rw [lt_two_pow_iff_bitIndices]
  intro j hj
  have : j ∈ (tps B).bitIndices.toFinset := List.mem_toFinset.mpr hj
  unfold tps at this
  rw [Finset.toFinset_bitIndices_sum_two_pow] at this
  exact mem_range.mp (hB this)

lemma size_tps_le {B : Finset ℕ} {L : ℕ} (hB : B ⊆ range L) : Nat.size (tps B) ≤ L :=
  Nat.size_le.mpr (tps_lt hB)

lemma wt_le_size (x : ℕ) : wt x ≤ Nat.size x :=
  (wt_compl (Nat.size x) x (Nat.size_le.mp le_rfl)).1

/-- **Proposition 10.36, part 1.** A kept number `q ≤ 2^L − 1` (one with more than
`α·size q` zeros) has `wt((2^L − 1) − q) > αL`; hence the kept primes fail at `2^L − 1` at
every budget `b < αL`. -/
theorem mersenne_fails (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (L : ℕ) (q : ℕ) (hq : q ≤ 2 ^ L - 1)
    (hkeep : ¬ deleted α q) : α * L < wt (2 ^ L - 1 - q) := by
  have hqL : q < 2 ^ L := by have := Nat.one_le_two_pow (n := L); omega
  have h1 := (wt_compl L q hqL).2
  have hm : Nat.size q ≤ L := Nat.size_le.mpr hqL
  have hw := wt_le_size q
  unfold deleted at hkeep
  push_neg at hkeep
  rw [h1]
  have hmr : (Nat.size q : ℝ) ≤ L := by exact_mod_cast hm
  have : ((L - wt q : ℕ) : ℝ) = (L : ℝ) - wt q := by
    rw [Nat.cast_sub (hw.trans hm)]
  rw [this]
  nlinarith

theorem mersenne_fails_budget (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (L b : ℕ) (hb : (b : ℝ) < α * L)
    (q : ℕ) (hq : q ≤ 2 ^ L - 1) (hkeep : ¬ deleted α q) : b < wt (2 ^ L - 1 - q) := by
  have := mersenne_fails α hα0 hα1 L q hq hkeep
  exact_mod_cast hb.trans this

/-- choice of the parameter `ε` -/
lemma exists_eps (η α : ℝ) (hα : 0 < α) (hαη : 2 * α < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η - 2 * α ∧
      0 < (η - ε) * (Real.log 2 - binEntropy (α / (η - ε))) - ε * Real.log 2 := by
  set f : ℝ → ℝ := fun ε => (η - ε) * (Real.log 2 - binEntropy (α / (η - ε))) - ε * Real.log 2
  have hη : 0 < η := by linarith
  have hf : ContinuousAt f 0 := by
    apply ContinuousAt.sub
    · apply ContinuousAt.mul (continuousAt_const.sub continuousAt_id)
      apply ContinuousAt.sub continuousAt_const
      apply binEntropy_continuous.continuousAt.comp
      apply ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id)
      simp; exact hη.ne'
    · exact continuousAt_id.mul continuousAt_const
  have h0 : 0 < f 0 := by
    simp only [f, sub_zero, zero_mul]
    apply mul_pos hη
    rw [sub_pos, binEntropy_lt_log_two]
    intro h
    have : α / η < 1 / 2 := by rw [div_lt_div_iff₀ hη (by norm_num)]; linarith
    rw [h] at this; norm_num at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (lt_mem_nhds h0))
  refine ⟨min (δ / 2) ((η - 2 * α) / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- `#{S ⊆ F' : |S| ≤ k} ≤ Σ_{r≤k} C(|F'|, r)` -/
lemma card_small_subsets (F' : Finset ℕ) (k : ℕ) :
    ((F'.powerset.filter (fun U => U.card ≤ k)).card : ℝ) ≤ ∑ r ∈ range (k + 1), (F'.card.choose r : ℝ) := by
  have h1 : ((F'.powerset.filter (fun U => U.card ≤ k)).card : ℝ) =
      ∑ m ∈ range (F'.card + 1), (F'.card.choose m : ℝ) * (if m ≤ k then 1 else 0) := by
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    have := Finset.sum_powerset_apply_card (f := fun m => (if m ≤ k then (1:ℝ) else 0)) (x := F')
    simp only [nsmul_eq_mul] at this
    rw [this]
  rw [h1]
  calc ∑ m ∈ range (F'.card + 1), (F'.card.choose m : ℝ) * (if m ≤ k then 1 else 0)
      = ∑ m ∈ (range (F'.card + 1)).filter (fun m => m ≤ k), (F'.card.choose m : ℝ) := by
        rw [sum_filter]; apply sum_congr rfl; intro m _; split_ifs <;> simp
    _ ≤ ∑ r ∈ range (k + 1), (F'.card.choose r : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm; simp only [mem_filter, mem_range] at hm ⊢; omega
        · intro _ _ _; positivity

/-- **Proposition 10.36, part 2 (cylinders).** For `0 < α`, `2α < η` there are `c > 0` and `K`
such that every `L`-bit cylinder with `|F| ≥ ηL` free bits contains at most
`K·2^{−cL}·|C|` deleted integers. -/
theorem cylinder_bound (η α : ℝ) (hα : 0 < α) (hαη : 2 * α < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, ∀ F B₀ : Finset ℕ, F ⊆ range L → B₀ ⊆ range L →
      Disjoint B₀ F → η * L ≤ F.card →
      ((F.powerset.filter (fun S => deleted α (tps (B₀ ∪ S)))).card : ℝ) ≤
        K * (2:ℝ) ^ (-c * L) * 2 ^ F.card := by
  obtain ⟨ε, hε0, hεη, hκ⟩ := exists_eps η α hα hαη
  set h₀ := binEntropy (α / (η - ε))
  set κ := (η - ε) * (Real.log 2 - h₀) - ε * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min ε (κ / Real.log 2), lt_min hε0 (div_pos hκ hlog2), 3, by norm_num, ?_⟩
  intro L F B₀ hF hB₀ hdisj hcard
  set d := F.card
  set t := ⌊ε * L⌋₊
  set k := ⌊α * L⌋₊
  have hLr : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have htle : (t : ℝ) ≤ ε * L := Nat.floor_le (by positivity)
  have htge : ε * L - 1 < t := by have := Nat.lt_floor_add_one (ε * L); linarith
  have hkle : (k : ℝ) ≤ α * L := Nat.floor_le (by positivity)
  have htd : t ≤ d := by
    have : (t : ℝ) ≤ d := by nlinarith
    exact_mod_cast this
  have hdt : (η - ε) * L ≤ ((d - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub htd]; nlinarith
  have h2k : 2 * k ≤ d - t := by
    have : (2 * k : ℝ) ≤ ((d - t : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  -- split F into the lower `d − t` and the top `t` elements
  set e := F.orderEmbOfFin rfl
  set F' := (univ.filter (fun i : Fin d => i.val < d - t)).map e.toEmbedding
  set T := (univ.filter (fun i : Fin d => d - t ≤ i.val)).map e.toEmbedding
  have hmemF : ∀ i : Fin d, e i ∈ F := fun i => F.orderEmbOfFin_mem rfl i
  have hF_eq : ∀ x ∈ F, ∃ i : Fin d, e i = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hF'sub : F' ⊆ F := by
    intro x hx; simp only [F', Finset.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hmemF i
  have hTsub : T ⊆ F := by
    intro x hx; simp only [T, Finset.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hmemF i
  have hcover : ∀ x ∈ F, x ∈ F' ∨ x ∈ T := by
    intro x hx
    obtain ⟨i, rfl⟩ := hF_eq x hx
    by_cases h : i.val < d - t
    · left; simp only [F', Finset.mem_map, mem_filter, mem_univ, true_and]; exact ⟨i, h, rfl⟩
    · right; simp only [T, Finset.mem_map, mem_filter, mem_univ, true_and]; exact ⟨i, by omega, rfl⟩
  have hbelow : ∀ a ∈ F', ∀ b ∈ T, a < b := by
    intro a ha b hb
    simp only [F', T, Finset.mem_map, mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact e.strictMono (show i < j by rw [Fin.lt_iff_val_lt_val]; omega)
  have hF'card : F'.card = d - t := by
    simp only [F', card_map]
    rw [Fin.card_filter_val_lt]; omega
  have hTcard : T.card ≤ t := by
    simp only [T, card_map]
    have : (univ.filter (fun i : Fin d => d - t ≤ i.val)) =
        (univ.filter (fun i : Fin d => i.val < d - t))ᶜ := by
      ext i; simp
    rw [this, card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
    omega
  -- the key implication
  have hkey : ∀ S ∈ F.powerset.filter (fun S => deleted α (tps (B₀ ∪ S))),
      S ∈ F'.powerset ∪ F.powerset.filter (fun S => (F' \ S).card ≤ k) := by
    intro S hS
    simp only [mem_filter, mem_powerset] at hS
    obtain ⟨hSF, hdel⟩ := hS
    by_cases hST : ∃ s ∈ S, s ∈ T
    · apply mem_union_right
      simp only [mem_filter, mem_powerset]
      refine ⟨hSF, ?_⟩
      obtain ⟨s, hsS, hsT⟩ := hST
      set B := B₀ ∪ S
      set x := tps B
      have hBL : B ⊆ range L := union_subset hB₀ (hSF.trans hF)
      have hsize : Nat.size x ≤ L := size_tps_le hBL
      have hsub : B ∪ (F' \ S) ⊆ range (Nat.size x) := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_range.mpr (lt_size_of_mem hi)
        · have ha := (mem_sdiff.mp hi).1
          exact mem_range.mpr (lt_trans (hbelow i ha s hsT) (lt_size_of_mem (mem_union_right _ hsS)))
      have hdisj2 : Disjoint B (F' \ S) := by
        rw [Finset.disjoint_left]
        intro i hiB hi2
        obtain ⟨hiF', hiS⟩ := mem_sdiff.mp hi2
        rcases mem_union.mp hiB with h | h
        · exact Finset.disjoint_left.mp hdisj h (hF'sub hiF')
        · exact hiS h
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj2, card_range] at hc
      unfold deleted at hdel
      rw [wt_tps] at hdel
      have hcr : (B.card : ℝ) + (F' \ S).card ≤ Nat.size x := by exact_mod_cast hc
      have hsr : (Nat.size x : ℝ) ≤ L := by exact_mod_cast hsize
      have : ((F' \ S).card : ℝ) ≤ α * L := by nlinarith
      exact Nat.le_floor this
    · apply mem_union_left
      rw [mem_powerset]
      intro s hs
      rcases hcover s (hSF hs) with h | h
      · exact h
      · exact absurd ⟨s, hs, h⟩ hST
  -- count
  have hcount : ((F.powerset.filter (fun S => deleted α (tps (B₀ ∪ S)))).card : ℝ) ≤
      2 ^ (d - t) + 2 ^ t * ∑ r ∈ range (k + 1), ((d - t).choose r : ℝ) := by
    have h1 := card_le_card hkey
    have h2 := card_union_le F'.powerset (F.powerset.filter (fun S => (F' \ S).card ≤ k))
    have h3 : (F.powerset.filter (fun S => (F' \ S).card ≤ k)).card ≤
        (F'.powerset.filter (fun U => U.card ≤ k)).card * T.powerset.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun S => (F' \ S, S ∩ T))
      · intro S hS
        rw [Finset.mem_coe, mem_filter, mem_powerset] at hS
        rw [Finset.mem_coe, mem_product, mem_filter, mem_powerset, mem_powerset]
        exact ⟨⟨sdiff_subset, hS.2⟩, inter_subset_right⟩
      · intro S hS S' hS' hEq
        rw [Finset.mem_coe, mem_filter, mem_powerset] at hS hS'
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨h1, h2⟩ := hEq
        ext x
        constructor
        · intro hx
          rcases hcover x (hS.1 hx) with hx' | hx'
          · by_contra hxS'
            have : x ∈ F' \ S' := mem_sdiff.mpr ⟨hx', hxS'⟩
            rw [← h1] at this
            exact (mem_sdiff.mp this).2 hx
          · have : x ∈ S ∩ T := mem_inter.mpr ⟨hx, hx'⟩
            rw [h2] at this; exact (mem_inter.mp this).1
        · intro hx
          rcases hcover x (hS'.1 hx) with hx' | hx'
          · by_contra hxS
            have : x ∈ F' \ S := mem_sdiff.mpr ⟨hx', hxS⟩
            rw [h1] at this
            exact (mem_sdiff.mp this).2 hx
          · have : x ∈ S' ∩ T := mem_inter.mpr ⟨hx, hx'⟩
            rw [← h2] at this; exact (mem_inter.mp this).1
    have h4 := card_small_subsets F' k
    rw [hF'card] at h4
    have h5 : (T.powerset.card : ℝ) ≤ 2 ^ t := by
      rw [card_powerset]; push_cast
      exact pow_le_pow_right₀ (by norm_num) hTcard
    rw [card_powerset, hF'card] at h2
    have h1r : ((F.powerset.filter (fun S => deleted α (tps (B₀ ∪ S)))).card : ℝ) ≤
        (2 ^ (d - t) : ℕ) + ((F.powerset.filter (fun S => (F' \ S).card ≤ k)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have h3r : ((F.powerset.filter (fun S => (F' \ S).card ≤ k)).card : ℝ) ≤
        ((F'.powerset.filter (fun U => U.card ≤ k)).card : ℝ) * T.powerset.card := by
      exact_mod_cast h3
    push_cast at h1r
    calc _ ≤ (2:ℝ) ^ (d - t) + ((F'.powerset.filter (fun U => U.card ≤ k)).card : ℝ) * T.powerset.card := by
          linarith
      _ ≤ 2 ^ (d - t) + (∑ r ∈ range (k + 1), ((d - t).choose r : ℝ)) * 2 ^ t := by
          gcongr
      _ = _ := by ring
  -- analytic bound
  have hent := sum_choose_le_exp (d - t) k h2k
  have hdt0 : (0:ℝ) ≤ ((d - t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hratio : (k : ℝ) / ((d - t : ℕ) : ℝ) ≤ α / (η - ε) := by
    rcases eq_or_lt_of_le hdt0 with h | h
    · rw [← h, div_zero]; apply div_nonneg hα.le; linarith
    · rw [div_le_div_iff₀ h (by linarith)]
      nlinarith
  have hhalf : α / (η - ε) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hh : binEntropy ((k : ℝ) / ((d - t : ℕ) : ℝ)) ≤ h₀ :=
    binEntropy_mono (by positivity) hratio hhalf
  have hh₀ : h₀ ≤ Real.log 2 := binEntropy_le_log_two
  have hd2 : (2:ℝ) ^ d = Real.exp (d * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  -- second term
  have hT2 : (2:ℝ) ^ t * ∑ r ∈ range (k + 1), ((d - t).choose r : ℝ) ≤ Real.exp (-κ * L) * 2 ^ d := by
    calc (2:ℝ) ^ t * ∑ r ∈ range (k + 1), ((d - t).choose r : ℝ)
        ≤ (2:ℝ) ^ t * Real.exp (((d - t : ℕ) : ℝ) * binEntropy ((k : ℝ) / ((d - t : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hent (by positivity)
      _ = Real.exp (t * Real.log 2 + ((d - t : ℕ) : ℝ) * binEntropy ((k : ℝ) / ((d - t : ℕ) : ℝ))) := by
          rw [Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ ≤ Real.exp (-κ * L + d * Real.log 2) := by
          apply Real.exp_le_exp.mpr
          have hdd : (d : ℝ) = ((d - t : ℕ) : ℝ) + t := by rw [Nat.cast_sub htd]; ring
          rw [hdd]
          simp only [κ]
          have h1 : ((d - t : ℕ) : ℝ) * binEntropy ((k : ℝ) / ((d - t : ℕ) : ℝ)) ≤
              ((d - t : ℕ) : ℝ) * h₀ := mul_le_mul_of_nonneg_left hh hdt0
          have h2 : (η - ε) * L * (Real.log 2 - h₀) ≤ ((d - t : ℕ) : ℝ) * (Real.log 2 - h₀) :=
            mul_le_mul_of_nonneg_right hdt (by linarith)
          nlinarith
      _ = Real.exp (-κ * L) * 2 ^ d := by rw [Real.exp_add, hd2]
  -- first term
  have hT1 : (2:ℝ) ^ (d - t) ≤ 2 * (2:ℝ) ^ (-ε * L) * 2 ^ d := by
    have e1 : (2:ℝ) ^ (d - t) = 2 ^ d * (2:ℝ) ^ (-(t : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_sub htd, sub_eq_add_neg, Real.rpow_add (by norm_num),
        Real.rpow_natCast]
    rw [e1]
    have : (2:ℝ) ^ (-(t : ℝ)) ≤ 2 * (2:ℝ) ^ (-ε * L) := by
      have h1 : (2:ℝ) ^ (-(t : ℝ)) ≤ (2:ℝ) ^ (1 - ε * L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one] at h1
      rw [neg_mul]; exact h1
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) d]
  -- combine with c = min(ε, κ/log 2)
  set c := min ε (κ / Real.log 2)
  have hc1 : (2:ℝ) ^ (-ε * L) ≤ (2:ℝ) ^ (-c * L) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : c ≤ ε := min_le_left _ _
    nlinarith
  have hc2 : Real.exp (-κ * L) ≤ (2:ℝ) ^ (-c * L) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have : c * Real.log 2 ≤ κ := by
      have := min_le_right ε (κ / Real.log 2)
      rw [le_div_iff₀ hlog2] at this; linarith
    nlinarith
  have h2d : (0:ℝ) < 2 ^ d := by positivity
  calc _ ≤ 2 ^ (d - t) + 2 ^ t * ∑ r ∈ range (k + 1), ((d - t).choose r : ℝ) := hcount
    _ ≤ 2 * (2:ℝ) ^ (-ε * L) * 2 ^ d + Real.exp (-κ * L) * 2 ^ d := add_le_add hT1 hT2
    _ ≤ 2 * (2:ℝ) ^ (-c * L) * 2 ^ d + (2:ℝ) ^ (-c * L) * 2 ^ d := by gcongr
    _ = 3 * (2:ℝ) ^ (-c * L) * 2 ^ d := by ring

lemma tps_union {B S : Finset ℕ} (h : Disjoint B S) : tps (B ∪ S) = tps B + tps S := sum_union h

/-- the high block `B₀ = bits(j) + k` -/
def high (j k : ℕ) : Finset ℕ := (j.bitIndices.toFinset).map (addRightEmbedding k)

lemma tps_high (j k : ℕ) : tps (high j k) = j * 2 ^ k := by
  unfold tps high
  rw [sum_map]
  simp only [addRightEmbedding_apply, pow_add]
  rw [← sum_mul, Finset.sum_toFinset_bitIndices_two_pow]

lemma high_disjoint (j k : ℕ) : Disjoint (high j k) (range k) := by
  rw [Finset.disjoint_left]
  intro i hi hk
  simp only [high, Finset.mem_map, addRightEmbedding_apply] at hi
  obtain ⟨b, _, rfl⟩ := hi
  simp at hk

lemma tps_inj {S S' : Finset ℕ} (h : tps S = tps S') : S = S' := by
  have := congrArg (fun n : ℕ => n.bitIndices.toFinset) h
  simpa [tps, Finset.toFinset_bitIndices_sum_two_pow] using this

/-- an aligned dyadic block is a cylinder -/
lemma block_count (P : ℕ → Prop) [DecidablePred P] (j k : ℕ) :
    ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter P).card =
      ((range k).powerset.filter (fun S => P (tps (high j k ∪ S)))).card := by
  symm
  apply Finset.card_bij (fun S _ => tps (high j k ∪ S))
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    simp only [mem_filter, mem_Ico]
    rw [tps_union (Finset.disjoint_of_subset_right hS.1 (high_disjoint j k)), tps_high]
    have := tps_lt hS.1
    refine ⟨⟨by omega, by rw [add_mul]; omega⟩, ?_⟩
    rw [← tps_high, ← tps_union (Finset.disjoint_of_subset_right hS.1 (high_disjoint j k))]
    exact hS.2
  · intro S hS S' hS' h
    simp only [mem_filter, mem_powerset] at hS hS'
    rw [tps_union (Finset.disjoint_of_subset_right hS.1 (high_disjoint j k)),
      tps_union (Finset.disjoint_of_subset_right hS'.1 (high_disjoint j k))] at h
    exact tps_inj (by omega)
  · intro n hn
    simp only [mem_filter, mem_Ico] at hn
    obtain ⟨⟨h1, h2⟩, hP⟩ := hn
    set s := n - j * 2 ^ k
    have hs : s < 2 ^ k := by rw [add_mul, one_mul] at h2; omega
    refine ⟨s.bitIndices.toFinset, ?_, ?_⟩
    · simp only [mem_filter, mem_powerset]
      have hsub : s.bitIndices.toFinset ⊆ range k := by
        intro i hi
        exact mem_range.mpr ((lt_two_pow_iff_bitIndices s k).mp hs i (List.mem_toFinset.mp hi))
      have htps : tps (high j k ∪ s.bitIndices.toFinset) = n := by
        rw [tps_union (Finset.disjoint_of_subset_right hsub (high_disjoint j k)), tps_high]
        unfold tps; rw [Finset.sum_toFinset_bitIndices_two_pow]; omega
      exact ⟨hsub, by rw [htps]; exact hP⟩
    · have hsub : s.bitIndices.toFinset ⊆ range k := by
        intro i hi
        exact mem_range.mpr ((lt_two_pow_iff_bitIndices s k).mp hs i (List.mem_toFinset.mp hi))
      rw [tps_union (Finset.disjoint_of_subset_right hsub (high_disjoint j k)), tps_high]
      unfold tps; rw [Finset.sum_toFinset_bitIndices_two_pow]; omega

lemma high_sub (j k L : ℕ) (h : (j + 1) * 2 ^ k ≤ 2 ^ L) : high j k ⊆ range L := by
  intro i hi
  simp only [high, Finset.mem_map, addRightEmbedding_apply] at hi
  obtain ⟨b, hb, rfl⟩ := hi
  have hbj : 2 ^ b ≤ j := by
    have := Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hb
    rwa [Finset.sum_toFinset_bitIndices_two_pow] at this
  have : 2 ^ (b + k) < 2 ^ L := by
    rw [pow_add]; calc 2 ^ b * 2 ^ k ≤ j * 2 ^ k := Nat.mul_le_mul_right _ hbj
      _ < (j + 1) * 2 ^ k := by rw [add_mul]; have := Nat.one_le_two_pow (n := k); omega
      _ ≤ 2 ^ L := h
  exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)

/-- **Proposition 10.36, part 3 (short intervals).** For `0 < α`, `2α < η ≤ θ` there are
`c > 0`, `K` and `X₀` such that for `x ≥ X₀` every interval `[y, y + H) ⊆ [x, 2x]` with
`H ≥ x^θ` contains at most `K·2^{−cL}·H` deleted integers, `L = size x` the bit length of `x`. -/
theorem interval_bound (η α θ : ℝ) (hα : 0 < α) (hαη : 2 * α < η) (hηθ : η ≤ θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∀ y H : ℕ, x ≤ y → y + H ≤ 2 * x + 1 →
      (x : ℝ) ^ θ ≤ H →
      (((Ico y (y + H)).filter (fun n => deleted α n)).card : ℝ) ≤
        K * (2:ℝ) ^ (-c * Nat.size x) * H := by
  set η' := (η + 2 * α) / 2
  have hαη' : 2 * α < η' := by simp only [η']; linarith
  have hη'η : η' < η := by simp only [η']; linarith
  have hη'0 : 0 < η' := by linarith
  obtain ⟨c, hc, K, hK0, hcyl⟩ := cylinder_bound η' α hα hαη'
  -- x large: (η − η') log₂ x ≥ 4η'
  have hlim : Tendsto (fun x : ℕ => (η - η') * (Real.log x / Real.log 2)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by linarith)
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.log_pos (by norm_num))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (4 * η'))
  refine ⟨c, hc, 4 * K * 2 ^ (3 * c), max X₁ 5, ?_⟩
  intro x hx y H hxy hyH hHθ
  have hx5 : 5 ≤ x := le_of_max_le_right hx
  have hxr : (5:ℝ) ≤ x := by exact_mod_cast hx5
  have hx0 : (0:ℝ) < x := by linarith
  have hlogx : 4 * η' ≤ (η - η') * (Real.log x / Real.log 2) := hX₁ x (le_of_max_le_left hx)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- H ≥ 1
  have hH1 : 1 ≤ (H : ℝ) := le_trans (Real.one_le_rpow (by linarith) (by linarith)) hHθ
  have hH1n : 1 ≤ H := by exact_mod_cast hH1
  set k := Nat.size H
  have hHk : H < 2 ^ k := Nat.lt_size_self H
  have hk2H : 2 ^ k ≤ 2 * H := by
    have hk0 : 0 < k := Nat.size_pos.mpr (by omega)
    have : 2 ^ (k - 1) ≤ H := Nat.lt_size.mp (by omega)
    calc 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * H := by omega
  set j := y / 2 ^ k
  set L := Nat.size x
  set L' := L + 3
  have hxL : x < 2 ^ L := Nat.lt_size_self x
  -- the two blocks fit in L' bits
  have hfit : (j + 2) * 2 ^ k ≤ 2 ^ L' := by
    have h1 : j * 2 ^ k ≤ y := Nat.div_mul_le_self y _
    have h2 : (j + 2) * 2 ^ k ≤ y + 2 * 2 ^ k := by rw [add_mul]; omega
    have h3 : 2 ^ L' = 8 * 2 ^ L := by simp only [L']; rw [pow_add]; ring
    have hHx : H ≤ x + 1 := by omega
    omega
  -- free bits: k ≥ η' L'
  have hfree : η' * (L' : ℝ) ≤ (k : ℝ) := by
    have hk : θ * (Real.log x / Real.log 2) ≤ k := by
      have h1 : (x : ℝ) ^ θ < 2 ^ k := lt_of_le_of_lt hHθ (by exact_mod_cast hHk)
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_rpow hx0, Real.log_pow] at h2
      rw [mul_div_assoc', div_le_iff₀ hlog2]; linarith
    have hL : (L : ℝ) ≤ Real.log x / Real.log 2 + 1 := by
      have hL0 : 0 < L := Nat.size_pos.mpr (by omega)
      have h1 : 2 ^ (L - 1) ≤ x := Nat.lt_size.mp (by omega)
      have h2 : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
      rw [Nat.cast_sub hL0, Nat.cast_one] at h2
      have h3 : (L : ℝ) - 1 ≤ Real.log x / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact h2
      linarith
    have hlx0 : 0 ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hθ : η * (Real.log x / Real.log 2) ≤ θ * (Real.log x / Real.log 2) :=
      mul_le_mul_of_nonneg_right hηθ hlx0
    simp only [L']; push_cast
    nlinarith
  -- count each block
  have hblock : ∀ j' ∈ ({j, j + 1} : Finset ℕ),
      (((Ico (j' * 2 ^ k) ((j' + 1) * 2 ^ k)).filter (fun n => deleted α n)).card : ℝ) ≤
        K * (2:ℝ) ^ (-c * L') * 2 ^ k := by
    intro j' hj'
    have hj'2 : (j' + 1) * 2 ^ k ≤ 2 ^ L' := by
      simp only [mem_insert, mem_singleton] at hj'
      rcases hj' with rfl | rfl
      · exact le_trans (Nat.mul_le_mul_right _ (by omega)) hfit
      · exact hfit
    rw [block_count]
    have hkL' : k ≤ L' := by
      have : 2 ^ k ≤ 2 ^ L' := le_trans (by
        calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
          _ ≤ (j' + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)) hj'2
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
    have := hcyl L' (range k) (high j' k) (range_subset_range.mpr hkL') (high_sub j' k L' hj'2)
      (high_disjoint j' k) (by rw [card_range]; exact hfree)
    rw [card_range] at this
    exact this
  -- cover the interval by the two blocks
  have hcover : (Ico y (y + H)).filter (fun n => deleted α n) ⊆
      ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun n => deleted α n)) ∪
        ((Ico ((j + 1) * 2 ^ k) ((j + 1 + 1) * 2 ^ k)).filter (fun n => deleted α n)) := by
    intro n hn
    simp only [mem_filter, mem_Ico, mem_union] at hn ⊢
    have h1 : j * 2 ^ k ≤ y := Nat.div_mul_le_self y _
    have h2 : y < (j + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add (a := y) (show 0 < 2 ^ k by positivity)
      rw [add_mul, one_mul]; exact this
    have e1 : (j + 1) * 2 ^ k = j * 2 ^ k + 2 ^ k := by ring
    have e2 : (j + 1 + 1) * 2 ^ k = j * 2 ^ k + 2 ^ k + 2 ^ k := by ring
    rw [e1] at h2 ⊢
    rw [e2]
    by_cases hn2 : n < j * 2 ^ k + 2 ^ k
    · left; exact ⟨⟨by omega, hn2⟩, hn.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hc1 := card_le_card hcover
  have hc2 := card_union_le ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun n => deleted α n))
    ((Ico ((j + 1) * 2 ^ k) ((j + 1 + 1) * 2 ^ k)).filter (fun n => deleted α n))
  have hb1 := hblock j (by simp)
  have hb2 := hblock (j + 1) (by simp)
  have hpow : (2:ℝ) ^ (-c * L') = 2 ^ (-c * L) * 2 ^ (-3 * c) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; simp only [L']; push_cast; ring
  have h2k : ((2:ℝ) ^ k) ≤ 2 * H := by exact_mod_cast hk2H
  have hcount : (((Ico y (y + H)).filter (fun n => deleted α n)).card : ℝ) ≤
      2 * (K * (2:ℝ) ^ (-c * L') * 2 ^ k) := by
    have : (((Ico y (y + H)).filter (fun n => deleted α n)).card : ℝ) ≤
        (((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun n => deleted α n)).card : ℝ) +
        (((Ico ((j + 1) * 2 ^ k) ((j + 1 + 1) * 2 ^ k)).filter (fun n => deleted α n)).card : ℝ) := by
      exact_mod_cast hc1.trans hc2
    linarith
  refine hcount.trans ?_
  rw [hpow]
  have h3c : (2:ℝ) ^ (-3 * c) ≤ 2 ^ (3 * c) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp1 : 0 ≤ (2:ℝ) ^ (-c * L) := by positivity
  have hp2 : 0 ≤ (2:ℝ) ^ (-3 * c) := by positivity
  calc 2 * (K * ((2:ℝ) ^ (-c * L) * 2 ^ (-3 * c)) * 2 ^ k)
      ≤ 2 * (K * ((2:ℝ) ^ (-c * L) * 2 ^ (3 * c)) * (2 * H)) := by gcongr
    _ = 4 * K * 2 ^ (3 * c) * (2:ℝ) ^ (-c * L) * H := by ring

end E7.Digits
