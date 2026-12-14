import E7.KorobovLevel

/-!
# E7 / Lemma 8.1 (`lem:fixed-collision`): collisions

Paper v23, §8 setting: fix `k ≥ 2`; shifts `s(a) = Σ_{i≤k} 2^{a_i}`, `a ∈ [1,L]^k` uniform
(ordered, repeats allowed). Lemma 8.1: for odd squarefree `q ≥ 3` and independent uniform
`s = s(a)`, `s' = s(a')`, `Pr(q ∣ s − s') ≤ C_k·min(L, log₂ q)^{−k}`; the same holds for exponents
uniform in `Ẑ^k`.

This file: the main bound (`collision`, for every odd `q ≥ 3`, squarefree not needed, `k ≥ 1`)
and the profinite version (`collision_profinite`: exponents uniform modulo `T = ord_q(2)`, which
is the law of `a ↦ 2^a mod q` for `a` uniform in `Ẑ`). The consequences (`Ex[1_{s≠s'}𝔖(s−s')] =
O(1)`, `τ_k(z) → 0`) are in `E7/CollisionCons.lean`. Tier T1, kernel.

Method (the paper's): `Pr(q ∣ s − s') = q^{−1} Σ_t |φ(t)|^{2k}`; cut `[1, L]` into blocks of
length in `[ℓ₀, 2ℓ₀)`, `ℓ₀ ≈ B/2`, `B = ⌊log₂(q/2k)⌋`; convexity (power mean) bounds `|φ|^{2k}`
by the block average; inside a block a congruence is an equality (`2k·2^{len} ≤ q`), and a number
has `O_k(1)` ordered representations as a sum of `k` powers of two.
-/

open Finset Complex BigOperators E7.Char Filter

namespace E7.Collision

/-- `s(a) = Σ_i 2^{a_i}` -/
def sh {k : ℕ} (a : Fin k → ℕ) : ℕ := ∑ i, 2 ^ a i

/-- ordered representations of `v` as a sum of `k` powers of two -/
def repSet (k v : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => range (v + 1))).filter (fun a => sh a = v)

lemma pow_le_sh {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : 2 ^ a i ≤ sh a :=
  Finset.single_le_sum (f := fun i => 2 ^ a i) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma mem_repSet {k v : ℕ} {a : Fin k → ℕ} (h : sh a = v) : a ∈ repSet k v := by
  simp only [repSet, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun i => ?_, h⟩
  have := pow_le_sh a i
  have : a i < 2 ^ a i := Nat.lt_two_pow_self
  omega

/-- **bounded representations**: a number has `O_k(1)` ordered representations as a sum of `k`
powers of two. -/
theorem rep_bound (k : ℕ) : ∃ R : ℕ, ∀ v, (repSet k v).card ≤ R := by
  induction k with
  | zero =>
    refine ⟨1, fun v => ?_⟩
    calc (repSet 0 v).card ≤ (Fintype.piFinset (fun _ : Fin 0 => range (v + 1))).card :=
          card_filter_le _ _
      _ = 1 := by simp
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨(k + 1) * (Nat.size (k + 1) + 1) * R, fun v => ?_⟩
    set W := Icc (Nat.log 2 v - Nat.size (k + 1)) (Nat.log 2 v)
    have hW : W.card ≤ Nat.size (k + 1) + 1 := by simp [W]; omega
    have hsub : repSet (k + 1) v ⊆ (univ ×ˢ W).biUnion
        (fun ie => (repSet k (v - 2 ^ ie.2)).image (fun b : Fin k → ℕ => Fin.insertNth (α := fun _ => ℕ) ie.1 ie.2 b)) := by
      intro a ha
      simp only [repSet, mem_filter] at ha
      obtain ⟨_, hsum⟩ := ha
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ a (univ_nonempty)
      set e := a i
      have h1 : 2 ^ e ≤ v := hsum ▸ pow_le_sh a i
      have h2 : v ≤ (k + 1) * 2 ^ e := by
        rw [← hsum]; unfold sh
        calc ∑ j, 2 ^ a j ≤ ∑ _j : Fin (k + 1), 2 ^ e :=
              Finset.sum_le_sum fun j _ => Nat.pow_le_pow_right (by norm_num) (hi j (mem_univ j))
          _ = (k + 1) * 2 ^ e := by simp
      have hv0 : 0 < v := lt_of_lt_of_le (Nat.two_pow_pos e) h1
      have h3 : e ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) h1
      have h4 : Nat.log 2 v < Nat.size (k + 1) + e := by
        apply Nat.log_lt_of_lt_pow hv0.ne'
        rw [pow_add]
        calc v ≤ (k + 1) * 2 ^ e := h2
          _ < 2 ^ Nat.size (k + 1) * 2 ^ e :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos e)
      simp only [mem_biUnion, mem_product, mem_univ, true_and, mem_image]
      refine ⟨(i, e), ?_, i.removeNth a, ?_, Fin.insertNth_self_removeNth i a⟩
      · show e ∈ W
        exact mem_Icc.mpr ⟨by omega, h3⟩
      · apply mem_repSet
        show sh (i.removeNth a) = v - 2 ^ e
        have h5 : ∑ j, 2 ^ a j = 2 ^ e + ∑ j, 2 ^ a (i.succAbove j) :=
          Fin.sum_univ_succAbove (fun j => 2 ^ a j) i
        have h6 : sh (i.removeNth a) = ∑ j, 2 ^ a (i.succAbove j) := rfl
        have h7 : sh a = ∑ j, 2 ^ a j := rfl
        rw [h6]
        omega
    have hc1 := card_le_card hsub
    have hc2 := card_biUnion_le (s := univ ×ˢ W)
      (t := fun ie => (repSet k (v - 2 ^ ie.2)).image (fun b : Fin k → ℕ => Fin.insertNth (α := fun _ => ℕ) ie.1 ie.2 b))
    refine hc1.trans (hc2.trans ?_)
    calc ∑ ie ∈ univ ×ˢ W, ((repSet k (v - 2 ^ ie.2)).image
            (fun b : Fin k → ℕ => Fin.insertNth (α := fun _ => ℕ) ie.1 ie.2 b)).card
        ≤ ∑ _ie ∈ (univ : Finset (Fin (k + 1))) ×ˢ W, R :=
          Finset.sum_le_sum fun ie _ => card_image_le.trans (hR _)
      _ = (k + 1) * W.card * R := by simp [card_product]
      _ ≤ (k + 1) * (Nat.size (k + 1) + 1) * R := by gcongr

/-- the exponent tuples with entries in `E` -/
abbrev tup (k : ℕ) (E : Finset ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => E)

/-- the collision count `#{(a, a') ∈ (E^k)² : q ∣ s(a) − s(a')}` -/
def coll (q k : ℕ) (E : Finset ℕ) : ℕ :=
  ((tup k E ×ˢ tup k E).filter (fun p => (q : ℤ) ∣ (sh p.1 : ℤ) - sh p.2)).card

/-- `U_E(t) = Σ_{e∈E} e(t2^e/q)` -/
noncomputable def U (q : ℕ) (E : Finset ℕ) (t : ℕ) : ℂ := ∑ e ∈ E, ee ((t : ℝ) * 2 ^ e / q)

lemma U_pow (q k : ℕ) (E : Finset ℕ) (t : ℕ) :
    U q E t ^ k = ∑ a ∈ tup k E, ee ((t : ℝ) * (sh a : ℕ) / q) := by
  unfold U
  have hp : (∑ e ∈ E, ee ((t : ℝ) * 2 ^ e / q)) ^ k = ∏ _i : Fin k, ∑ e ∈ E, ee ((t : ℝ) * 2 ^ e / q) := by
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
  rw [hp, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [← E7.KorobovLevel.ee_sum]
  congr 1
  unfold sh; push_cast
  rw [Finset.mul_sum, Finset.sum_div]

/-- Fourier identity: `q·coll = Σ_{t<q} |U(t)|^{2k}` -/
lemma fourier_coll (q k : ℕ) (hq : 0 < q) (E : Finset ℕ) :
    (q : ℝ) * coll q k E = ∑ t ∈ range q, ‖U q E t‖ ^ (2 * k) := by
  have key : ∀ t : ℕ, ((‖U q E t‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ p ∈ tup k E ×ˢ tup k E, ee ((t : ℝ) * (((sh p.1 : ℤ) - sh p.2 : ℤ) : ℝ) / q) := by
    intro t
    rw [Complex.ofReal_pow, pow_mul, ← Complex.mul_conj', mul_pow, ← map_pow,
      U_pow, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl; intro p _
    rw [← ee_neg, ← ee_add]
    congr 1; push_cast; ring
  have hC : (((q : ℝ) * coll q k E : ℝ) : ℂ) = ((∑ t ∈ range q, ‖U q E t‖ ^ (2 * k) : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.ofReal_pow, key]
    rw [Finset.sum_comm]
    have e : ∀ p ∈ tup k E ×ˢ tup k E, ∑ t ∈ range q, ee ((t : ℝ) * (((sh p.1 : ℤ) - sh p.2 : ℤ) : ℝ) / q)
        = if (q : ℤ) ∣ (sh p.1 : ℤ) - sh p.2 then (q : ℂ) else 0 := by
      intro p _
      rw [← sum_ee_int q hq]
    rw [Finset.sum_congr rfl e, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    rfl
  exact_mod_cast hC

lemma tup_card (k : ℕ) (E : Finset ℕ) : (tup k E).card = E.card ^ k := by
  simp [tup, Fintype.card_piFinset]

/-- **inside one block** `[b, b + ℓ)` with `2k·2^ℓ ≤ q`: `coll ≤ R_k·ℓ^k` -/
lemma block_coll (q k b ℓ : ℕ) (hq : Odd q) (hkq : 2 * k * 2 ^ ℓ ≤ q) (R : ℕ)
    (hR : ∀ v, (repSet k v).card ≤ R) :
    coll q k (Ico b (b + ℓ)) ≤ R * ℓ ^ k := by
  set E := Ico b (b + ℓ)
  -- reduced sums
  set s0 : (Fin k → ℕ) → ℕ := fun a => sh (fun i => a i - b)
  have hs : ∀ a ∈ tup k E, sh a = 2 ^ b * s0 a := by
    intro a ha
    simp only [tup, Fintype.mem_piFinset, E, mem_Ico] at ha
    simp only [s0, sh, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← pow_add]; congr 1; have := ha i; omega
  have hs0 : ∀ a ∈ tup k E, 2 * s0 a < q := by
    intro a ha
    simp only [tup, Fintype.mem_piFinset, E, mem_Ico] at ha
    have : s0 a < k * 2 ^ ℓ ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · right; exact hk
      · left
        simp only [s0, sh]
        calc ∑ i, 2 ^ (a i - b) < ∑ _i : Fin k, 2 ^ ℓ := by
              apply Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
              intro i _; exact Nat.pow_lt_pow_right (by norm_num) (by have := ha i; omega)
          _ = k * 2 ^ ℓ := by simp
    rcases this with h | h
    · nlinarith
    · subst h; simp [s0, sh]; exact hq.pos
  -- a congruence is an equality
  have hiff : ∀ a ∈ tup k E, ∀ a' ∈ tup k E, (q : ℤ) ∣ (sh a : ℤ) - sh a' → s0 a = s0 a' := by
    intro a ha a' ha' hd
    rw [hs a ha, hs a' ha'] at hd
    push_cast at hd
    rw [← mul_sub] at hd
    have hcop : IsCoprime (q : ℤ) ((2 : ℤ) ^ b) := by
      apply IsCoprime.pow_right
      have : IsCoprime ((q : ℕ) : ℤ) ((2 : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_right).mpr hq)
      simpa using this
    have hd2 := hcop.dvd_of_dvd_mul_left hd
    have h1 := hs0 a ha
    have h2 := hs0 a' ha'
    have := Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> push_cast <;> omega)
    omega
  -- count
  unfold coll
  calc ((tup k E ×ˢ tup k E).filter (fun p => (q : ℤ) ∣ (sh p.1 : ℤ) - sh p.2)).card
      ≤ ((tup k E).biUnion (fun a => ((tup k E).filter (fun a' => s0 a' = s0 a)).image
          (fun a' => (a, a')))).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_product] at hp
        simp only [mem_biUnion, mem_image, mem_filter]
        exact ⟨p.1, hp.1.1, p.2, ⟨hp.1.2, (hiff _ hp.1.1 _ hp.1.2 hp.2).symm⟩, rfl⟩
    _ ≤ ∑ a ∈ tup k E, (((tup k E).filter (fun a' => s0 a' = s0 a)).image (fun a' => (a, a'))).card :=
        card_biUnion_le
    _ ≤ ∑ _a ∈ tup k E, R := by
        apply Finset.sum_le_sum; intro a _
        refine card_image_le.trans ?_
        refine le_trans ?_ (hR (s0 a))
        apply card_le_card_of_injOn (fun a' => fun i => a' i - b)
        · intro a' ha'
          rw [mem_coe, mem_filter] at ha'
          exact mem_coe.mpr (mem_repSet ha'.2)
        · intro x hx y hy hxy
          rw [mem_coe, mem_filter] at hx hy
          simp only [tup, Fintype.mem_piFinset, E, mem_Ico] at hx hy
          funext i
          have := congrFun hxy i
          have := hx.1 i; have := hy.1 i
          simp only at *; omega
    _ = R * ℓ ^ k := by rw [sum_const, tup_card, smul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]; ring

lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (c : ℕ → ℕ) :
    ∀ m, (∀ j < m, c j ≤ c (j + 1)) →
      ∑ a ∈ Ico (c 0) (c m), f a = ∑ j ∈ range m, ∑ a ∈ Ico (c j) (c (j + 1)), f a := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hc
    have hmono : ∀ j ≤ m, c 0 ≤ c j := by
      intro j hj
      induction j with
      | zero => exact le_refl _
      | succ j ihj => exact (ihj (by omega)).trans (hc j (by omega))
    rw [sum_range_succ, ← ih (fun j hj => hc j (by omega)),
      sum_Ico_consecutive _ (hmono m le_rfl) (hc m (by omega))]

/-- **block decomposition + convexity**: if `[c₀, c_m)` is cut into blocks
`[c_j, c_{j+1})` of lengths `≥ ℓ₀` with `2k·2^{len} ≤ q`, then
`coll ≤ R·(c_m − c_0)^{2k}/ℓ₀^k`. -/
lemma coll_blocks (q k : ℕ) (hq : Odd q) (hk : 1 ≤ k) (R : ℕ) (hR : ∀ v, (repSet k v).card ≤ R)
    (m : ℕ) (hm : 1 ≤ m) (c : ℕ → ℕ) (ℓ₀ : ℕ) (hℓ₀ : 1 ≤ ℓ₀)
    (hlen : ∀ j < m, c j + ℓ₀ ≤ c (j + 1)) (hqb : ∀ j < m, 2 * k * 2 ^ (c (j + 1) - c j) ≤ q) :
    (coll q k (Ico (c 0) (c m)) : ℝ) ≤ R * ((c m - c 0 : ℕ) : ℝ) ^ (2 * k) / (ℓ₀ : ℝ) ^ k := by
  have hq0 : 0 < q := hq.pos
  have hqr : (0:ℝ) < q := by exact_mod_cast hq0
  have hc : ∀ j < m, c j ≤ c (j + 1) := fun j hj => le_trans (Nat.le_add_right _ _) (hlen j hj)
  set len : ℕ → ℝ := fun j => ((c (j + 1) - c j : ℕ) : ℝ)
  set Lt : ℝ := ((c m - c 0 : ℕ) : ℝ)
  have hlenpos : ∀ j < m, (ℓ₀ : ℝ) ≤ len j := by
    intro j hj; simp only [len]; have := hlen j hj; exact_mod_cast (by omega : ℓ₀ ≤ c (j + 1) - c j)
  have hmono : ∀ j ≤ m, c 0 ≤ c j := by
    intro j hj
    induction j with
    | zero => exact le_refl _
    | succ j ihj => exact (ihj (by omega)).trans (hc j (by omega))
  have hLt : Lt = ∑ j ∈ range m, len j := by
    simp only [Lt, len]
    have := sum_blocks (fun _ => (1 : ℕ)) c m hc
    simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at this
    rw [this]; push_cast
    apply sum_congr rfl; intro j hj
    rw [Nat.cast_sub (hc j (mem_range.mp hj))]
  have hℓr : (0:ℝ) < ℓ₀ := by exact_mod_cast hℓ₀
  have hLtpos : 0 < Lt := by
    rw [hLt]
    exact lt_of_lt_of_le (lt_of_lt_of_le hℓr (hlenpos 0 hm))
      (single_le_sum (f := len) (fun j hj => le_trans hℓr.le (hlenpos j (mem_range.mp hj)))
        (mem_range.mpr hm))
  -- pointwise convexity bound
  have hpt : ∀ t, ‖U q (Ico (c 0) (c m)) t‖ ^ (2 * k) ≤
      Lt ^ (2 * k) * ∑ j ∈ range m, (len j / Lt) * (‖U q (Ico (c j) (c (j + 1))) t‖ / len j) ^ (2 * k) := by
    intro t
    have hdec : U q (Ico (c 0) (c m)) t = ∑ j ∈ range m, U q (Ico (c j) (c (j + 1))) t := by
      unfold U; exact sum_blocks _ c m hc
    have hjen := Real.pow_arith_mean_le_arith_mean_pow (range m) (fun j => len j / Lt)
      (fun j => ‖U q (Ico (c j) (c (j + 1))) t‖ / len j)
      (fun j hj => div_nonneg (le_trans hℓr.le (hlenpos j (mem_range.mp hj))) hLtpos.le)
      (by rw [← sum_div, ← hLt, div_self hLtpos.ne'])
      (fun j hj => div_nonneg (norm_nonneg _) (le_trans hℓr.le (hlenpos j (mem_range.mp hj)))) (2 * k)
    have hsimp : ∑ j ∈ range m, len j / Lt * (‖U q (Ico (c j) (c (j + 1))) t‖ / len j) =
        (∑ j ∈ range m, ‖U q (Ico (c j) (c (j + 1))) t‖) / Lt := by
      rw [sum_div]; apply sum_congr rfl; intro j hj
      have := lt_of_lt_of_le hℓr (hlenpos j (mem_range.mp hj))
      field_simp
    rw [hsimp] at hjen
    have h1 : ‖U q (Ico (c 0) (c m)) t‖ ≤ Lt * ((∑ j ∈ range m, ‖U q (Ico (c j) (c (j + 1))) t‖) / Lt) := by
      rw [mul_div_cancel₀ _ hLtpos.ne', hdec]; exact norm_sum_le _ _
    calc ‖U q (Ico (c 0) (c m)) t‖ ^ (2 * k)
        ≤ (Lt * ((∑ j ∈ range m, ‖U q (Ico (c j) (c (j + 1))) t‖) / Lt)) ^ (2 * k) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = Lt ^ (2 * k) * ((∑ j ∈ range m, ‖U q (Ico (c j) (c (j + 1))) t‖) / Lt) ^ (2 * k) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hjen (by positivity)
  -- sum over t
  have hF := fourier_coll q k hq0 (Ico (c 0) (c m))
  have hblock : ∀ j < m, ∑ t ∈ range q, ‖U q (Ico (c j) (c (j + 1))) t‖ ^ (2 * k) ≤ q * (R * len j ^ k) := by
    intro j hj
    rw [← fourier_coll q k hq0]
    apply mul_le_mul_of_nonneg_left _ hqr.le
    have hb := block_coll q k (c j) (c (j + 1) - c j) hq (hqb j hj) R hR
    rw [Nat.add_sub_cancel' (hc j hj)] at hb
    simp only [len]; exact_mod_cast hb
  have hsum : (q : ℝ) * coll q k (Ico (c 0) (c m)) ≤ Lt ^ (2 * k) * (q * R / (ℓ₀ : ℝ) ^ k) := by
    rw [hF]
    calc ∑ t ∈ range q, ‖U q (Ico (c 0) (c m)) t‖ ^ (2 * k)
        ≤ ∑ t ∈ range q, Lt ^ (2 * k) * ∑ j ∈ range m,
            (len j / Lt) * (‖U q (Ico (c j) (c (j + 1))) t‖ / len j) ^ (2 * k) := sum_le_sum fun t _ => hpt t
      _ = Lt ^ (2 * k) * ∑ j ∈ range m, (len j / Lt) / len j ^ (2 * k) *
            ∑ t ∈ range q, ‖U q (Ico (c j) (c (j + 1))) t‖ ^ (2 * k) := by
          rw [← mul_sum, sum_comm]; congr 1
          apply sum_congr rfl; intro j _
          rw [mul_sum]; apply sum_congr rfl; intro t _
          rw [div_pow]; ring
      _ ≤ Lt ^ (2 * k) * ∑ j ∈ range m, (len j / Lt) / len j ^ (2 * k) * (q * (R * len j ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum; intro j hj
          have := lt_of_lt_of_le hℓr (hlenpos j (mem_range.mp hj))
          exact mul_le_mul_of_nonneg_left (hblock j (mem_range.mp hj)) (by positivity)
      _ ≤ Lt ^ (2 * k) * ∑ j ∈ range m, (len j / Lt) * (q * R / (ℓ₀ : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum; intro j hj
          have hl := lt_of_lt_of_le hℓr (hlenpos j (mem_range.mp hj))
          have e : len j / Lt / len j ^ (2 * k) * (q * (R * len j ^ k)) = (len j / Lt) * (q * R / len j ^ k) := by
            field_simp; ring
          rw [e]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_left₀ hℓr.le (hlenpos j (mem_range.mp hj)) k
      _ = Lt ^ (2 * k) * (q * R / (ℓ₀ : ℝ) ^ k) := by
          rw [← sum_mul, ← sum_div, ← hLt, div_self hLtpos.ne', one_mul]
  have : (coll q k (Ico (c 0) (c m)) : ℝ) ≤ Lt ^ (2 * k) * (R / (ℓ₀ : ℝ) ^ k) := by
    have h2 : Lt ^ (2 * k) * (q * R / (ℓ₀ : ℝ) ^ k) = q * (Lt ^ (2 * k) * (R / (ℓ₀ : ℝ) ^ k)) := by ring
    rw [h2] at hsum
    exact le_of_mul_le_mul_left hsum hqr
  calc _ ≤ Lt ^ (2 * k) * (R / (ℓ₀ : ℝ) ^ k) := this
    _ = _ := by ring

lemma coll_le_total (q k : ℕ) (E : Finset ℕ) : coll q k E ≤ E.card ^ k * E.card ^ k := by
  unfold coll
  calc _ ≤ (tup k E ×ˢ tup k E).card := card_filter_le _ _
    _ = _ := by rw [card_product, tup_card]

/-- **Lemma 8.1 (collisions), main bound.** For every `k ≥ 1` there is `C_k` such that for every
odd `q ≥ 3` and every `L ≥ 1`, with `a, a'` independent uniform in `[1, L]^k`,
`Pr(q ∣ s(a) − s(a')) = coll/L^{2k} ≤ C_k·min(L, log₂ q)^{−k}`. -/
theorem collision (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ q L : ℕ, Odd q → 3 ≤ q → 1 ≤ L →
    (coll q k (Ico 1 (L + 1)) : ℝ) / (L : ℝ) ^ (2 * k) ≤ C / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
  obtain ⟨R, hR⟩ := rep_bound k
  set Q₀ : ℝ := 2 * Real.logb 2 (4 * k) + 2
  refine ⟨R * 4 ^ k + Q₀ ^ k + R, fun q L hq hq3 hL => ?_⟩
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (1:ℝ) ≤ 4 * k := by linarith
  have hlog4k : 0 ≤ Real.logb 2 (4 * k) := Real.logb_nonneg (by norm_num) hk4
  have hlog4k2 : 2 ≤ Real.logb 2 (4 * k) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hQ₀ : 2 ≤ Q₀ := by simp only [Q₀]; linarith
  have hQ₀6 : 6 ≤ Q₀ := by simp only [Q₀]; linarith
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq3
  have hlq : 1 < Real.logb 2 q := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]; norm_num; linarith
  set M := min (L : ℝ) (Real.logb 2 q)
  have hM0 : 0 < M := lt_min (by linarith) (by linarith)
  have hML : M ≤ L := min_le_left _ _
  have hMq : M ≤ Real.logb 2 q := min_le_right _ _
  have hLk : (0:ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hcardE : (Ico 1 (L + 1)).card = L := by simp
  set P := (coll q k (Ico 1 (L + 1)) : ℝ) / (L : ℝ) ^ (2 * k)
  have hP1 : P ≤ 1 := by
    rw [div_le_one hLk]
    have := coll_le_total q k (Ico 1 (L + 1))
    rw [hcardE] at this
    have h2 : ((L ^ k * L ^ k : ℕ) : ℝ) = (L : ℝ) ^ (2 * k) := by push_cast; ring
    rw [← h2]; exact_mod_cast this
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hMk : 0 < M ^ k := pow_pos hM0 k
  -- target: P ≤ C / M^k; it suffices to show P ≤ X / M^k for one of the three summands
  have hsuff : ∀ X : ℝ, 0 ≤ X → X ≤ R * 4 ^ k + Q₀ ^ k + R → P ≤ X / M ^ k →
      P ≤ (R * 4 ^ k + Q₀ ^ k + R) / M ^ k := fun X _ hX hP =>
    hP.trans (div_le_div_of_nonneg_right hX hMk.le)
  by_cases hA : 2 * k * 2 ^ L ≤ q
  · -- one block
    have h1 : 0 ≤ (R:ℝ) * 4 ^ k := by positivity
    have h2 : 0 ≤ Q₀ ^ k := by positivity
    apply hsuff R hR0 (by linarith)
    have hb := block_coll q k 1 L hq hA R hR
    rw [show 1 + L = L + 1 by ring] at hb
    have hb' : (coll q k (Ico 1 (L + 1)) : ℝ) ≤ R * (L : ℝ) ^ k := by exact_mod_cast hb
    calc P ≤ R * (L : ℝ) ^ k / (L : ℝ) ^ (2 * k) := div_le_div_of_nonneg_right hb' hLk.le
      _ = R / (L : ℝ) ^ k := by
          rw [show 2 * k = k + k by ring, pow_add]; field_simp
      _ ≤ R / M ^ k := div_le_div_of_nonneg_left hR0 hMk (pow_le_pow_left₀ hM0.le hML k)
  · push_neg at hA
    by_cases hsmall : Real.logb 2 q < Q₀
    · have h1 : 0 ≤ (R:ℝ) * 4 ^ k := by positivity
      apply hsuff (Q₀ ^ k) (by positivity) (by linarith)
      calc P ≤ 1 := hP1
        _ ≤ Q₀ ^ k / M ^ k := by
            rw [le_div_iff₀ hMk, one_mul]
            exact pow_le_pow_left₀ hM0.le (hMq.trans hsmall.le) k
    · push_neg at hsmall
      have h2 : 0 ≤ Q₀ ^ k := by positivity
      apply hsuff (R * 4 ^ k) (by positivity) (by linarith)
      -- the block length
      set B := Nat.log 2 (q / (2 * k))
      have h2k0 : 0 < 2 * k := by omega
      have hq2k : 2 * k ≤ q := by
        have h1 : Real.logb 2 (2 * k) < Real.logb 2 q := by
          have : Real.logb 2 (2 * k) ≤ Real.logb 2 (4 * k) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
          linarith
        have := (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by linarith)).mp h1
        exact_mod_cast this.le
      have hdiv1 : 1 ≤ q / (2 * k) := (Nat.le_div_iff_mul_le h2k0).mpr (by omega)
      have hB1 : 2 ^ B ≤ q / (2 * k) := Nat.pow_log_le_self 2 (by omega)
      have hB2 : q / (2 * k) < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hBq : 2 * k * 2 ^ B ≤ q := by
        have := Nat.mul_le_mul_left (2 * k) hB1
        exact this.trans (Nat.mul_div_le q (2 * k))
      have hqB : q < 2 * k * 2 ^ (B + 1) := by
        have h1 := Nat.lt_mul_div_succ q h2k0
        have h2 : q / (2 * k) + 1 ≤ 2 ^ (B + 1) := hB2
        calc q < 2 * k * (q / (2 * k) + 1) := h1
          _ ≤ 2 * k * 2 ^ (B + 1) := Nat.mul_le_mul_left _ h2
      -- log₂ q < log₂(2k) + B + 1
      have hlogB : Real.logb 2 q < Real.logb 2 (2 * k) + B + 1 := by
        have h1 : (q : ℝ) < 2 * k * 2 ^ (B + 1) := by exact_mod_cast hqB
        have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
        push_cast at h2; linarith
      have hlog2k : Real.logb 2 (4 * k) = Real.logb 2 (2 * k) + 1 := by
        rw [show (4:ℝ) * k = 2 * (2 * k) by ring, Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num)]; ring
      set ℓ₀ := B / 2
      have hℓ₀r : Real.logb 2 q / 4 ≤ ℓ₀ := by
        have h1 : ((B : ℝ) - 1) / 2 ≤ ℓ₀ := by
          have : B ≤ 2 * ℓ₀ + 1 := by omega
          have : (B : ℝ) ≤ 2 * ℓ₀ + 1 := by exact_mod_cast this
          linarith
        simp only [Q₀] at hsmall
        linarith
      have hℓ₀ : 1 ≤ ℓ₀ := by
        have : (1:ℝ) ≤ ℓ₀ := by linarith
        exact_mod_cast this
      have hLB : B < L := by
        by_contra h
        push_neg at h
        have : 2 ^ L ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) h
        have : 2 * k * 2 ^ L ≤ 2 * k * 2 ^ B := Nat.mul_le_mul_left _ this
        omega
      set m := L / ℓ₀
      have hm : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmL : m * ℓ₀ ≤ L := Nat.div_mul_le_self L ℓ₀
      have hLm : L < m * ℓ₀ + ℓ₀ := Nat.lt_div_mul_add (by omega)
      set c : ℕ → ℕ := fun j => if j < m then 1 + j * ℓ₀ else L + 1
      have hc0 : c 0 = 1 := by simp [c]; omega
      have hcm : c m = L + 1 := by simp [c]
      have hlen : ∀ j < m, c j + ℓ₀ ≤ c (j + 1) := by
        intro j hj
        simp only [c, if_pos hj]
        by_cases hj1 : j + 1 < m
        · rw [if_pos hj1]; ring_nf; omega
        · rw [if_neg hj1]
          have : j + 1 = m := by omega
          have : (j + 1) * ℓ₀ ≤ L := by rw [this]; exact hmL
          rw [add_mul, one_mul] at this; omega
      have hqb : ∀ j < m, 2 * k * 2 ^ (c (j + 1) - c j) ≤ q := by
        intro j hj
        have hle : c (j + 1) - c j ≤ B := by
          simp only [c, if_pos hj]
          by_cases hj1 : j + 1 < m
          · rw [if_pos hj1]; rw [add_mul, one_mul]; omega
          · rw [if_neg hj1]
            have : j + 1 = m := by omega
            have h1 : (j + 1) * ℓ₀ = m * ℓ₀ := by rw [this]
            rw [add_mul, one_mul] at h1
            omega
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle)) hBq
      have hblk := coll_blocks q k hq hk R hR m (by omega) c ℓ₀ hℓ₀ hlen hqb
      rw [hc0, hcm, Nat.add_sub_cancel] at hblk
      have hℓpos : (0:ℝ) < ℓ₀ := by linarith
      calc P ≤ R * (L : ℝ) ^ (2 * k) / (ℓ₀ : ℝ) ^ k / (L : ℝ) ^ (2 * k) :=
            div_le_div_of_nonneg_right hblk hLk.le
        _ = R / (ℓ₀ : ℝ) ^ k := by field_simp
        _ ≤ R / (Real.logb 2 q / 4) ^ k := by
            apply div_le_div_of_nonneg_left hR0 (by positivity)
            exact pow_le_pow_left₀ (by linarith) hℓ₀r k
        _ = R * 4 ^ k / (Real.logb 2 q) ^ k := by rw [div_pow]; field_simp
        _ ≤ R * 4 ^ k / M ^ k := div_le_div_of_nonneg_left (by positivity) hMk (pow_le_pow_left₀ hM0.le hMq k)

lemma sum_periodic (f : ℕ → ℂ) (T : ℕ) (hf : ∀ e, f (e + T) = f e) :
    ∀ m, ∑ e ∈ range (m * T), f e = m * ∑ e ∈ range T, f e := by
  have hfm : ∀ j e, f (j * T + e) = f e := by
    intro j
    induction j with
    | zero => intro e; simp
    | succ j ih => intro e; rw [show (j + 1) * T + e = (j * T + e) + T by ring, hf, ih]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * T = m * T + T by ring, Finset.sum_range_add, ih]
    simp only [hfm]; push_cast; ring

lemma sum_shift_one (f : ℕ → ℂ) (T : ℕ) (hf : ∀ e, f (e + T) = f e) :
    ∑ e ∈ range T, f (e + 1) = ∑ e ∈ range T, f e := by
  have h1 := Finset.sum_range_succ' f T
  have h2 := Finset.sum_range_succ f T
  have h3 : f T = f 0 := by have := hf 0; rwa [zero_add] at this
  rw [h3] at h2
  exact add_right_cancel (h1.symm.trans h2)

/-- **Lemma 8.1, profinite version.** For exponents uniform in `Ẑ^k` (equivalently, uniform
modulo `T = ord_q(2)`, since `2^a mod q` depends only on `a mod T`):
`Pr(q ∣ s − s') = coll_T/T^{2k} ≤ C_k (log₂ q)^{−k}`. -/
theorem collision_profinite (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ q : ℕ, Odd q → 3 ≤ q →
    (coll q k (range (E7.Korobov.ordT q)) : ℝ) / ((E7.Korobov.ordT q : ℝ)) ^ (2 * k) ≤
      C / (Real.logb 2 q) ^ k := by
  obtain ⟨C, hC⟩ := collision k hk
  refine ⟨C, fun q hq hq3 => ?_⟩
  obtain ⟨T, hTdef⟩ : ∃ T, E7.Korobov.ordT q = T := ⟨_, rfl⟩
  rw [hTdef]
  have hT : 0 < T := hTdef ▸ E7.Korobov.ordT_pos hq
  have hq0 : 0 < q := hq.pos
  obtain ⟨L, hLdef⟩ : ∃ L, q * T = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hLdef ▸ Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq0.ne' hT.ne')
  -- U over [1, qT] is q times U over [0, T)
  have hU : ∀ t, U q (Ico 1 (L + 1)) t = q * U q (range T) t := by
    intro t
    have hf : ∀ e, ee ((t : ℝ) * 2 ^ (e + T) / q) = ee ((t : ℝ) * 2 ^ e / q) := by
      intro e
      have := E7.Korobov.term_periodic q (t : ℤ) 0 e
      simp only [add_zero, Int.cast_natCast, hTdef] at this
      exact this
    have h1 : U q (Ico 1 (L + 1)) t = ∑ e ∈ range L, ee ((t : ℝ) * 2 ^ (1 + e) / q) := by
      unfold U; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have h2 := sum_periodic (fun e => ee ((t : ℝ) * 2 ^ (1 + e) / q)) T (fun e => by
      show ee ((t : ℝ) * 2 ^ (1 + (e + T)) / q) = ee ((t : ℝ) * 2 ^ (1 + e) / q)
      rw [show 1 + (e + T) = (1 + e) + T by ring, hf]) q
    have h3 := sum_shift_one (fun e => ee ((t : ℝ) * 2 ^ e / q)) T hf
    rw [h1, ← hLdef, h2]
    refine congrArg (fun z => (q : ℂ) * z) ?_
    unfold U
    rw [← h3]
    apply sum_congr rfl; intro e _; rw [add_comm]
  have hcollq : (coll q k (Ico 1 (L + 1)) : ℝ) = (q : ℝ) ^ (2 * k) * coll q k (range T) := by
    have h1 := fourier_coll q k hq0 (Ico 1 (L + 1))
    have h2 := fourier_coll q k hq0 (range T)
    have h3 : ∑ t ∈ range q, ‖U q (Ico 1 (L + 1)) t‖ ^ (2 * k) =
        (q : ℝ) ^ (2 * k) * ∑ t ∈ range q, ‖U q (range T) t‖ ^ (2 * k) := by
      rw [mul_sum]; apply sum_congr rfl; intro t _
      rw [hU, norm_mul, Complex.norm_natCast, mul_pow]
    rw [h3, ← h2] at h1
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have : (q : ℝ) * coll q k (Ico 1 (L + 1)) = (q : ℝ) * ((q : ℝ) ^ (2 * k) * coll q k (range T)) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hqr.ne' this
  have hmain := hC q L hq hq3 hL1
  have hLq : Real.logb 2 q ≤ L := by
    have h1 : Real.logb 2 q < q := by
      have h0 : (q : ℝ) < 2 ^ q := by exact_mod_cast Nat.lt_two_pow_self
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by exact_mod_cast hq0) h0
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have h2 : (q : ℝ) ≤ L := by
      rw [← hLdef]; push_cast
      have : (1:ℝ) ≤ T := by exact_mod_cast hT
      nlinarith
    linarith
  rw [min_eq_right hLq, hcollq] at hmain
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have e : (q : ℝ) ^ (2 * k) * coll q k (range T) / (L : ℝ) ^ (2 * k) =
      coll q k (range T) / (T : ℝ) ^ (2 * k) := by
    rw [← hLdef]; push_cast
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    rw [mul_pow]; field_simp
  rw [e] at hmain
  exact hmain

end E7.Collision
