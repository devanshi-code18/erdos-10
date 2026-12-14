import E7.KorobovLevel

/-!
# E7 / Lemma 10.1 `lem:barriers-capacity` (capacity of one prime)

For an odd prime `q`, `d = ord_q(2)`, `G = ⟨2⟩ ⊆ F_q^*`, `μ` uniform on `G`,
`M_k(q) = max_r μ^{*k}(r)`. We write `μ^{*k}(r) = #{a ∈ [0,d)^k : Σ 2^{a_i} ≡ r}/d^k` (`conv`), which is
the paper's convolution power since `i ↦ 2^i` is a bijection `[0,d) → G`.

* (a) `M_k ≤ M_3` for `k ≥ 3` (`capacity_a`);
* (b) `M_3 ≤ 1/q + √q/d²` (`capacity_b`);
* (c) with `t = d` (`d` even) or `2d` (`d` odd): if `q ≥ 4t(t^{1/3}+1)` then `M_3 ≤ (8(t^{1/3}+1)²+1)/d²`
  (`capacity_c`, modulo the named input `ShparlinskiL3`);
* (d) always `M_3 ≤ 1/q + (8(t^{1/3}+1)²+1)/d²` (`capacity_d`, modulo `ShparlinskiL3`).
-/

open Finset Complex BigOperators E7.Char E7.Korobov

namespace E7.Capacity

/-- `μ^{*k}(r)` -/
noncomputable def conv (q k : ℕ) (r : ZMod q) : ℝ :=
  ((univ.filter (fun a : Fin k → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card : ℝ) /
    (ordT q : ℝ) ^ k

/-- `M_k(q) = max_r μ^{*k}(r)` -/
noncomputable def M (q k : ℕ) [NeZero q] : ℝ := univ.sup' univ_nonempty (conv q k)

lemma conv_le_M (q k : ℕ) [NeZero q] (r : ZMod q) : conv q k r ≤ M q k :=
  le_sup' (conv q k) (mem_univ r)

lemma M_le_iff (q k : ℕ) [NeZero q] (B : ℝ) : M q k ≤ B ↔ ∀ r, conv q k r ≤ B := by
  unfold M; rw [sup'_le_iff]; simp

/-- one more power: `μ^{*(k+1)}(r) = d⁻¹ Σ_a μ^{*k}(r − 2^a)` -/
lemma conv_succ (q k : ℕ) (hq : Odd q) (r : ZMod q) :
    conv q (k + 1) r = (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), conv q k (r - 2 ^ (a : ℕ)) := by
  have hT : 0 < ordT q := ordT_pos hq
  set T := ordT q
  unfold conv
  have hcard : ((univ.filter (fun a : Fin (k + 1) → Fin T => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card) =
      ∑ a0 : Fin T, (univ.filter (fun b : Fin k → Fin T =>
        (((∑ i, 2 ^ (b i : ℕ) : ℕ)) : ZMod q) = r - 2 ^ (a0 : ℕ))).card := by
    rw [card_eq_sum_card_fiberwise (f := fun a : Fin (k + 1) → Fin T => a 0) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    apply sum_congr rfl; intro a0 _
    apply card_bij (fun a _ => Fin.tail a)
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [← ha.1, ← ha.2, Fin.sum_univ_succ]; push_cast; ring_nf; rfl
    · intro a ha b hb h
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact (Fin.cons_self_tail a).symm.trans ((congrArg₂ Fin.cons (ha.2.trans hb.2.symm) h).trans
        (Fin.cons_self_tail b))
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      refine ⟨Fin.cons a0 b, ?_, Fin.tail_cons _ _⟩
      simp only [mem_filter, mem_univ, true_and, Fin.cons_zero, and_true]
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; push_cast
      rw [show (∑ i : Fin k, (2 : ZMod q) ^ (b i : ℕ)) = (((∑ i, 2 ^ (b i : ℕ) : ℕ)) : ZMod q) by push_cast; rfl, hb]
      ring
  rw [hcard, Nat.cast_sum, sum_div, mul_sum]
  apply sum_congr rfl; intro a0 _
  have hTr : (0:ℝ) < ordT q := by exact_mod_cast hT
  rw [show ((T : ℕ) : ℝ) = (ordT q : ℝ) from rfl, pow_succ]; field_simp; rfl

/-- **10.1 (a)**: `M_{k+1} ≤ M_k`, hence `M_k ≤ M_3` for `k ≥ 3` -/
lemma M_succ_le (q k : ℕ) [NeZero q] (hq : Odd q) : M q (k + 1) ≤ M q k := by
  rw [M_le_iff]; intro r
  rw [conv_succ q k hq r]
  have hT : (0:ℝ) < ordT q := by exact_mod_cast ordT_pos hq
  calc (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), conv q k (r - 2 ^ (a : ℕ))
      ≤ (ordT q : ℝ)⁻¹ * ∑ _a : Fin (ordT q), M q k :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => conv_le_M q k _) (inv_nonneg.mpr hT.le)
    _ = M q k := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem capacity_a (q k : ℕ) [NeZero q] (hq : Odd q) (hk : 3 ≤ k) : M q k ≤ M q 3 := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (M_succ_le q n hq).trans ih

lemma count_eq (q k : ℕ) (r : ZMod q) [NeZero q] :
    (univ.filter (fun a : Fin k → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card =
      E7.KorobovLevel.count q (ordT q) k (r.val : ℤ) := by
  unfold E7.KorobovLevel.count
  congr 1; ext a
  simp only [mem_filter, mem_univ, true_and]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sub_eq_zero]

lemma U_eq_S (q : ℕ) (t : ℕ) : E7.KorobovLevel.U q (ordT q) t = S q t 0 := by
  unfold E7.KorobovLevel.U S
  apply sum_congr rfl; intro y _
  congr 1; push_cast; ring

/-- **10.1 (b)**: `M_3(q) ≤ 1/q + √q/d²` -/
theorem capacity_b (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    M q 3 ≤ 1 / q + Real.sqrt q / (ordT q : ℝ) ^ 2 := by
  have hqodd : Odd q := hq.out.odd_of_ne_two hq2
  have hq0 : 0 < q := hq.out.pos
  have hT : 0 < ordT q := ordT_pos hqodd
  set d := ordT q
  have hdr : (0:ℝ) < d := by exact_mod_cast hT
  have hqr : (0:ℝ) < q := by exact_mod_cast hq0
  rw [M_le_iff]; intro r
  unfold conv
  rw [count_eq]
  set c := E7.KorobovLevel.count q d 3 (r.val : ℤ)
  have hF := E7.KorobovLevel.fourier q d 3 hq0 (r.val : ℤ)
  rw [show range q = range (q - 1 + 1) by congr 1; omega, Finset.sum_range_succ'] at hF
  have hU0 : E7.KorobovLevel.U q d ((0 : ℕ) : ℤ) = d := by
    unfold E7.KorobovLevel.U; simp [ee_zero]
  rw [hU0] at hF
  simp only [Nat.cast_zero, Int.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, mul_one] at hF
  -- the nonzero frequencies
  have hbound : ‖∑ t ∈ range (q - 1), E7.KorobovLevel.U q d ((t + 1 : ℕ) : ℤ) ^ 3 *
      ee (-(((t + 1 : ℕ) : ℝ) * ((r.val : ℤ) : ℝ) / (q : ℝ)))‖ ≤ Real.sqrt q * (q * d) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ t ∈ range (q - 1), ‖E7.KorobovLevel.U q d ((t + 1 : ℕ) : ℤ) ^ 3 *
        ee (-(((t + 1 : ℕ) : ℝ) * ((r.val : ℤ) : ℝ) / (q : ℝ)))‖ ≤
        Real.sqrt q * ‖E7.KorobovLevel.U q d ((t + 1 : ℕ) : ℤ)‖ ^ 2 := by
      intro t ht
      rw [norm_mul, norm_ee, mul_one, norm_pow, pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcop : IsCoprime ((t + 1 : ℕ) : ℤ) q := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have : Nat.Coprime (t + 1) q := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq.out]
          intro h; have := Nat.le_of_dvd (by omega) h; have := mem_range.mp ht; omega
        exact_mod_cast this
      have := norm_S_le q hqodd ((t + 1 : ℕ) : ℤ) hcop 0
      rw [← U_eq_S] at this
      exact_mod_cast this
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hall := E7.KorobovLevel.sum_normSq_U q d hqodd le_rfl
    rw [show range q = range (q - 1 + 1) by congr 1; omega, Finset.sum_range_succ'] at hall
    have h0 : 0 ≤ ‖E7.KorobovLevel.U q d ((0 : ℕ) : ℤ)‖ ^ 2 := by positivity
    linarith
  -- conclude
  have hcount : (q : ℝ) * c ≤ d ^ 3 + Real.sqrt q * (q * d) := by
    have h1 : ((q : ℂ) * c) = ∑ t ∈ range (q - 1), E7.KorobovLevel.U q d ((t + 1 : ℕ) : ℤ) ^ 3 *
        ee (-(((t + 1 : ℕ) : ℝ) * ((r.val : ℤ) : ℝ) / (q : ℝ))) + (d : ℂ) ^ 3 := by
      rw [hF]
    have h2 : ((q : ℂ) * c - (d : ℂ) ^ 3) = (((q : ℝ) * c - (d : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (q : ℝ) * c - (d : ℝ) ^ 3 ≤ ‖(q : ℂ) * c - (d : ℂ) ^ 3‖ := by
      rw [h2, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    rw [h1, add_sub_cancel_right] at h3
    linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (1 / (q : ℝ) + Real.sqrt q / (d : ℝ) ^ 2) * (d : ℝ) ^ 3 = (d ^ 3 + Real.sqrt q * (q * d)) / q := by
    field_simp
  rw [e, le_div_iff₀ hqr]
  linarith

/-! ### (c), (d): the Shkredov–Vyugin input -/

/-- **named input** (Shparlinski 2013, Lemma 3 with `m = 2`, from Shkredov–Vyugin 2012, Cor. 1.2),
as quoted in the paper: for a subgroup `G'` of `F_q^*` of order `t` with `q ≥ 4t(t^{1/3}+1)` and
distinct `b₁, b₂ ∈ F_q^*`, `|(G'+b₁) ∩ (G'+b₂)| ≤ 8(t^{1/3}+1)²`. (A subgroup of `F_q^*` is a finite
subset of `F_q` not containing `0`, containing `1` and closed under multiplication.) -/
def ShparlinskiL3 : Prop :=
  ∀ q : ℕ, q.Prime → ∀ Gp : Finset (ZMod q), (0 : ZMod q) ∉ Gp → (1 : ZMod q) ∈ Gp →
    (∀ x ∈ Gp, ∀ y ∈ Gp, x * y ∈ Gp) →
    4 * (Gp.card : ℝ) * ((Gp.card : ℝ) ^ (1 / 3 : ℝ) + 1) ≤ q →
    ∀ b₁ b₂ : ZMod q, b₁ ≠ 0 → b₂ ≠ 0 → b₁ ≠ b₂ →
      (((Gp.image (· + b₁)) ∩ (Gp.image (· + b₂))).card : ℝ) ≤ 8 * ((Gp.card : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2

/-- `t = d` for even `d`, `t = 2d` for odd `d` -/
noncomputable def tq (q : ℕ) : ℕ := if Even (ordT q) then ordT q else 2 * ordT q

section
variable (q : ℕ) [hq : Fact q.Prime]

/-- `G = ⟨2⟩` -/
noncomputable def Gset : Finset (ZMod q) := (range (ordT q)).image (fun i => (2 : ZMod q) ^ i)

/-- `G' = G ∪ (−G)` -/
noncomputable def Gp : Finset (ZMod q) := Gset q ∪ (Gset q).image (fun x => -x)

variable {q}

lemma pow_inj' (hq2 : q ≠ 2) {i j : ℕ} (hi : i < ordT q) (hj : j < ordT q)
    (h : (2 : ZMod q) ^ i = 2 ^ j) : i = j := by
  apply pow_inj (hq.out.odd_of_ne_two hq2) hi hj
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h, sub_self]

lemma card_Gset (hq2 : q ≠ 2) : (Gset q).card = ordT q := by
  unfold Gset
  rw [card_image_of_injOn (fun a ha b hb h => pow_inj' hq2 (mem_range.mp ha) (mem_range.mp hb) h), card_range]

lemma mem_Gset_pow (n : ℕ) (hq2 : q ≠ 2) : (2 : ZMod q) ^ n ∈ Gset q := by
  have hT : 0 < ordT q := ordT_pos (hq.out.odd_of_ne_two hq2)
  unfold Gset
  rw [mem_image]
  exact ⟨n % ordT q, mem_range.mpr (Nat.mod_lt _ hT), pow_mod_orderOf _ _⟩

lemma mem_Gset_iff (hq2 : q ≠ 2) (x : ZMod q) : x ∈ Gset q ↔ ∃ n, x = (2 : ZMod q) ^ n := by
  constructor
  · intro hx; unfold Gset at hx; rw [mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx; exact ⟨i, rfl⟩
  · rintro ⟨n, rfl⟩; exact mem_Gset_pow n hq2

lemma neg_one_mem_of_even (hq2 : q ≠ 2) (he : Even (ordT q)) : (-1 : ZMod q) ∈ Gset q := by
  have hT : 0 < ordT q := ordT_pos (hq.out.odd_of_ne_two hq2)
  obtain ⟨m, hm⟩ := he
  have hm' : orderOf (2 : ZMod q) = m + m := hm
  have hm0 : 0 < m := by omega
  have hsq : ((2 : ZMod q) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = ordT q by omega]; exact two_pow_ordT q
  have hne : (2 : ZMod q) ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have : (2 : ZMod q) ^ m = -1 := by
    have h2 : ((2 : ZMod q) ^ m - 1) * ((2 : ZMod q) ^ m + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  rw [← this]; exact mem_Gset_pow m hq2

lemma two_ne_zero' (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := (isUnit_two (hq.out.odd_of_ne_two hq2)).ne_zero

lemma neg_one_not_mem_of_odd (hq2 : q ≠ 2) (ho : ¬ Even (ordT q)) : (-1 : ZMod q) ∉ Gset q := by
  intro h
  rw [mem_Gset_iff hq2] at h
  obtain ⟨n, hn⟩ := h
  have h1 : ((-1 : ZMod q)) ^ ordT q = 1 := by
    rw [hn, ← pow_mul, mul_comm, pow_mul, two_pow_ordT, one_pow]
  rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h1
  have : (2 : ZMod q) = 0 := by linear_combination -h1
  exact two_ne_zero' hq2 this

lemma mem_Gp_iff (hq2 : q ≠ 2) (x : ZMod q) : x ∈ Gp q ↔ ∃ n, x = 2 ^ n ∨ x = -2 ^ n := by
  unfold Gp; rw [mem_union, mem_image, mem_Gset_iff hq2]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨n, Or.inl rfl⟩
    · rw [mem_Gset_iff hq2] at hy; obtain ⟨n, rfl⟩ := hy; exact ⟨n, Or.inr rfl⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨2 ^ n, mem_Gset_pow n hq2, rfl⟩

lemma Gp_mul (hq2 : q ≠ 2) : ∀ x ∈ Gp q, ∀ y ∈ Gp q, x * y ∈ Gp q := by
  intro x hx y hy
  rw [mem_Gp_iff hq2] at hx hy ⊢
  obtain ⟨a, rfl | rfl⟩ := hx <;> obtain ⟨b, rfl | rfl⟩ := hy
  · exact ⟨a + b, Or.inl (pow_add _ _ _).symm⟩
  · exact ⟨a + b, Or.inr (by rw [pow_add]; ring)⟩
  · exact ⟨a + b, Or.inr (by rw [pow_add]; ring)⟩
  · exact ⟨a + b, Or.inl (by rw [pow_add]; ring)⟩

lemma one_mem_Gp (hq2 : q ≠ 2) : (1 : ZMod q) ∈ Gp q := (mem_Gp_iff hq2 1).mpr ⟨0, Or.inl (pow_zero _).symm⟩

lemma zero_not_mem_Gp (hq2 : q ≠ 2) : (0 : ZMod q) ∉ Gp q := by
  rw [mem_Gp_iff hq2]; rintro ⟨n, h | h⟩
  · exact pow_ne_zero n (two_ne_zero' hq2) h.symm
  · exact pow_ne_zero n (two_ne_zero' hq2) (neg_eq_zero.mp h.symm)

lemma neg_mem_Gp (hq2 : q ≠ 2) (x : ZMod q) (hx : x ∈ Gp q) : -x ∈ Gp q := by
  rw [mem_Gp_iff hq2] at hx ⊢
  obtain ⟨n, rfl | rfl⟩ := hx
  · exact ⟨n, Or.inr rfl⟩
  · exact ⟨n, Or.inl (neg_neg _)⟩

lemma card_Gp (hq2 : q ≠ 2) : (Gp q).card = tq q := by
  unfold tq
  split_ifs with he
  · have hsub : (Gset q).image (fun x => -x) ⊆ Gset q := by
      intro y hy
      rw [mem_image] at hy; obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_Gset_iff hq2] at hx ⊢
      obtain ⟨n, rfl⟩ := hx
      have h1 := neg_one_mem_of_even hq2 he
      rw [mem_Gset_iff hq2] at h1
      obtain ⟨m, hm⟩ := h1
      exact ⟨m + n, by rw [pow_add, ← hm]; ring⟩
    unfold Gp; rw [union_eq_left.mpr hsub, card_Gset hq2]
  · have hdisj : Disjoint (Gset q) ((Gset q).image (fun x => -x)) := by
      rw [disjoint_left]
      intro x hx hx'
      rw [mem_image] at hx'; obtain ⟨y, hy, hyx⟩ := hx'
      rw [mem_Gset_iff hq2] at hx hy
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      apply neg_one_not_mem_of_odd hq2 he
      rw [mem_Gset_iff hq2]
      refine ⟨a + (ordT q - b % ordT q), ?_⟩
      have hT : 0 < ordT q := ordT_pos (hq.out.odd_of_ne_two hq2)
      have hb : (2 : ZMod q) ^ (b % ordT q) * 2 ^ (ordT q - b % ordT q) = 1 := by
        rw [← pow_add, show b % ordT q + (ordT q - b % ordT q) = ordT q by
          have := Nat.mod_lt b hT; omega]; exact two_pow_ordT q
      have hb' : (2 : ZMod q) ^ b = 2 ^ (b % ordT q) := (pow_mod_orderOf _ _).symm
      rw [pow_add, ← hyx, hb']
      linear_combination hb
    unfold Gp
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective, card_Gset hq2]; ring

lemma pow_mem_Gp (hq2 : q ≠ 2) (n : ℕ) : (2 : ZMod q) ^ n ∈ Gp q := (mem_Gp_iff hq2 _).mpr ⟨n, Or.inl rfl⟩

lemma cast_sum_two (a : Fin 2 → Fin (ordT q)) :
    (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = 2 ^ (a 0 : ℕ) + 2 ^ (a 1 : ℕ) := by
  rw [Fin.sum_univ_two]; push_cast; rfl

/-- pairs with a nonzero sum `c` (via the input) -/
lemma pairs_le (hSV : ShparlinskiL3) (hq2 : q ≠ 2)
    (hqt : 4 * (tq q : ℝ) * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ≤ q) (c : ZMod q) (hc : c ≠ 0) :
    ((univ.filter (fun a : Fin 2 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = c)).card : ℝ) ≤
      8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 := by
  set b : ZMod q := if 1 + c = 0 then 2 else 1
  have hb0 : b ≠ 0 := by
    simp only [b]; split_ifs
    · exact two_ne_zero' hq2
    · exact one_ne_zero
  have hbc : b + c ≠ 0 := by
    simp only [b]; split_ifs with h
    · intro h2; apply one_ne_zero (α := ZMod q); linear_combination h2 - h
    · exact h
  have hne : b ≠ b + c := fun h => hc (by linear_combination -h)
  have hinput := hSV q hq.out (Gp q) (zero_not_mem_Gp hq2) (one_mem_Gp hq2) (Gp_mul hq2)
    (by rw [card_Gp hq2]; exact hqt) b (b + c) hb0 hbc hne
  rw [card_Gp hq2] at hinput
  refine le_trans ?_ hinput
  have : (univ.filter (fun a : Fin 2 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = c)).card ≤
      (((Gp q).image (· + b)) ∩ ((Gp q).image (· + (b + c)))).card := by
    apply card_le_card_of_injOn (fun a => (2 : ZMod q) ^ (a 0 : ℕ) + b)
    · intro a ha
      rw [mem_coe, mem_filter, cast_sum_two] at ha
      rw [mem_coe, mem_inter, mem_image, mem_image]
      refine ⟨⟨_, pow_mem_Gp hq2 _, rfl⟩, ⟨-(2 ^ (a 1 : ℕ)), neg_mem_Gp hq2 _ (pow_mem_Gp hq2 _), ?_⟩⟩
      linear_combination -ha.2
    · intro a ha a' ha' h
      rw [mem_coe, mem_filter, cast_sum_two] at ha ha'
      simp only at h
      have h0 : (2 : ZMod q) ^ (a 0 : ℕ) = 2 ^ (a' 0 : ℕ) := by linear_combination h
      have e0 : a 0 = a' 0 := Fin.ext (pow_inj' hq2 (a 0).isLt (a' 0).isLt h0)
      have h1 : (2 : ZMod q) ^ (a 1 : ℕ) = 2 ^ (a' 1 : ℕ) := by linear_combination ha.2 - ha'.2 - h0
      have e1 : a 1 = a' 1 := Fin.ext (pow_inj' hq2 (a 1).isLt (a' 1).isLt h1)
      funext i; fin_cases i
      · exact e0
      · exact e1
  exact_mod_cast this

/-- pairs with sum `0`: at most `d` -/
lemma pairs_zero (hq2 : q ≠ 2) :
    (univ.filter (fun a : Fin 2 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = 0)).card ≤ ordT q := by
  calc _ ≤ (univ : Finset (Fin (ordT q))).card := by
        apply card_le_card_of_injOn (fun a => a 0)
        · intro a _; exact mem_coe.mpr (mem_univ _)
        · intro a ha a' ha' h
          rw [mem_coe, mem_filter, cast_sum_two] at ha ha'
          simp only at h
          have h1 : (2 : ZMod q) ^ (a 1 : ℕ) = 2 ^ (a' 1 : ℕ) := by
            rw [h] at ha; linear_combination ha.2 - ha'.2
          have e1 : a 1 = a' 1 := Fin.ext (pow_inj' hq2 (a 1).isLt (a' 1).isLt h1)
          funext i; fin_cases i
          · exact h
          · exact e1
    _ = ordT q := by rw [card_univ, Fintype.card_fin]

/-- **10.1 (c)** (modulo `ShparlinskiL3`) -/
theorem capacity_c (hSV : ShparlinskiL3) (hq2 : q ≠ 2)
    (hqt : 4 * (tq q : ℝ) * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ≤ q) :
    M q 3 ≤ (8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 + 1) / (ordT q : ℝ) ^ 2 := by
  have hqodd : Odd q := hq.out.odd_of_ne_two hq2
  have hT : 0 < ordT q := ordT_pos hqodd
  have hdr : (0:ℝ) < ordT q := by exact_mod_cast hT
  set B := 8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2
  rw [M_le_iff]; intro r
  rw [conv_succ q 2 hqodd r]
  have h2 : ∀ c : ZMod q, conv q 2 c ≤ B / (ordT q : ℝ) ^ 2 + (if c = 0 then 1 / (ordT q : ℝ) else 0) := by
    intro c
    have hB0 : 0 ≤ B := by positivity
    unfold conv
    split_ifs with hc
    · subst hc
      have := pairs_zero hq2 (q := q)
      have h' : ((univ.filter (fun a : Fin 2 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = 0)).card : ℝ)
          ≤ ordT q := by exact_mod_cast this
      calc _ ≤ (ordT q : ℝ) / (ordT q : ℝ) ^ 2 := div_le_div_of_nonneg_right h' (by positivity)
        _ = 1 / (ordT q : ℝ) := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [add_zero]
      exact div_le_div_of_nonneg_right (pairs_le hSV hq2 hqt c hc) (by positivity)
  have hone : ((univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card : ℝ) ≤ 1 := by
    have : (univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha a' ha'
      simp only [mem_filter, mem_univ, true_and] at ha ha'
      exact Fin.ext (pow_inj' hq2 a.isLt a'.isLt (by linear_combination ha' - ha))
    exact_mod_cast this
  calc (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), conv q 2 (r - 2 ^ (a : ℕ))
      ≤ (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), (B / (ordT q : ℝ) ^ 2 +
          (if r - 2 ^ (a : ℕ) = 0 then 1 / (ordT q : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h2 _) (by positivity)
    _ = (ordT q : ℝ)⁻¹ * (ordT q * (B / (ordT q : ℝ) ^ 2) +
          ((univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card : ℝ) * (1 / (ordT q : ℝ))) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter, sum_const,
          nsmul_eq_mul]
    _ ≤ (ordT q : ℝ)⁻¹ * (ordT q * (B / (ordT q : ℝ) ^ 2) + 1 * (1 / (ordT q : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hone (show (0:ℝ) ≤ 1 / (ordT q : ℝ) by positivity)
        linarith
    _ = (B + 1) / (ordT q : ℝ) ^ 2 := by field_simp

/-- **10.1 (d)** (modulo `ShparlinskiL3`): `M_3 ≤ 1/q + (8(t^{1/3}+1)²+1)/d²` always -/
theorem capacity_d (hSV : ShparlinskiL3) (hq2 : q ≠ 2) :
    M q 3 ≤ 1 / q + (8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 + 1) / (ordT q : ℝ) ^ 2 := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq.out.pos
  have hdr : (0:ℝ) < ordT q := by exact_mod_cast ordT_pos (hq.out.odd_of_ne_two hq2)
  set u := (tq q : ℝ) ^ (1 / 3 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hqt : 4 * (tq q : ℝ) * (u + 1) ≤ q
  · have := capacity_c hSV hq2 hqt
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  · push_neg at hqt
    have hb := capacity_b q hq2
    have ht : (tq q : ℝ) = u ^ 3 := by
      simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hsq : Real.sqrt q ≤ 8 * (u + 1) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (q : ℝ) < 4 * u ^ 3 * (u + 1) := by rw [← ht]; exact hqt
      nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 2]
    have : Real.sqrt q / (ordT q : ℝ) ^ 2 ≤ (8 * (u + 1) ^ 2 + 1) / (ordT q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

end

end E7.Capacity
