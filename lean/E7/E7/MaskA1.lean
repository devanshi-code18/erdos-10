import E7.MaskBalls

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (a): deterministic part

* `wt s` = number of binary ones (`s.bitIndices.length`).
* `carry_bound`: `s < 2^L`, `wt s ≤ k ≤ L` ⇒ `s + 2^{L−k} ≤ 2^L` ("carry to binary").
* `cast_mem_B`: `s < 2^L`, `wt s ≤ k` ⇒ `(s : ℤ/2^Lℤ) ∈ B_k`.
* `card_B_le`: `|B_t| ≤ C(2L+t, t)` (stars and bars), and `card_B_R`: `|B_{⌊L/64⌋}| ≤ 2^{10⌊L/64⌋}`.
* `rad L`: a minimizer `r` of `log|B_t| − 14t` over `0 ≤ t ≤ ⌊L/64⌋`; `rad_gt`: `2r > ⌊L/64⌋`;
  `rad_inner`: `|B_{r−k}|/|B_r| ≥ e^{−14k}` (eq:barriers-inner with `D = 14`).
* `exception_of_inner`: if `n ∈ [N − N/2^{k+2}, N)` has `n − c ∈ B_{r−k}`, then every `p = n − s` with
  `wt s ≤ k` lies in the band `[N/2^{k+3}, N)` and has `p − c ∈ B_r`.
-/

open Finset
open scoped Pointwise

namespace E7.Mask

/-- binary weight -/
def wt (s : ℕ) : ℕ := s.bitIndices.length

lemma sum_two_pow_le (L : ℕ) : ∀ (k : ℕ) (T : Finset ℕ), T ⊆ range L → T.card ≤ k → k ≤ L →
    ∑ i ∈ T, 2 ^ i + 2 ^ (L - k) ≤ 2 ^ L := by
  induction L with
  | zero =>
    intro k T hT hk hkL
    have : T = ∅ := by
      ext x; simp only [notMem_empty, iff_false]; intro hx; have := hT hx; simp at this
    subst this; simp at hkL ⊢
  | succ L ih =>
    intro k T hT hk hkL
    by_cases hL : L ∈ T
    · have hk1 : 1 ≤ k := by
        have := card_pos.mpr ⟨L, hL⟩; omega
      have hT' : T.erase L ⊆ range L := by
        intro x hx
        have hx1 := hT (mem_of_mem_erase hx)
        have hx2 := ne_of_mem_erase hx
        rw [mem_range] at hx1 ⊢; omega
      have := ih (k - 1) (T.erase L) hT' (by rw [card_erase_of_mem hL]; omega) (by omega)
      rw [← add_sum_erase T _ hL]
      have e : L + 1 - k = L - (k - 1) := by omega
      rw [e, pow_succ]; omega
    · have hT' : T ⊆ range L := by
        intro x hx
        have hx1 := hT hx
        rw [mem_range] at hx1 ⊢
        have : x ≠ L := fun h => hL (h ▸ hx)
        omega
      by_cases hkL' : k ≤ L
      · have := ih k T hT' hk hkL'
        have h2 : 2 ^ (L + 1 - k) = 2 * 2 ^ (L - k) := by
          rw [show L + 1 - k = (L - k) + 1 by omega, pow_succ]; ring
        have h3 : 2 ^ (L - k) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [h2, pow_succ]; omega
      · have hk' : k = L + 1 := by omega
        have hcard : T.card ≤ L := by
          have := card_le_card hT'; simpa using this
        have := ih L T hT' hcard le_rfl
        simp only [Nat.sub_self, pow_zero] at this
        rw [hk', Nat.sub_self, pow_zero, pow_succ]; omega

lemma bitIndices_lt {s L : ℕ} (hs : s < 2 ^ L) : ∀ i ∈ s.bitIndices, i < L := by
  intro i hi
  have := Nat.two_pow_le_of_mem_bitIndices hi
  by_contra h
  have : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **carry to binary**: `s ≤ 2^L − 2^{L−k}` -/
theorem carry_bound (L k s : ℕ) (hs : s < 2 ^ L) (hw : wt s ≤ k) (hkL : k ≤ L) : s + 2 ^ (L - k) ≤ 2 ^ L := by
  set T := s.bitIndices.toFinset
  have hsum : ∑ i ∈ T, 2 ^ i = s := by
    rw [List.sum_toFinset _ Nat.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices s
  have hT : T ⊆ range L := by
    intro i hi; rw [List.mem_toFinset] at hi; exact mem_range.mpr (bitIndices_lt hs i hi)
  have hcard : T.card ≤ k := by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup]; exact hw
  have := sum_two_pow_le L k T hT hcard hkL
  rwa [hsum] at this

/-- a sum of at most `t` powers `2^a`, `a < L`, lies in `B_t` -/
lemma list_sum_mem_B (N L : ℕ) : ∀ (l : List ℕ), (∀ a ∈ l, a < L) →
    ((l.map (fun a => (2 : ZMod N) ^ a)).sum) ∈ B N L l.length
  | [], _ => by simp [B]
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := list_sum_mem_B N L l (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 : (2 : ZMod N) ^ a ∈ gens N L := pow_mem_gens N L a (h a (List.mem_cons_self))
    have := B_add N L l.length 1 (mem_add.mpr ⟨_, h1, _, gens_mem_B1 N L _ h2, rfl⟩)
    rw [add_comm l.length 1, add_comm] at this
    convert this using 1; ring

theorem cast_mem_B (L k s : ℕ) (hs : s < 2 ^ L) (hw : wt s ≤ k) : (s : ZMod (2 ^ L)) ∈ B (2 ^ L) L k := by
  have h := list_sum_mem_B (2 ^ L) L s.bitIndices (bitIndices_lt hs)
  have e : ((s.bitIndices.map (fun a => (2 : ZMod (2 ^ L)) ^ a)).sum) = (s : ZMod (2 ^ L)) := by
    conv_rhs => rw [← Nat.sum_map_two_pow_bitIndices s]
    push_cast [Nat.cast_list_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro a _; simp
  rw [e] at h
  exact B_mono _ _ hw h

/-! ### counting -/

/-- the `2L+1` symbols `0, ±2^a` -/
def sym (N L : ℕ) (i : Fin (2 * L + 1)) : ZMod N :=
  if (i : ℕ) = 0 then 0 else if (i : ℕ) ≤ L then (2 : ZMod N) ^ ((i : ℕ) - 1) else -(2 : ZMod N) ^ ((i : ℕ) - 1 - L)

lemma gens_eq_sym (N L : ℕ) (g : ZMod N) (hg : g ∈ gens N L) : ∃ i, sym N L i = g := by
  simp only [gens, mem_union, mem_image, mem_range] at hg
  rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · refine ⟨⟨a + 1, by omega⟩, ?_⟩; simp [sym]; intro h; omega
  · refine ⟨⟨a + 1 + L, by omega⟩, ?_⟩; simp [sym]

lemma B_sub_image (N L : ℕ) : ∀ t, B N L t ⊆
    (univ : Finset (Sym (Fin (2 * L + 1)) t)).image (fun m : Sym (Fin (2 * L + 1)) t => (m.1.map (sym N L)).sum)
  | 0 => by
    intro x hx; simp [B] at hx; subst hx
    rw [mem_image]; exact ⟨Sym.nil, mem_univ _, rfl⟩
  | t + 1 => by
    intro x hx
    simp only [B, mem_union] at hx
    rw [mem_image]
    rcases hx with hx | hx
    · obtain ⟨m, _, hm⟩ := mem_image.mp (B_sub_image N L t hx)
      refine ⟨Sym.cons ⟨0, by omega⟩ m, mem_univ _, ?_⟩
      rw [← hm]; simp [Sym.cons, sym]
    · obtain ⟨y, hy, g, hg, rfl⟩ := mem_add.mp hx
      obtain ⟨m, _, hm⟩ := mem_image.mp (B_sub_image N L t hy)
      obtain ⟨i, hi⟩ := gens_eq_sym N L g hg
      refine ⟨Sym.cons i m, mem_univ _, ?_⟩
      rw [← hm, ← hi]; simp [Sym.cons]; ring

/-- **stars and bars**: `|B_t| ≤ C(2L+t, t)` -/
theorem card_B_le (N L t : ℕ) : (B N L t).card ≤ (2 * L + t).choose t := by
  calc (B N L t).card ≤ _ := card_le_card (B_sub_image N L t)
    _ ≤ (univ : Finset (Sym (Fin (2 * L + 1)) t)).card := card_image_le
    _ = (2 * L + t).choose t := by
        rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]; congr 1; omega

lemma choose_le_exp (n r : ℕ) (hr : 0 < r) : ((n.choose r : ℕ) : ℝ) ≤ (Real.exp 1 * n / r) ^ r := by
  have h1 : ((n.choose r : ℕ) : ℝ) ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
  have h2 : (r : ℝ) ^ r / r.factorial ≤ Real.exp r := Real.pow_div_factorial_le_exp (x := (r : ℝ)) (by positivity) r
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  rw [div_le_iff₀ hf] at h2
  have : (n : ℝ) ^ r / r.factorial ≤ (n : ℝ) ^ r * Real.exp r / (r : ℝ) ^ r := by
    rw [div_le_div_iff₀ hf hrr]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) r]
  refine h1.trans (this.trans (le_of_eq ?_))
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]; field_simp

/-- `|B_R| ≤ 2^{10R}` for `R = ⌊L/64⌋` -/
theorem card_B_R (N L : ℕ) : (B N L (L / 64)).card ≤ 2 ^ (10 * (L / 64)) := by
  set R := L / 64
  rcases Nat.eq_zero_or_pos R with hR | hR
  · rw [hR]; simp [B]
  have h1 := card_B_le N L R
  have hL : L < 64 * (R + 1) := by omega
  have h2 : (((2 * L + R).choose R : ℕ) : ℝ) ≤ (Real.exp 1 * (2 * L + R : ℕ) / R) ^ R := choose_le_exp _ _ hR
  have h3 : Real.exp 1 * ((2 * L + R : ℕ) : ℝ) / R ≤ 2 ^ 10 := by
    have hRr : (0 : ℝ) < R := by exact_mod_cast hR
    rw [div_le_iff₀ hRr]
    have he := Real.exp_one_lt_d9
    have : ((2 * L + R : ℕ) : ℝ) ≤ 257 * R := by
      have : 2 * L + R ≤ 257 * R := by omega
      exact_mod_cast this
    have : (0:ℝ) ≤ ((2 * L + R : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.exp_pos 1]
  have h4 : (Real.exp 1 * ((2 * L + R : ℕ) : ℝ) / R) ^ R ≤ (2 ^ 10 : ℝ) ^ R :=
    pow_le_pow_left₀ (by positivity) h3 R
  have : (((B N L R).card : ℕ) : ℝ) ≤ ((2 ^ (10 * R) : ℕ) : ℝ) := by
    calc (((B N L R).card : ℕ) : ℝ) ≤ (((2 * L + R).choose R : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2.trans h4
      _ = ((2 ^ (10 * R) : ℕ) : ℝ) := by push_cast; rw [← pow_mul]
  exact_mod_cast this

/-! ### the radius -/

lemma card_B_pos (N L t : ℕ) : 0 < (B N L t).card := card_pos.mpr ⟨0, zero_mem_B N L t⟩

lemma exists_rad (N L : ℕ) : ∃ r ∈ range (L / 64 + 1), ∀ t ∈ range (L / 64 + 1),
    Real.log (B N L r).card - 14 * r ≤ Real.log (B N L t).card - 14 * t :=
  exists_min_image _ _ ⟨0, by simp⟩

/-- the radius at modulus `N` -/
noncomputable def rad (N L : ℕ) : ℕ := (exists_rad N L).choose

lemma rad_le (N L : ℕ) : rad N L ≤ L / 64 := by
  have := (exists_rad N L).choose_spec.1; rw [mem_range] at this; unfold rad; omega

lemma rad_min (N L : ℕ) (t : ℕ) (ht : t ≤ L / 64) :
    Real.log (B N L (rad N L)).card - 14 * (rad N L) ≤ Real.log (B N L t).card - 14 * t :=
  (exists_rad N L).choose_spec.2 t (mem_range.mpr (by omega))

/-- `2r > R` (for `R ≥ 1`) -/
theorem rad_gt (N L : ℕ) (hR : 1 ≤ L / 64) : L / 64 < 2 * rad N L := by
  by_contra h
  push_neg at h
  set R := L / 64
  set r := rad N L
  have hm := rad_min N L R le_rfl
  have hBR := card_B_R N L
  have hlogR : Real.log (B N L R).card ≤ 10 * R * Real.log 2 := by
    have : ((B N L R).card : ℝ) ≤ (2 : ℝ) ^ (10 * R) := by exact_mod_cast hBR
    calc Real.log (B N L R).card ≤ Real.log ((2 : ℝ) ^ (10 * R)) :=
          Real.log_le_log (by exact_mod_cast card_B_pos N L R) this
      _ = 10 * R * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlogr : 0 ≤ Real.log (B N L r).card := Real.log_nonneg (by exact_mod_cast card_B_pos N L r)
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr' : (2 * r : ℝ) ≤ R := by exact_mod_cast h
  nlinarith

/-- eq:barriers-inner with `D = 14` -/
theorem rad_inner (N L k : ℕ) (hk : k ≤ rad N L) :
    Real.exp (-(14 * k)) ≤ ((B N L (rad N L - k)).card : ℝ) / (B N L (rad N L)).card :=
  inner_ball N L 14 (L / 64) (rad N L) (rad_le N L) (fun t ht => rad_min N L t ht) k hk

/-! ### inner-ball points are exceptions -/

/-- **exception lemma**: for `n` in the top interval with `n − c ∈ B_{r−k}`, every `p = n − s` with `wt s ≤ k`
lies in the band `[N/2^{k+3}, N)` and has `p − c ∈ B_r` -/
theorem exception_of_inner (L k r n s : ℕ) (c : ZMod (2 ^ L)) (hkL : k + 3 ≤ L) (hkr : k ≤ r)
    (hn1 : 2 ^ L - 2 ^ L / 2 ^ (k + 2) ≤ n) (hn2 : n < 2 ^ L)
    (hinner : (n : ZMod (2 ^ L)) - c ∈ B (2 ^ L) L (r - k)) (hs : s ≤ n) (hw : wt s ≤ k) :
    2 ^ L / 2 ^ (k + 3) ≤ n - s ∧ n - s < 2 ^ L ∧ ((n - s : ℕ) : ZMod (2 ^ L)) - c ∈ B (2 ^ L) L r := by
  have hsL : s < 2 ^ L := lt_of_le_of_lt hs hn2
  have hcarry := carry_bound L k s hsL hw (by omega)
  obtain ⟨a, ha⟩ : ∃ a, L = k + 3 + a := ⟨L - k - 3, by omega⟩
  have e1 : 2 ^ L / 2 ^ (k + 2) = 2 * 2 ^ a := by
    rw [ha, show k + 3 + a = (k + 2) + (a + 1) by omega, pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ]
    ring
  have e2 : 2 ^ L / 2 ^ (k + 3) = 2 ^ a := by
    rw [ha, pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  have e3 : 2 ^ (L - k) = 8 * 2 ^ a := by
    rw [show L - k = 3 + a by omega, pow_add]; norm_num
  refine ⟨?_, by omega, ?_⟩
  · rw [e2]; rw [e1] at hn1; omega
  · have hsB := cast_mem_B L k s hsL hw
    have hneg := B_neg (2 ^ L) L k _ hsB
    have := B_add (2 ^ L) L (r - k) k (mem_add.mpr ⟨_, hinner, _, hneg, rfl⟩)
    rw [Nat.sub_add_cancel hkr] at this
    rw [Nat.cast_sub hs]
    convert this using 1; ring

end E7.Mask
