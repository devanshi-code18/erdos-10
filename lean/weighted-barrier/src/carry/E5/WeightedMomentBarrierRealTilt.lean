import E5.WeightedMomentBarrierComplexTilt
import E5.WeightedMomentBarrierCellCount
import E5.WeightedMomentBarrierScaleSums

/-!
# The real absolute tilt variation of a compensated weight

`tiltVariation_of_compensation`: for `c < c_RH`, a compensated weight `w` whose cell system has
the uniform cell count satisfies `TiltVariationBound w`: uniformly for `q = ρ/(1+ρ) ∈ [0.416, 0.584]`,
`Σ_{p < 2^L} |w(p) − 1| log p · ρ^{wt p} ≪ e^{−δL} (1+ρ)^L`.

Route. Only primes in compensation cells contribute (`|w − 1| ≤ 1`). In band `b`, split cells at
level `3j ≤ b`:
* small cells: every element shares its top `m = b − j ≥ 2b/3` bits `k` with a forbidden prime, so
  `k` has at most `6b/25` zeros; a Chernoff tilt `z = 3/4` and `ρ + 3/4 ≤ (112/125)(1+ρ)` give
  `≤ (1+ρ)^b (4/3)^{⌊6b/25⌋} (112/125)^{b − ⌊b/3⌋}` per level, and `(4/3)^{18}(112/125)^{50} < 1`;
* large cells: total length `≪ 2^{b − ⌊b/3⌋} b²` (`long_cells_len_le`), each tilted atom at most
  `(73/125)^b (1+ρ)^b`, and `4·(73/125)^3 < 1`.
Bands are summed with `(1+ρ)^b ≤ (73/125)^{L−b} (1+ρ)^L`; finitely many small bands are trivial.
-/

namespace Erdos10.WeightedBarrier

open Filter Finset Real
open scoped Classical Topology

noncomputable section

namespace RealTiltProof

open CellCountProof

variable {ρ : ℝ}

/-! ### Elementary sums -/

lemma sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

lemma sum_pow_wt_mul (x y : ℝ) (hy : 0 < y) (m : ℕ) :
    ∑ n ∈ range (2 ^ m), x ^ E4.wt n * y ^ (m - E4.wt n) = (x + y) ^ m := by
  have h := sum_pow_wt (x / y) m
  have e : ∀ n ∈ range (2 ^ m), x ^ E4.wt n * y ^ (m - E4.wt n) = y ^ m * (x / y) ^ E4.wt n := by
    intro n hn
    have hw := E4.wt_le m n (mem_range.1 hn)
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hy.ne'), mul_comm (y ^ m), mul_assoc,
      ← pow_add, Nat.sub_add_cancel hw]
  rw [sum_congr rfl e, ← mul_sum, h]
  rw [← mul_pow]
  congr 1
  field_simp
  ring

lemma log_le_of_lt {n L : ℕ} (h : n < 2 ^ L) : Real.log n ≤ L * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hn)
  exact_mod_cast h.le

lemma log_nonneg' (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n

/-! ### The tilt range -/

/-- the hypotheses on `ρ` -/
structure TiltOK (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lo : (416 / 1000 : ℝ) ≤ ρ / (1 + ρ)
  hi : ρ / (1 + ρ) ≤ 584 / 1000

lemma TiltOK.ge_one (h : TiltOK ρ) : 1 ≤ (73 / 125) * (1 + ρ) := by
  have h1 : 0 < 1 + ρ := by linarith [h.pos]
  have := h.lo
  rw [le_div_iff₀ h1] at this
  linarith

lemma TiltOK.rho_le (h : TiltOK ρ) : ρ ≤ (73 / 125) * (1 + ρ) := by
  have h1 : 0 < 1 + ρ := by linarith [h.pos]
  have := h.hi
  rw [div_le_iff₀ h1] at this
  linarith

lemma TiltOK.small (h : TiltOK ρ) : ρ + 3 / 4 ≤ (112 / 125) * (1 + ρ) := by
  have := h.rho_le; linarith

/-- every tilted atom of `b` bits is at most `(73/125)^b (1+ρ)^b` -/
lemma atom_le (h : TiltOK ρ) {b n : ℕ} (hn : n < 2 ^ b) :
    ρ ^ E4.wt n ≤ (73 / 125) ^ b * (1 + ρ) ^ b := by
  have hw := E4.wt_le b n hn
  have h1 : ρ ^ E4.wt n ≤ ((73 / 125) * (1 + ρ)) ^ E4.wt n :=
    pow_le_pow_left₀ h.pos.le h.rho_le _
  have h2 : (1 : ℝ) ≤ ((73 / 125) * (1 + ρ)) ^ (b - E4.wt n) := one_le_pow₀ h.ge_one
  calc ρ ^ E4.wt n ≤ ((73 / 125) * (1 + ρ)) ^ E4.wt n * ((73 / 125) * (1 + ρ)) ^ (b - E4.wt n) := by
        nlinarith [pow_nonneg h.pos.le (E4.wt n)]
    _ = (73 / 125) ^ b * (1 + ρ) ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' hw, mul_pow]

/-- `(1+ρ)^b ≤ (73/125)^{L−b} (1+ρ)^L` -/
lemma band_shift (h : TiltOK ρ) {b L : ℕ} (hb : b ≤ L) :
    (1 + ρ) ^ b ≤ (73 / 125) ^ (L - b) * (1 + ρ) ^ L := by
  have h1 := one_le_pow₀ (n := L - b) h.ge_one
  have e : (1 + ρ) ^ L = (1 + ρ) ^ b * (1 + ρ) ^ (L - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [e, mul_pow] at *
  have : 0 ≤ (1 + ρ) ^ b := pow_nonneg (by linarith [h.pos]) _
  nlinarith

/-! ### Small cells -/

/-- the elements of a cell -/
lemma sum_points_eq (K : Cell) (ρ : ℝ) :
    ∑ n ∈ K.points, ρ ^ E4.wt n = ρ ^ E4.wt K.index * (1 + ρ) ^ K.level := by
  rw [points_eq_map, sum_map, ← sum_pow_wt ρ K.level, mul_sum]
  apply sum_congr rfl
  intro r hr
  simp only [addLeftEmbedding_apply]
  rw [lo_eq, E4.wt_two_pow_mul_add _ _ _ (mem_range.1 hr), pow_add]

/-- a forbidden element bounds the zeros of the prefix -/
lemma zeros_le {c : ℝ} (hc6 : c ≤ 6 / 25) {b : ℕ} {K : Cell} (hK : inBand b K)
    (hf : ∃ p ∈ K.points, p.Prime ∧ forbidden c b p) :
    25 * (b - K.level - E4.wt K.index) ≤ 6 * b := by
  obtain ⟨p, hp, _, hfp⟩ := hf
  obtain ⟨hm, hk⟩ := level_le_and_index_lt hK
  rw [points_eq_map, Finset.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  simp only [addLeftEmbedding_apply] at hfp
  rw [forbidden, lo_eq, E4.wt_two_pow_mul_add _ _ _ (mem_range.1 hr)] at hfp
  have hwr := E4.wt_le _ r (mem_range.1 hr)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (((b - (E4.wt K.index + E4.wt r) : ℕ)) : ℝ) ≤ 6 / 25 * b :=
    hfp.trans (mul_le_mul_of_nonneg_right hc6 hb0)
  have h2 : b - K.level - E4.wt K.index ≤ b - (E4.wt K.index + E4.wt r) := by omega
  have h3 : ((b - K.level - E4.wt K.index : ℕ) : ℝ) ≤ 6 / 25 * b :=
    (Nat.cast_le.2 h2).trans h1
  have h4 : ((25 * (b - K.level - E4.wt K.index) : ℕ) : ℝ) ≤ ((6 * b : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h4

/-- the prefix Chernoff count with tilt `3/4` -/
lemma prefix_tilt (h : TiltOK ρ) (m T : ℕ) :
    ∑ k ∈ (range (2 ^ m)).filter (fun k => m - E4.wt k ≤ T), ρ ^ E4.wt k ≤
      (4 / 3) ^ T * (112 / 125) ^ m * (1 + ρ) ^ m := by
  calc ∑ k ∈ (range (2 ^ m)).filter (fun k => m - E4.wt k ≤ T), ρ ^ E4.wt k
      ≤ ∑ k ∈ (range (2 ^ m)).filter (fun k => m - E4.wt k ≤ T),
          (4 / 3) ^ T * (ρ ^ E4.wt k * (3 / 4) ^ (m - E4.wt k)) := by
        apply sum_le_sum
        intro k hk
        rw [mem_filter] at hk
        have h1 : (1 : ℝ) ≤ (4 / 3) ^ T * (3 / 4) ^ (m - E4.wt k) := by
          have : (4 / 3 : ℝ) ^ (m - E4.wt k) ≤ (4 / 3) ^ T := pow_le_pow_right₀ (by norm_num) hk.2
          have e : (4 / 3 : ℝ) ^ (m - E4.wt k) * (3 / 4) ^ (m - E4.wt k) = 1 := by
            rw [← mul_pow]; norm_num
          have : 0 ≤ (3 / 4 : ℝ) ^ (m - E4.wt k) := by positivity
          nlinarith
        have h0 : 0 ≤ ρ ^ E4.wt k := pow_nonneg h.pos.le _
        nlinarith
    _ ≤ ∑ k ∈ range (2 ^ m), (4 / 3) ^ T * (ρ ^ E4.wt k * (3 / 4) ^ (m - E4.wt k)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun k _ _ => by have := pow_nonneg h.pos.le (E4.wt k); positivity)
    _ = (4 / 3) ^ T * (ρ + 3 / 4) ^ m := by rw [← mul_sum, sum_pow_wt_mul ρ (3 / 4) (by norm_num)]
    _ ≤ (4 / 3) ^ T * ((112 / 125) * (1 + ρ)) ^ m := by
        gcongr
        · linarith [h.pos]
        · exact h.small
    _ = _ := by rw [mul_pow]; ring

/-- the per-level bound for small cells -/
def Ysm (b : ℕ) : ℝ := (4 / 3) ^ (6 * b / 25) * (112 / 125) ^ (b - b / 3)

lemma small_level {c : ℝ} (hc6 : c ≤ 6 / 25) (h : TiltOK ρ) {b : ℕ} {S : Finset Cell}
    (hv : ValidCells c b S) (j : ℕ) (hj : 3 * j ≤ b) :
    ∑ J ∈ S.filter (fun J => J.level = j), ∑ n ∈ J.points, ρ ^ E4.wt n ≤ Ysm b * (1 + ρ) ^ b := by
  set m := b - j
  set Sj := S.filter (fun J => J.level = j)
  set P := (range (2 ^ m)).filter (fun k => m - E4.wt k ≤ 6 * b / 25)
  have hmaps : Set.MapsTo Cell.index (Sj : Set Cell) (P : Set ℕ) := by
    intro J hJ
    rw [mem_coe, mem_filter] at hJ
    have hb := hv.inside J hJ.1
    have hz := zeros_le hc6 hb (hv.touchesForbidden J hJ.1)
    have hk := (level_le_and_index_lt hb).2
    rw [hJ.2] at hz hk
    rw [mem_coe, mem_filter, mem_range]
    exact ⟨hk, by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega⟩
  have hinj : Set.InjOn Cell.index (Sj : Set Cell) := by
    intro J₁ h₁ J₂ h₂ heq
    rw [mem_coe, mem_filter] at h₁ h₂
    exact cell_ext (h₁.2.trans h₂.2.symm) heq
  have hpos : 0 < 1 + ρ := by linarith [h.pos]
  calc ∑ J ∈ Sj, ∑ n ∈ J.points, ρ ^ E4.wt n
      = ∑ J ∈ Sj, ρ ^ E4.wt J.index * (1 + ρ) ^ j := by
        apply sum_congr rfl; intro J hJ
        rw [sum_points_eq, (mem_filter.1 hJ).2]
    _ = (∑ k ∈ Sj.image Cell.index, ρ ^ E4.wt k) * (1 + ρ) ^ j := by
        rw [sum_mul, sum_image (fun x hx y hy hxy => hinj (mem_coe.2 hx) (mem_coe.2 hy) hxy)]
    _ ≤ (∑ k ∈ P, ρ ^ E4.wt k) * (1 + ρ) ^ j := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpos.le _)
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_image] at hk
          obtain ⟨J, hJ, rfl⟩ := hk
          exact hmaps (mem_coe.2 hJ)
        · intro k _ _; exact pow_nonneg h.pos.le _
    _ ≤ ((4 / 3) ^ (6 * b / 25) * (112 / 125) ^ m * (1 + ρ) ^ m) * (1 + ρ) ^ j := by
        gcongr; exact prefix_tilt h m _
    _ ≤ Ysm b * (1 + ρ) ^ b := by
        unfold Ysm
        have hm : b - b / 3 ≤ m := by omega
        have h1 : (112 / 125 : ℝ) ^ m ≤ (112 / 125) ^ (b - b / 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have e : (1 + ρ) ^ m * (1 + ρ) ^ j = (1 + ρ) ^ b := by
          rw [← pow_add]; congr 1; omega
        calc (4 / 3 : ℝ) ^ (6 * b / 25) * (112 / 125) ^ m * (1 + ρ) ^ m * (1 + ρ) ^ j
            = (4 / 3 : ℝ) ^ (6 * b / 25) * (112 / 125) ^ m * ((1 + ρ) ^ m * (1 + ρ) ^ j) := by ring
          _ ≤ (4 / 3 : ℝ) ^ (6 * b / 25) * (112 / 125) ^ (b - b / 3) * ((1 + ρ) ^ m * (1 + ρ) ^ j) := by
              gcongr
          _ = _ := by rw [e]

/-! ### Large cells -/

/-- the large-cell factor -/
def Zlg (b : ℕ) : ℝ := 2 ^ (b - b / 3) * (73 / 125) ^ b

lemma large_cells (h : TiltOK ρ) {c C' : ℝ} (hC' : 0 ≤ C') {b : ℕ} {S : Finset Cell}
    (hv : ValidCells c b S)
    (hcount : ∀ j : ℕ, ((S.filter (fun J => J.level = j)).card : ℝ) * (2:ℝ) ^ (2 * j) ≤
      C' * (bandBase b : ℝ) * (Real.log (bandBase b : ℝ)) ^ 2) :
    ∑ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), ∑ n ∈ J.points, ρ ^ E4.wt n ≤
      2 * C' * (b : ℝ) ^ 2 * Zlg b * (1 + ρ) ^ b := by
  set A := C' * (bandBase b : ℝ) * (Real.log (bandBase b : ℝ)) ^ 2
  have hA : 0 ≤ A := by positivity
  have hlen := long_cells_len_le S hA (by positivity : (0 : ℝ) < 2 ^ (b / 3)) hcount
  have hpt : ∀ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)),
      ∑ n ∈ J.points, ρ ^ E4.wt n ≤ (J.len : ℝ) * ((73 / 125) ^ b * (1 + ρ) ^ b) := by
    intro J hJ
    have hb := hv.inside J (mem_filter.1 hJ).1
    calc ∑ n ∈ J.points, ρ ^ E4.wt n ≤ ∑ n ∈ J.points, (73 / 125 : ℝ) ^ b * (1 + ρ) ^ b := by
          apply sum_le_sum; intro n hn
          apply atom_le h
          have := points_sub_band hb hn
          rw [mem_Ico] at this; exact this.2
      _ = _ := by rw [sum_const, card_points, nsmul_eq_mul]
  have hlog : (Real.log (bandBase b : ℝ)) ^ 2 ≤ (b : ℝ) ^ 2 := by
    have h1 : 0 ≤ Real.log (bandBase b : ℝ) := log_nonneg' _
    have h2 : Real.log (bandBase b : ℝ) ≤ b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · subst hb0; simp [bandBase]
      have : bandBase b < 2 ^ b := by
        unfold bandBase; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := log_le_of_lt this
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    exact pow_le_pow_left₀ h1 h2 2
  have hbase : (bandBase b : ℝ) ≤ 2 ^ b := by
    unfold bandBase; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ∑ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), ∑ n ∈ J.points, ρ ^ E4.wt n
      ≤ ∑ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)),
          (J.len : ℝ) * ((73 / 125) ^ b * (1 + ρ) ^ b) := sum_le_sum hpt
    _ = (∑ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), (J.len : ℝ)) *
          ((73 / 125) ^ b * (1 + ρ) ^ b) := by rw [sum_mul]
    _ ≤ (2 * A / 2 ^ (b / 3)) * ((73 / 125) ^ b * (1 + ρ) ^ b) := by
        apply mul_le_mul_of_nonneg_right hlen
        have := pow_nonneg (show (0 : ℝ) ≤ 1 + ρ by linarith [h.pos]) b
        positivity
    _ ≤ (2 * (C' * 2 ^ b * (b : ℝ) ^ 2) / 2 ^ (b / 3)) * ((73 / 125) ^ b * (1 + ρ) ^ b) := by
        apply mul_le_mul_of_nonneg_right _ (by
          have := pow_nonneg (show (0 : ℝ) ≤ 1 + ρ by linarith [h.pos]) b
          positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc A = C' * (bandBase b : ℝ) * (Real.log (bandBase b : ℝ)) ^ 2 := rfl
          _ ≤ C' * 2 ^ b * (b : ℝ) ^ 2 := by gcongr
    _ = 2 * C' * (b : ℝ) ^ 2 * Zlg b * (1 + ρ) ^ b := by
        unfold Zlg
        have e : (2 : ℝ) ^ b = 2 ^ (b - b / 3) * 2 ^ (b / 3) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        field_simp

/-! ### One band -/

lemma band_bound {c C' : ℝ} (hc6 : c ≤ 6 / 25) (hC' : 0 ≤ C') (h : TiltOK ρ) {b : ℕ}
    {S : Finset Cell} (hv : ValidCells c b S)
    (hcount : ∀ j : ℕ, ((S.filter (fun J => J.level = j)).card : ℝ) * (2:ℝ) ^ (2 * j) ≤
      C' * (bandBase b : ℝ) * (Real.log (bandBase b : ℝ)) ^ 2) :
    ∑ J ∈ S, ∑ n ∈ J.points, ρ ^ E4.wt n ≤
      (((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b) * (1 + ρ) ^ b := by
  set f : Cell → ℝ := fun J => ∑ n ∈ J.points, ρ ^ E4.wt n
  have hf0 : ∀ J, 0 ≤ f J := fun J => sum_nonneg fun n _ => pow_nonneg h.pos.le _
  rw [← sum_filter_add_sum_filter_not S (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ))]
  have hlarge := large_cells h hC' hv hcount
  have hsmall : ∑ J ∈ S.filter (fun J => ¬ (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), f J ≤
      ((b : ℝ) + 1) * Ysm b * (1 + ρ) ^ b := by
    set Ss := S.filter (fun J => ¬ (2 : ℝ) ^ (b / 3) < (J.len : ℝ))
    have hmaps : ∀ J ∈ Ss, J.level ∈ range (b / 3 + 1) := by
      intro J hJ
      rw [mem_filter, not_lt] at hJ
      rw [mem_range, Nat.lt_succ_iff]
      have h2 : ((2 ^ J.level : ℕ) : ℝ) ≤ ((2 ^ (b / 3) : ℕ) : ℝ) := by
        push_cast; simpa [Cell.len] using hJ.2
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by exact_mod_cast h2)
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ range (b / 3 + 1), ∑ J ∈ Ss.filter (fun J => J.level = j), f J
        ≤ ∑ j ∈ range (b / 3 + 1), Ysm b * (1 + ρ) ^ b := by
          apply sum_le_sum
          intro j hj
          have hj3 : 3 * j ≤ b := by rw [mem_range, Nat.lt_succ_iff] at hj; omega
          refine le_trans ?_ (small_level hc6 h hv j hj3)
          apply sum_le_sum_of_subset_of_nonneg
          · intro J hJ
            simp only [Ss, mem_filter] at hJ ⊢
            exact ⟨hJ.1.1, hJ.2⟩
          · intro J _ _; exact hf0 J
      _ = ((b / 3 + 1 : ℕ) : ℝ) * (Ysm b * (1 + ρ) ^ b) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((b : ℝ) + 1) * Ysm b * (1 + ρ) ^ b := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith [h.pos]) _)
          apply mul_le_mul_of_nonneg_right _ (by unfold Ysm; positivity)
          have : b / 3 + 1 ≤ b + 1 := by omega
          exact_mod_cast this
  calc ∑ J ∈ S.filter (fun J => (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), f J +
        ∑ J ∈ S.filter (fun J => ¬ (2 : ℝ) ^ (b / 3) < (J.len : ℝ)), f J
      ≤ 2 * C' * (b : ℝ) ^ 2 * Zlg b * (1 + ρ) ^ b + ((b : ℝ) + 1) * Ysm b * (1 + ρ) ^ b :=
        add_le_add hlarge hsmall
    _ = _ := by ring

/-! ### Exponential bounds -/

lemma root_bound {X K κ : ℝ} {n b : ℕ} (hX : 0 ≤ X) (hn : 0 < n) (hK : 0 < K) (hκ : 0 < κ)
    (h : X ^ n ≤ K * κ ^ b) : X ≤ Real.exp ((Real.log K + b * Real.log κ) / n) := by
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (X ^ n) ≤ Real.log (K * κ ^ b) := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul hK.ne' (by positivity), Real.log_pow] at h1
  have h2 : Real.log X ≤ (Real.log K + b * Real.log κ) / n := by
    rw [le_div_iff₀ hn']; linarith
  calc X = Real.exp (Real.log X) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.2 h2

/-- `κ₁ = (4/3)^18 (112/125)^50 < 1` -/
def κ₁ : ℝ := (4 / 3) ^ 18 * (112 / 125) ^ 50

lemma κ₁_pos : 0 < κ₁ := by unfold κ₁; positivity
lemma κ₁_lt_one : κ₁ < 1 := by unfold κ₁; norm_num

lemma Ysm_pow (b : ℕ) : Ysm b ^ 75 ≤ 1 * κ₁ ^ b := by
  unfold Ysm κ₁
  rw [one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  apply mul_le_mul
  · apply pow_le_pow_right₀ (by norm_num)
    have := Nat.div_mul_le_self (6 * b) 25
    omega
  · apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have := Nat.div_mul_le_self b 3
    omega
  · positivity
  · positivity

/-- `κ₂ = 4 (73/125)^3 < 1` -/
def κ₂ : ℝ := 4 * (73 / 125) ^ 3

lemma κ₂_pos : 0 < κ₂ := by unfold κ₂; positivity
lemma κ₂_lt_one : κ₂ < 1 := by unfold κ₂; norm_num

lemma Zlg_pow (b : ℕ) : Zlg b ^ 3 ≤ 4 * κ₂ ^ b := by
  unfold Zlg κ₂
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, mul_comm 3 b]
  have h1 : (2 : ℝ) ^ ((b - b / 3) * 3) ≤ 2 ^ (2 * b + 2) := by
    apply pow_le_pow_right₀ (by norm_num)
    have := Nat.lt_div_mul_add (a := b) (b := 3) (by norm_num)
    omega
  have e : (2 : ℝ) ^ (2 * b + 2) = 4 * (4 : ℝ) ^ b := by
    rw [pow_add, pow_mul]; norm_num; ring
  calc (2 : ℝ) ^ ((b - b / 3) * 3) * (73 / 125) ^ (b * 3)
      ≤ 2 ^ (2 * b + 2) * (73 / 125) ^ (b * 3) := by gcongr
    _ = 4 * (4 ^ b * (73 / 125) ^ (b * 3)) := by rw [e]; ring

/-! ### The global split -/

lemma variation_split {c : ℝ} {S : ℕ → Finset Cell} {w : Weights} (hw : Compensation c S w)
    {ρ : ℝ} (hρ : 0 < ρ) {L b₀ : ℕ} :
    tiltVariation w L ρ ≤ ∑ p ∈ range (2 ^ b₀), Real.log p * ρ ^ E4.wt p +
      ∑ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n := by
  set g : ℕ → ℝ := fun n => Real.log n * ρ ^ E4.wt n
  have hg : ∀ n, 0 ≤ g n := fun n => mul_nonneg (log_nonneg' n) (pow_nonneg hρ.le _)
  set F := (range (2 ^ L)).filter Nat.Prime
  set T := (Ioc b₀ L).biUnion (fun b => (S b).biUnion Cell.points)
  have hterm : ∀ p ∈ F, |w p - 1| * Real.log p * ρ ^ E4.wt p ≤ g p := by
    intro p hp
    have hb := hw.bounded p (mem_filter.1 hp).2
    have h1 : |w p - 1| ≤ 1 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have := hg p
    simp only [g] at this ⊢
    rw [mul_assoc]
    nlinarith [abs_nonneg (w p - 1)]
  unfold tiltVariation
  rw [← sum_filter_add_sum_filter_not F (fun p => p < 2 ^ b₀)]
  apply add_le_add
  · calc ∑ p ∈ F.filter (fun p => p < 2 ^ b₀), |w p - 1| * Real.log p * ρ ^ E4.wt p
        ≤ ∑ p ∈ F.filter (fun p => p < 2 ^ b₀), g p :=
          sum_le_sum fun p hp => hterm p (mem_filter.1 hp).1
      _ ≤ ∑ p ∈ range (2 ^ b₀), g p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp; rw [mem_filter] at hp; exact mem_range.2 hp.2
          · intro p _ _; exact hg p
  · have hpt : ∀ p ∈ F.filter (fun p => ¬ p < 2 ^ b₀),
        |w p - 1| * Real.log p * ρ ^ E4.wt p ≤ if p ∈ T then g p else 0 := by
      intro p hp
      rw [mem_filter, not_lt] at hp
      split_ifs with hT
      · exact hterm p hp.1
      · have hpF := mem_filter.1 hp.1
        have hw1 : w p = 1 := by
          apply hw.matchesOff p hpF.2
          intro L' J hJ hpJ
          apply hT
          have hb := (hw.valid L').inside J hJ
          have hp' := points_sub_band hb hpJ
          rw [mem_Ico] at hp'
          have hpL := mem_range.1 hpF.1
          have hL'b : b₀ < L' := by
            by_contra hcon
            push_neg at hcon
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hcon
            omega
          have hL'L : L' ≤ L := by
            by_contra hcon
            push_neg at hcon
            have h1 : 2 ^ L ≤ 2 ^ (L' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 2 ^ (L' - 1) ≤ p := by unfold bandBase at hp'; exact hp'.1
            omega
          rw [mem_biUnion]
          exact ⟨L', mem_Ioc.2 ⟨hL'b, hL'L⟩, mem_biUnion.2 ⟨J, hJ, hpJ⟩⟩
        rw [hw1, sub_self, abs_zero, zero_mul, zero_mul]
    calc ∑ p ∈ F.filter (fun p => ¬ p < 2 ^ b₀), |w p - 1| * Real.log p * ρ ^ E4.wt p
        ≤ ∑ p ∈ F.filter (fun p => ¬ p < 2 ^ b₀), (if p ∈ T then g p else 0) := sum_le_sum hpt
      _ = ∑ p ∈ (F.filter (fun p => ¬ p < 2 ^ b₀)).filter (· ∈ T), g p := by
          rw [sum_filter (s := F.filter (fun p => ¬ p < 2 ^ b₀))]
      _ ≤ ∑ p ∈ T, g p := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp; exact (mem_filter.1 hp).2
          · intro p _ _; exact hg p
      _ ≤ ∑ b ∈ Ioc b₀ L, ∑ x ∈ (S b).biUnion Cell.points, g x :=
          sum_biUnion_le_of_nonneg _ _ g hg
      _ ≤ ∑ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, g n :=
          sum_le_sum fun b _ => sum_biUnion_le_of_nonneg _ _ g hg

/-- `D (L+1)^4 ≤ e^{εL}` for large `L` -/
lemma poly_le_exp {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) :
    ∀ᶠ L : ℕ in atTop, D * ((L : ℝ) + 1) ^ 4 ≤ Real.exp (ε * L) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈1920 * D / ε ^ 5⌉₊] with L hL1 hL2
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL' : 1920 * D / ε ^ 5 ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL2)
  have he5 : 0 < ε ^ 5 := by positivity
  have h1 : 1920 * D ≤ ε ^ 5 * L := by rw [div_le_iff₀ he5] at hL'; linarith
  have h2 := Real.pow_div_factorial_le_exp (x := ε * L) (by positivity) 5
  have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf] at h2
  have h3 : ((L : ℝ) + 1) ^ 4 ≤ 16 * (L : ℝ) ^ 4 := by
    have : (L : ℝ) + 1 ≤ 2 * L := by linarith
    calc ((L : ℝ) + 1) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = 16 * (L : ℝ) ^ 4 := by ring
  have hL4 : 0 ≤ (L : ℝ) ^ 4 := by positivity
  calc D * ((L : ℝ) + 1) ^ 4 ≤ D * (16 * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h3 hD
    _ = (1920 * D) * (L : ℝ) ^ 4 / 120 := by ring
    _ ≤ (ε ^ 5 * L) * (L : ℝ) ^ 4 / 120 := by gcongr
    _ = (ε * L) ^ 5 / 120 := by ring
    _ ≤ _ := h2

end RealTiltProof

open RealTiltProof CellCountProof in
set_option maxHeartbeats 1600000 in
/-- **Real absolute tilt variation.** A compensated weight with the uniform cell count has an
exponentially small real absolute tilt variation, uniformly for `q = ρ/(1+ρ) ∈ [0.416, 0.584]`. -/
theorem tiltVariation_of_compensation {c : ℝ} (hc : c < E4.cRH) {S : ℕ → Finset Cell} {w : Weights}
    (hw : Compensation c S w) (hcount : CellCount S) : TiltVariationBound w := by
  have hc6 : c ≤ 6 / 25 := by have := E4.cRH_bounds.2; norm_num at this ⊢; linarith
  obtain ⟨C', hC', hev⟩ := hcount
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 hev
  set δ₁ := -Real.log κ₁ / 75 with hδ₁
  set δ₂ := -Real.log κ₂ / 3 with hδ₂
  set δ₃ := Real.log (125 / 73) with hδ₃
  have hδ₁0 : 0 < δ₁ := by
    have := Real.log_neg κ₁_pos κ₁_lt_one; rw [hδ₁]; linarith
  have hδ₂0 : 0 < δ₂ := by
    have := Real.log_neg κ₂_pos κ₂_lt_one; rw [hδ₂]; linarith
  have hδ₃0 : 0 < δ₃ := Real.log_pos (by norm_num)
  set δ' := min (min δ₁ δ₂) δ₃ with hδ'
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ₁0 hδ₂0) hδ₃0
  have hδ'1 : δ' ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'2 : δ' ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'3 : δ' ≤ δ₃ := min_le_right _ _
  set K₂ := Real.exp (Real.log 4 / 3) with hK₂
  have hK₂0 : 0 < K₂ := Real.exp_pos _
  set D := 1 + 2 * C' * K₂ with hD
  have hD0 : 0 ≤ D := by positivity
  set C₀ := (b₀ : ℝ) * Real.log 2 * (125 / 73) ^ b₀ + 1 with hC₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  -- the exponential bounds
  have hY : ∀ b : ℕ, Ysm b ≤ Real.exp (-δ₁ * b) := by
    intro b
    have h := root_bound (n := 75) (b := b) (by unfold Ysm; positivity) (by norm_num)
      (by norm_num) κ₁_pos (Ysm_pow b)
    refine h.trans (le_of_eq ?_)
    congr 1; rw [Real.log_one, hδ₁]; push_cast; ring
  have hZ : ∀ b : ℕ, Zlg b ≤ K₂ * Real.exp (-δ₂ * b) := by
    intro b
    have h := root_bound (n := 3) (b := b) (by unfold Zlg; positivity) (by norm_num)
      (by norm_num) κ₂_pos (Zlg_pow b)
    refine h.trans (le_of_eq ?_)
    rw [hK₂, ← Real.exp_add]; congr 1; rw [hδ₂]; push_cast; ring
  have h73 : ∀ n : ℕ, (73 / 125 : ℝ) ^ n = Real.exp (-δ₃ * n) := by
    intro n
    rw [hδ₃, show -Real.log (125 / 73) * (n : ℝ) = n * Real.log (73 / 125) by
      rw [show (73 / 125 : ℝ) = (125 / 73)⁻¹ by norm_num, Real.log_inv]; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨δ' / 2, C₀, by linarith, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b₀, poly_le_exp (ε := δ' / 2) (by linarith) hD0] with
    L hLb hLpoly
  intro ρ hρ hq1 hq2
  have h : TiltOK ρ := ⟨hρ, hq1, hq2⟩
  have hpos : 0 < 1 + ρ := by linarith
  have hρL : 0 ≤ (1 + ρ) ^ L := pow_nonneg hpos.le _
  have hsplit := variation_split hw hρ (L := L) (b₀ := b₀)
  -- the small bands
  have hfirst : ∑ p ∈ range (2 ^ b₀), Real.log p * ρ ^ E4.wt p ≤
      (b₀ * Real.log 2 * (125 / 73) ^ b₀) * Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L := by
    calc ∑ p ∈ range (2 ^ b₀), Real.log p * ρ ^ E4.wt p
        ≤ ∑ p ∈ range (2 ^ b₀), (b₀ * Real.log 2) * ρ ^ E4.wt p := by
          apply sum_le_sum; intro p hp
          exact mul_le_mul_of_nonneg_right (log_le_of_lt (mem_range.1 hp)) (pow_nonneg hρ.le _)
      _ = (b₀ * Real.log 2) * (1 + ρ) ^ b₀ := by rw [← mul_sum, sum_pow_wt]
      _ ≤ (b₀ * Real.log 2) * ((73 / 125) ^ (L - b₀) * (1 + ρ) ^ L) := by
          gcongr; exact band_shift h hLb
      _ = (b₀ * Real.log 2 * (125 / 73) ^ b₀) * (73 / 125) ^ L * (1 + ρ) ^ L := by
          have e : (73 / 125 : ℝ) ^ L = (73 / 125) ^ (L - b₀) * (73 / 125) ^ b₀ := by
            rw [← pow_add, Nat.sub_add_cancel hLb]
          rw [e]
          have : (125 / 73 : ℝ) ^ b₀ * (73 / 125) ^ b₀ = 1 := by rw [← mul_pow]; norm_num
          linear_combination (b₀ * Real.log 2 * (73 / 125) ^ (L - b₀) * (1 + ρ) ^ L) * this.symm
      _ ≤ _ := by
          gcongr
          rw [h73]
          apply Real.exp_le_exp.2
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          have := mul_le_mul_of_nonneg_right hδ'3 hL0
          have := mul_le_mul_of_nonneg_right hδ'0.le hL0
          linarith
  -- each large band
  have hband : ∀ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n ≤
      (L * Real.log 2) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L) := by
    intro b hb
    rw [mem_Ioc] at hb
    have hbL : b ≤ L := hb.2
    have hcnt := hb₀ b hb.1.le
    have h1 : ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n ≤
        (L * Real.log 2) * ∑ J ∈ S b, ∑ n ∈ J.points, ρ ^ E4.wt n := by
      rw [mul_sum]
      apply sum_le_sum; intro J hJ
      rw [mul_sum]
      apply sum_le_sum; intro n hn
      have hn' := points_sub_band ((hw.valid b).inside J hJ) hn
      rw [mem_Ico] at hn'
      have hnL : n < 2 ^ L := lt_of_lt_of_le hn'.2 (Nat.pow_le_pow_right (by norm_num) hbL)
      exact mul_le_mul_of_nonneg_right (log_le_of_lt hnL) (pow_nonneg hρ.le _)
    have h2 := band_bound hc6 hC' h (hw.valid b) hcnt
    have hbR : (b : ℝ) ≤ L := by exact_mod_cast hbL
    have hb0R : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h3 : ((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b ≤
        D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * b) := by
      have e1 : Real.exp (-δ₁ * b) ≤ Real.exp (-δ' * b) :=
        Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hδ'1 hb0R; linarith)
      have e2 : Real.exp (-δ₂ * b) ≤ Real.exp (-δ' * b) :=
        Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hδ'2 hb0R; linarith)
      have hE := (Real.exp_pos (-δ' * b)).le
      have hY' := (hY b).trans e1
      have hZ' : Zlg b ≤ K₂ * Real.exp (-δ' * b) := (hZ b).trans (mul_le_mul_of_nonneg_left e2 hK₂0.le)
      have hYn : 0 ≤ Ysm b := by unfold Ysm; positivity
      have hZn : 0 ≤ Zlg b := by unfold Zlg; positivity
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have hb1 : (b : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by
        have : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
        linarith
      have hb2 : (b : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hb0R (by linarith) 2
      calc ((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b
          ≤ ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * b) +
              2 * C' * ((L : ℝ) + 1) ^ 2 * (K₂ * Real.exp (-δ' * b)) := by
            gcongr
      _ = D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * b) := by rw [hD]; ring
    have h4 : (1 + ρ) ^ b ≤ Real.exp (-δ' * (L - b)) * (1 + ρ) ^ L := by
      refine (band_shift h hbL).trans (mul_le_mul_of_nonneg_right ?_ hρL)
      rw [h73, Nat.cast_sub hbL]
      apply Real.exp_le_exp.2
      have : (0 : ℝ) ≤ (L : ℝ) - b := by linarith
      have := mul_le_mul_of_nonneg_right hδ'3 this
      linarith
    have h5 : Real.exp (-δ' * b) * Real.exp (-δ' * (L - b)) = Real.exp (-δ' * L) := by
      rw [← Real.exp_add]; ring_nf
    calc ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n
        ≤ (L * Real.log 2) * ∑ J ∈ S b, ∑ n ∈ J.points, ρ ^ E4.wt n := h1
      _ ≤ (L * Real.log 2) * ((((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b) * (1 + ρ) ^ b) := by
          gcongr
      _ ≤ (L * Real.log 2) * ((D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * b)) *
            (Real.exp (-δ' * (L - b)) * (1 + ρ) ^ L)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 0 ≤ ((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b := by
            have : 0 ≤ Ysm b := by unfold Ysm; positivity
            have : 0 ≤ Zlg b := by unfold Zlg; positivity
            positivity
          calc (((b : ℝ) + 1) * Ysm b + 2 * C' * (b : ℝ) ^ 2 * Zlg b) * (1 + ρ) ^ b
              ≤ (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * b)) * (1 + ρ) ^ b :=
                mul_le_mul_of_nonneg_right h3 (pow_nonneg hpos.le _)
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (L * Real.log 2) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L) := by
          rw [← h5]; ring
  have hsecond : ∑ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n ≤
      Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L := by
    have hcard : ((Ioc b₀ L).card : ℝ) ≤ L := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le L b₀
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hE := (Real.exp_pos (-δ' * L)).le
    calc ∑ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n
        ≤ ∑ b ∈ Ioc b₀ L, (L * Real.log 2) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L) :=
          sum_le_sum hband
      _ = ((Ioc b₀ L).card : ℝ) * ((L * Real.log 2) *
            (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((L * 1) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L)) := by
          gcongr
      _ ≤ (D * ((L : ℝ) + 1) ^ 4) * Real.exp (-δ' * L) * (1 + ρ) ^ L := by
          have h1 : (L : ℝ) * (L * 1) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
          have : 0 ≤ D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L := by positivity
          calc (L : ℝ) * ((L * 1) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L))
              = ((L : ℝ) * (L * 1)) * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L) := by
                ring
            _ ≤ ((L : ℝ) + 1) ^ 2 * (D * ((L : ℝ) + 1) ^ 2 * Real.exp (-δ' * L) * (1 + ρ) ^ L) :=
                mul_le_mul_of_nonneg_right h1 this
            _ = _ := by ring
      _ ≤ Real.exp ((δ' / 2) * L) * Real.exp (-δ' * L) * (1 + ρ) ^ L := by gcongr
      _ = Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L := by
          rw [← Real.exp_add]; congr 2; ring
  calc tiltVariation w L ρ
      ≤ ∑ p ∈ range (2 ^ b₀), Real.log p * ρ ^ E4.wt p +
          ∑ b ∈ Ioc b₀ L, ∑ J ∈ S b, ∑ n ∈ J.points, Real.log n * ρ ^ E4.wt n := hsplit
    _ ≤ (b₀ * Real.log 2 * (125 / 73) ^ b₀) * Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L +
          Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L := add_le_add hfirst hsecond
    _ = C₀ * Real.exp (-(δ' / 2) * L) * (1 + ρ) ^ L := by rw [hC₀]; ring

end

end Erdos10.WeightedBarrier
