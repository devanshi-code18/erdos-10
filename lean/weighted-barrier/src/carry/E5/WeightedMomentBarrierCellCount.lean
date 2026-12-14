import E5.WeightedMomentBarrierCells
import E5.LDPBase

/-!
# Uniform scale count for cells with a bad child

`cellCount_of_badChildren`: for `0 < c < c_RH` and the ordinary Selberg mean-square input, any
valid finite families of band cells, each with a bad child, satisfy
`#{cells of level j}·4^j ≪ N log² N` (`N = 2^{L-1}`), uniformly in `L` and `j`.

Route (child `K` of level `m = j − 1`, length `2^m`):
* light child (`mass K < 2^m/2`): for starts `x ∈ [lo K, lo K + 2^m/4)` the window
  `(x, x + 3·2^m/4]` lies in `K`, so `(mass(x, x+h) − h)² ≥ (2^m/4)²`; the start intervals are
  disjoint, so the Selberg integral gives `#light·4^m ≤ 48 C N log² N`;
* heavy bad child (`mass K ≥ 2^m/2`): more than `2^m/(4L log 2)` forbidden integers in `K`. With
  `K = [k·2^m, (k+1)·2^m)` and `z = #zeros of k`, a fixed Chernoff tilt (`E5.hoeffding_bernoulli`)
  with slack `δ = (c_RH − c)/2` forces `z < (c+δ)L − m/2` for large `L`; the prefix count with
  tilt `(2+√3)^{-2}` gives `#heavy·4^m ≤ λ^L`, `λ = 4(2+√3)^{2(c+δ)−1} < 2`.
-/

namespace Erdos10.WeightedBarrier

open Filter Finset MeasureTheory Real
open scoped Classical Topology

noncomputable section

namespace CellCountProof

/-! ### Binary digit sums -/

lemma s2_eq_wt (n : ℕ) : E5.s2 n = E4.wt n := by
  rw [E4.wt_eq_digits_sum]; rfl

lemma sum_pow_wt (x : ℝ) (m : ℕ) : ∑ n ∈ range (2 ^ m), x ^ E4.wt n = (1 + x) ^ m := by
  rw [← E5.sum_pow_s2 x m]
  exact sum_congr rfl fun n _ => by rw [s2_eq_wt]

lemma sum_pow_zeros (x : ℝ) (m : ℕ) :
    ∑ n ∈ range (2 ^ m), x ^ (m - E4.wt n) = (1 + x) ^ m := by
  rw [← sum_pow_wt x m, ← sum_range_reflect (fun n => x ^ E4.wt n) (2 ^ m)]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  have h1 := E4.wt_compl m n hn
  have e : 2 ^ m - 1 - n = 2 ^ m - 1 - n := rfl
  congr 1
  omega

/-- **Suffix Chernoff bound** (fixed tilt `η ≥ 0`). -/
lemma suffix_count (m : ℕ) (τ η : ℝ) (hη : 0 ≤ η) :
    (((range (2 ^ m)).filter (fun s => τ ≤ (E4.wt s : ℝ))).card : ℝ) ≤
      2 ^ m * Real.exp (-η * (τ - m / 2) + m * η ^ 2 / 8) := by
  have hb : 1 + Real.exp η ≤ 2 * Real.exp (η / 2 + η ^ 2 / 8) := by
    have h := E5.hoeffding_bernoulli (l := 1 / 2) (by norm_num) (by norm_num) η
    have hpos : 0 < 1 - 1 / 2 + 1 / 2 * Real.exp η := by positivity
    have h2 := Real.exp_le_exp.2 h
    rw [Real.exp_log hpos] at h2
    have e : Real.exp (1 / 2 * η + η ^ 2 / 8) = Real.exp (η / 2 + η ^ 2 / 8) := by ring_nf
    rw [e] at h2
    linarith
  calc (((range (2 ^ m)).filter (fun s => τ ≤ (E4.wt s : ℝ))).card : ℝ)
      = ∑ s ∈ (range (2 ^ m)).filter (fun s => τ ≤ (E4.wt s : ℝ)), (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ (range (2 ^ m)).filter (fun s => τ ≤ (E4.wt s : ℝ)),
          Real.exp (-η * τ) * Real.exp η ^ E4.wt s := by
        apply sum_le_sum
        intro s hs
        rw [mem_filter] at hs
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [hs.2])
    _ ≤ ∑ s ∈ range (2 ^ m), Real.exp (-η * τ) * Real.exp η ^ E4.wt s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.exp (-η * τ) * (1 + Real.exp η) ^ m := by rw [← mul_sum, sum_pow_wt]
    _ ≤ Real.exp (-η * τ) * (2 * Real.exp (η / 2 + η ^ 2 / 8)) ^ m := by
        gcongr
    _ = 2 ^ m * Real.exp (-η * (τ - m / 2) + m * η ^ 2 / 8) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _) (2 ^ m), mul_assoc,
          ← Real.exp_add]
        congr 2
        ring

/-- **Prefix Chernoff bound** (tilt `A^{-2}`, `A ≥ 1`). -/
lemma prefix_count (n : ℕ) (T A : ℝ) (hA : 1 ≤ A) :
    (((range (2 ^ n)).filter (fun k => ((n - E4.wt k : ℕ) : ℝ) < T)).card : ℝ) ≤
      A ^ (2 * T) * (1 + (A ^ 2)⁻¹) ^ n := by
  have hA0 : 0 < A := by linarith
  calc (((range (2 ^ n)).filter (fun k => ((n - E4.wt k : ℕ) : ℝ) < T)).card : ℝ)
      = ∑ k ∈ (range (2 ^ n)).filter (fun k => ((n - E4.wt k : ℕ) : ℝ) < T), (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ (range (2 ^ n)).filter (fun k => ((n - E4.wt k : ℕ) : ℝ) < T),
          A ^ (2 * T) * ((A ^ 2)⁻¹) ^ (n - E4.wt k) := by
        apply sum_le_sum
        intro k hk
        rw [mem_filter] at hk
        set z := n - E4.wt k
        have h1 : A ^ (2 * (z : ℝ)) ≤ A ^ (2 * T) :=
          Real.rpow_le_rpow_of_exponent_le hA (by linarith [hk.2])
        have h2 : A ^ (2 * (z : ℝ)) = (A ^ 2) ^ z := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; push_cast; ring_nf
        rw [h2] at h1
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact h1
    _ ≤ ∑ k ∈ range (2 ^ n), A ^ (2 * T) * ((A ^ 2)⁻¹) ^ (n - E4.wt k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = A ^ (2 * T) * (1 + (A ^ 2)⁻¹) ^ n := by rw [← mul_sum, sum_pow_zeros]

/-! ### The constant `A = 2 + √3` -/

/-- `A = 2 + √3` -/
def A : ℝ := 2 + Real.sqrt 3

lemma sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma A_pos : 0 < A := by unfold A; positivity

lemma one_le_A : 1 ≤ A := by unfold A; have := Real.sqrt_nonneg 3; linarith

lemma one_add_inv_A_sq : 1 + (A ^ 2)⁻¹ = 4 / A := by
  have h := sqrt3_sq
  have hA := A_pos
  unfold A at *
  field_simp
  nlinarith

lemma cRH_eq : E4.cRH = 1 / 2 - 1 / (2 * (Real.log A / Real.log 2)) := by
  unfold E4.cRH A; rw [Real.logb]

/-- `λ = 4 A^{2c'−1} < 2` for `c' < c_RH`. -/
lemma lam_lt_two {c' : ℝ} (hc : c' < E4.cRH) : 4 * A ^ (2 * c' - 1) < 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlA : Real.log 2 < Real.log A := by
    apply Real.log_lt_log (by norm_num); unfold A; have : 0 < Real.sqrt 3 := by positivity
    linarith
  have hlA0 : 0 < Real.log A := hl2.trans hlA
  rw [cRH_eq] at hc
  -- `(1 − 2c') log A > log 2`
  have key : Real.log 2 < (1 - 2 * c') * Real.log A := by
    have : 1 / (2 * (Real.log A / Real.log 2)) = Real.log 2 / (2 * Real.log A) := by
      field_simp
    rw [this] at hc
    have h1 : Real.log 2 / (2 * Real.log A) < 1 / 2 - c' := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have h2 : A ^ (2 * c' - 1) < 1 / 2 := by
    rw [Real.rpow_def_of_pos A_pos]
    have : Real.log A * (2 * c' - 1) < -Real.log 2 := by nlinarith
    calc Real.exp (Real.log A * (2 * c' - 1)) < Real.exp (-Real.log 2) := Real.exp_lt_exp.2 this
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  linarith

/-- `A^{2(c'L − m/2)}·(4/A)^{L−m}·4^m = λ^L`. -/
lemma heavy_algebra (c' : ℝ) (L m : ℕ) (hm : m ≤ L) :
    A ^ (2 * (c' * L - m / 2)) * (1 + (A ^ 2)⁻¹) ^ (L - m) * 4 ^ m =
      (4 * A ^ (2 * c' - 1)) ^ L := by
  rw [one_add_inv_A_sq]
  have hA := A_pos
  rw [mul_pow, ← Real.rpow_natCast (A ^ (2 * c' - 1)), ← Real.rpow_mul hA.le]
  rw [div_pow]
  have e1 : (4 : ℝ) ^ (L - m) * 4 ^ m = 4 ^ L := by rw [← pow_add, Nat.sub_add_cancel hm]
  have e2 : A ^ (L - m) = A ^ ((L : ℝ) - m) := by
    rw [← Real.rpow_natCast]; push_cast [Nat.cast_sub hm]; rfl
  rw [e2]
  have hAp : 0 < A ^ ((L : ℝ) - m) := Real.rpow_pos_of_pos hA _
  calc A ^ (2 * (c' * L - m / 2)) * (4 ^ (L - m) / A ^ ((L : ℝ) - m)) * 4 ^ m
      = (4 ^ (L - m) * 4 ^ m) * (A ^ (2 * (c' * L - m / 2)) / A ^ ((L : ℝ) - m)) := by ring
    _ = 4 ^ L * A ^ ((2 * c' - 1) * L) := by
        rw [e1, ← Real.rpow_sub hA]; congr 2; ring

/-! ### Cell geometry -/

lemma child_level (J : Cell) (b : Bool) : (J.child b).level = J.level - 1 := rfl

lemma child_index (J : Cell) (b : Bool) : (J.child b).index = 2 * J.index + b.toNat := rfl

lemma len_child {J : Cell} (hJ : 0 < J.level) (b : Bool) : 2 * (J.child b).len = J.len := by
  unfold Cell.len; rw [child_level, ← pow_succ']; congr 1; omega

lemma lo_le_child {J : Cell} (hJ : 0 < J.level) (b : Bool) : J.lo ≤ (J.child b).lo := by
  have h := len_child hJ b
  unfold Cell.lo at *; rw [child_index, ← h]
  cases b <;> simp [Bool.toNat] <;> nlinarith [(J.child true).len_pos, (J.child false).len_pos]

lemma child_hi_le {J : Cell} (hJ : 0 < J.level) (b : Bool) : (J.child b).hi ≤ J.hi := by
  have h := len_child hJ b
  unfold Cell.hi at *; rw [child_index, ← h]
  have : (J.child b).len = (J.child b).len := rfl
  cases b <;> simp [Bool.toNat] <;> nlinarith [(J.child true).len_pos, (J.child false).len_pos]

lemma child_points_sub {J : Cell} (hJ : 0 < J.level) (b : Bool) :
    (J.child b).points ⊆ J.points := by
  intro p hp
  unfold Cell.points at *
  rw [mem_Ico] at *
  exact ⟨(lo_le_child hJ b).trans hp.1, hp.2.trans_le (child_hi_le hJ b)⟩

lemma points_disjoint {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) {J₁ J₂ : Cell}
    (h₁ : J₁ ∈ S) (h₂ : J₂ ∈ S) (hne : J₁ ≠ J₂) : Disjoint J₁.points J₂.points := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hd := hv.disjoint h₁ h₂ hne
  rw [Function.onFun, Set.disjoint_left] at hd
  exact hd ((Cell.mem_span_iff J₁ p).2 hp1) ((Cell.mem_span_iff J₂ p).2 hp2)

lemma card_points (J : Cell) : J.points.card = J.len := by
  unfold Cell.points; rw [Nat.card_Ico, Cell.hi_eq]; omega

lemma points_sub_band {L : ℕ} {J : Cell} (h : inBand L J) :
    J.points ⊆ Ico (bandBase L) (2 ^ L) := by
  intro p hp
  unfold Cell.points at hp
  rw [mem_Ico] at *
  exact ⟨h.2.1.trans hp.1, hp.2.trans_le h.2.2⟩

lemma two_pow_L (L : ℕ) (hL : 0 < L) : 2 ^ L = 2 * bandBase L := by
  unfold bandBase; rw [← pow_succ']; congr 1; omega

/-- **Trivial bound**: disjoint cells of one level `j` inside the band. -/
lemma card_level_mul_le {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) (j : ℕ) :
    (S.filter (fun J => J.level = j)).card * 2 ^ j ≤ bandBase L := by
  set Sj := S.filter (fun J => J.level = j)
  have hsub : Sj.biUnion Cell.points ⊆ Ico (bandBase L) (2 ^ L) := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨J, hJ, hp⟩ := hp
    exact points_sub_band (hv.inside J (mem_filter.1 hJ).1) hp
  have hdisj : (Sj : Set Cell).PairwiseDisjoint Cell.points := by
    intro J₁ h₁ J₂ h₂ hne
    exact points_disjoint hv (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 hne
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj, Nat.card_Ico] at h1
  have h2 : ∑ J ∈ Sj, J.points.card = Sj.card * 2 ^ j := by
    rw [sum_const_nat]
    intro J hJ
    rw [card_points]; unfold Cell.len; rw [(mem_filter.1 hJ).2]
  rw [h2] at h1
  by_cases hL : 0 < L
  · rw [two_pow_L L hL] at h1; omega
  · -- `L = 0`: no cells
    have : Sj = ∅ := by
      apply eq_empty_of_forall_notMem
      intro J hJ
      exact hL (hv.inside J (mem_filter.1 hJ).1).1
    rw [this]; simp

/-! ### The chosen bad child -/

/-- the chosen side: `true` if the `true` child is bad -/
def side (c : ℝ) (L : ℕ) (J : Cell) : Bool := if Bad c L (J.child true) then true else false

/-- the chosen child -/
def ch (c : ℝ) (L : ℕ) (J : Cell) : Cell := J.child (side c L J)

lemma bad_ch {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) {J : Cell} (hJ : J ∈ S) :
    Bad c L (ch c L J) := by
  obtain ⟨_, b, hb⟩ := hv.badChild J hJ
  unfold ch side
  by_cases h : Bad c L (J.child true)
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    cases b
    · exact hb
    · exact absurd hb h

lemma ch_points_sub {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) {J : Cell}
    (hJ : J ∈ S) : (ch c L J).points ⊆ J.points :=
  child_points_sub (hv.badChild J hJ).1 _

lemma ch_inBand {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) {J : Cell}
    (hJ : J ∈ S) : inBand L (ch c L J) := by
  have hb := hv.inside J hJ
  have h0 := (hv.badChild J hJ).1
  exact ⟨hb.1, hb.2.1.trans (lo_le_child h0 _), (child_hi_le h0 _).trans hb.2.2⟩

lemma ch_injOn {c : ℝ} {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S) :
    Set.InjOn (ch c L) (S : Set Cell) := by
  intro J₁ h₁ J₂ h₂ heq
  by_contra hne
  have hd := points_disjoint hv h₁ h₂ hne
  have hK : (ch c L J₁).points.Nonempty := by
    rw [← card_pos, card_points]; exact Cell.len_pos _
  obtain ⟨p, hp⟩ := hK
  have hp1 := ch_points_sub hv h₁ hp
  rw [heq] at hp
  have hp2 := ch_points_sub hv h₂ hp
  exact Finset.disjoint_left.1 hd hp1 hp2

/-! ### Heavy bad children -/

lemma cell_ext {J K : Cell} (h1 : J.level = K.level) (h2 : J.index = K.index) : J = K := by
  cases J; cases K; simp only at h1 h2; rw [h1, h2]

lemma lo_eq (K : Cell) : K.lo = 2 ^ K.level * K.index := by unfold Cell.lo Cell.len; ring

lemma level_le_and_index_lt {L : ℕ} {K : Cell} (h : inBand L K) :
    K.level ≤ L ∧ K.index < 2 ^ (L - K.level) := by
  have h1 : (K.index + 1) * 2 ^ K.level ≤ 2 ^ L := h.2.2
  have hm : K.level ≤ L := by
    have : 2 ^ K.level ≤ 2 ^ L := le_trans (by nlinarith [Nat.one_le_two_pow (n := K.level)]) h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  refine ⟨hm, ?_⟩
  have e : 2 ^ L = 2 ^ (L - K.level) * 2 ^ K.level := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [e] at h1
  have := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)
  omega

lemma points_eq_map (K : Cell) :
    K.points = (range (2 ^ K.level)).map (addLeftEmbedding K.lo) := by
  unfold Cell.points
  rw [range_eq_Ico, map_add_left_Ico, add_zero, Cell.hi_eq]; rfl

/-- the number of zeros of the prefix -/
def zp (L : ℕ) (K : Cell) : ℕ := L - K.level - E4.wt K.index

lemma forb_card_le {c : ℝ} {L : ℕ} {K : Cell} (h : inBand L K) :
    (K.points.filter (forbidden c L)).card ≤
      ((range (2 ^ K.level)).filter
        (fun s => ((K.level : ℝ) + zp L K - c * L) ≤ (E4.wt s : ℝ))).card := by
  obtain ⟨hm, hk⟩ := level_le_and_index_lt h
  have hwk := E4.wt_le _ _ hk
  rw [points_eq_map, filter_map, card_map]
  apply card_le_card
  intro s hs
  rw [mem_filter] at hs ⊢
  refine ⟨hs.1, ?_⟩
  have hs1 := mem_range.1 hs.1
  have hws := E4.wt_le _ _ hs1
  have hf := hs.2
  simp only [Function.comp, addLeftEmbedding_apply, forbidden] at hf
  rw [lo_eq, E4.wt_two_pow_mul_add _ _ _ hs1] at hf
  have e : L - (E4.wt K.index + E4.wt s) = zp L K + (K.level - E4.wt s) := by
    unfold zp; omega
  rw [e] at hf
  push_cast [Nat.cast_sub hws] at hf
  linarith

lemma log_le_of_points {L : ℕ} {K : Cell} (h : inBand L K) {p : ℕ} (hp : p ∈ K.points) :
    0 ≤ Real.log p ∧ Real.log p ≤ L * Real.log 2 := by
  have hp' := points_sub_band h hp
  rw [mem_Ico] at hp'
  have h1 : 1 ≤ p := le_trans Nat.one_le_two_pow hp'.1
  have h1' : (1 : ℝ) ≤ p := by exact_mod_cast h1
  refine ⟨Real.log_nonneg h1', ?_⟩
  rw [← Real.log_pow]
  apply Real.log_le_log (by linarith)
  exact_mod_cast hp'.2.le

lemma forbMass_le {c : ℝ} {L : ℕ} {K : Cell} (h : inBand L K) :
    forbiddenMass c L K ≤ (K.points.filter (forbidden c L)).card * (L * Real.log 2) := by
  unfold forbiddenMass
  calc ∑ p ∈ (K.points.filter Nat.Prime).filter (forbidden c L), Real.log p
      ≤ ∑ p ∈ K.points.filter (forbidden c L), Real.log p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩
        · intro p hp _; exact (log_le_of_points h (mem_filter.1 hp).1).1
    _ ≤ ∑ p ∈ K.points.filter (forbidden c L), (L * Real.log 2) :=
        sum_le_sum fun p hp => (log_le_of_points h (mem_filter.1 hp).1).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Heavy bad children have few prefix zeros** (fixed Chernoff slack `δ`). -/
lemma heavy_prefix {c δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 4 * L * Real.exp (-2 * δ ^ 2 * L) ≤ 1)
    {K : Cell} (h : inBand L K) (hbad : Bad c L K) (hheavy : (K.len : ℝ) / 2 ≤ K.mass unitWeights) :
    (zp L K : ℝ) < (c + δ) * L - K.level / 2 := by
  by_contra hcon
  push_neg at hcon
  set m := K.level
  have hm := (level_le_and_index_lt h).1
  have hlen : (K.len : ℝ) = 2 ^ m := by unfold Cell.len; push_cast; rfl
  have hfm : (2 : ℝ) ^ m / 4 < forbiddenMass c L K := by
    unfold Bad at hbad; rw [hlen] at hheavy; linarith
  have h1 := forbMass_le (c := c) h
  have h2 := forb_card_le (c := c) h
  have h3 := suffix_count m ((m : ℝ) + zp L K - c * L) (4 * δ) (by positivity)
  have hmL : (m : ℝ) ≤ L := by exact_mod_cast hm
  have h4 : -(4 * δ) * ((m : ℝ) + zp L K - c * L - m / 2) + m * (4 * δ) ^ 2 / 8 ≤
      -2 * δ ^ 2 * L := by
    have : δ * L ≤ (m : ℝ) + zp L K - c * L - m / 2 := by linarith
    nlinarith [sq_nonneg δ]
  have h5 : (((range (2 ^ m)).filter
      (fun s => ((m : ℝ) + zp L K - c * L) ≤ (E4.wt s : ℝ))).card : ℝ) ≤
      2 ^ m * Real.exp (-2 * δ ^ 2 * L) :=
    h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (by positivity))
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h6 : (2 : ℝ) ^ m / 4 < 2 ^ m * Real.exp (-2 * δ ^ 2 * L) * (L * Real.log 2) := by
    calc (2 : ℝ) ^ m / 4 < forbiddenMass c L K := hfm
      _ ≤ _ := h1
      _ ≤ (((range (2 ^ m)).filter
            (fun s => ((m : ℝ) + zp L K - c * L) ≤ (E4.wt s : ℝ))).card : ℝ) * (L * Real.log 2) := by
          gcongr
      _ ≤ _ := by gcongr
  have h7 : 2 ^ m * Real.exp (-2 * δ ^ 2 * L) * (L * Real.log 2) ≤
      2 ^ m * Real.exp (-2 * δ ^ 2 * L) * L := by
    have : 0 ≤ 2 ^ m * Real.exp (-2 * δ ^ 2 * L) := by positivity
    nlinarith
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-- **Heavy count**: `#{heavy chosen children of level m}·4^m ≤ λ^L`. -/
lemma heavy_count {c δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 4 * L * Real.exp (-2 * δ ^ 2 * L) ≤ 1)
    {S : Finset Cell} (hv : ValidCells c L S) (m : ℕ) :
    (((S.filter (fun J => J.level = m + 1)).filter
        (fun J => ((ch c L J).len : ℝ) / 2 ≤ (ch c L J).mass unitWeights)).card : ℝ) * 4 ^ m ≤
      (4 * A ^ (2 * (c + δ) - 1)) ^ L := by
  set Hv := (S.filter (fun J => J.level = m + 1)).filter
    (fun J => ((ch c L J).len : ℝ) / 2 ≤ (ch c L J).mass unitWeights)
  by_cases hmL : m ≤ L
  swap
  · -- no cells of that level
    have : Hv = ∅ := by
      apply eq_empty_of_forall_notMem
      intro J hJ
      rw [mem_filter, mem_filter] at hJ
      have hb := ch_inBand hv hJ.1.1
      have := (level_le_and_index_lt hb).1
      rw [ch, child_level, hJ.1.2] at this
      omega
    rw [this, card_empty, Nat.cast_zero, zero_mul]
    have := Real.rpow_pos_of_pos A_pos (2 * (c + δ) - 1)
    positivity
  set P := (range (2 ^ (L - m))).filter (fun k => (((L - m) - E4.wt k : ℕ) : ℝ) < (c + δ) * L - m / 2)
  have hmaps : Set.MapsTo (fun J => (ch c L J).index) (Hv : Set Cell) (P : Set ℕ) := by
    intro J hJ
    rw [mem_coe, mem_filter, mem_filter] at hJ
    have hJS := hJ.1.1
    have hb := ch_inBand hv hJS
    have hlev : (ch c L J).level = m := by rw [ch, child_level, hJ.1.2]; rfl
    have hp := heavy_prefix hδ hL hb (bad_ch hv hJS) hJ.2
    have hk := (level_le_and_index_lt hb).2
    rw [hlev] at hk hp
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨hk, ?_⟩
    unfold zp at hp; rw [hlev, Nat.sub_sub] at hp
    rwa [Nat.sub_sub]
  have hinj : Set.InjOn (fun J => (ch c L J).index) (Hv : Set Cell) := by
    intro J₁ h₁ J₂ h₂ heq
    rw [mem_coe, mem_filter, mem_filter] at h₁ h₂
    apply ch_injOn hv (mem_coe.2 h₁.1.1) (mem_coe.2 h₂.1.1)
    have l1 : (ch c L J₁).level = m := by rw [ch, child_level, h₁.1.2]; rfl
    have l2 : (ch c L J₂).level = m := by rw [ch, child_level, h₂.1.2]; rfl
    exact cell_ext (l1.trans l2.symm) heq
  have hcard : (Hv.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card_of_injOn _ hmaps hinj
  have hP := prefix_count (L - m) ((c + δ) * L - m / 2) A one_le_A
  calc (Hv.card : ℝ) * 4 ^ m ≤ (P.card : ℝ) * 4 ^ m := by gcongr
    _ ≤ A ^ (2 * ((c + δ) * L - m / 2)) * (1 + (A ^ 2)⁻¹) ^ (L - m) * 4 ^ m := by gcongr
    _ = _ := heavy_algebra (c + δ) L m hmL

/-! ### Light bad children: the Selberg integral -/

/-- the Selberg integrand -/
def gS (h x : ℝ) : ℝ := (mass unitWeights x (x + h) - h) ^ 2

/-- a measurable version of `mass(x, x+h)` on `[X, 2X]` -/
def fS (M : ℕ) (h x : ℝ) : ℝ :=
  ∑ p ∈ range M, (if p.Prime then Real.log p else 0) *
    (Set.Ico ((p : ℝ) - h) p).indicator (fun _ => (1 : ℝ)) x

lemma fS_eq {X h x : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hx : x ∈ Set.Icc X (2 * X)) :
    mass unitWeights x (x + h) = fS (⌊2 * X + h⌋₊ + 1) h x := by
  have hx0 : 0 ≤ x := hX.trans hx.1
  unfold mass fS unitWeights
  simp only [one_mul]
  rw [← sum_filter_add_sum_filter_not (range (⌊2 * X + h⌋₊ + 1))
    (fun p : ℕ => p.Prime ∧ (p : ℝ) - h ≤ x ∧ x < p)]
  have hz : ∑ p ∈ (range (⌊2 * X + h⌋₊ + 1)).filter
      (fun p : ℕ => ¬ (p.Prime ∧ (p : ℝ) - h ≤ x ∧ x < p)),
      (if p.Prime then Real.log p else 0) *
        (Set.Ico ((p : ℝ) - h) p).indicator (fun _ => (1 : ℝ)) x = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [mem_filter] at hp
    by_cases hpr : p.Prime
    · have : x ∉ Set.Ico ((p : ℝ) - h) p := by
        rw [Set.mem_Ico]; intro h'; exact hp.2 ⟨hpr, h'⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    · rw [if_neg hpr, zero_mul]
  rw [hz, add_zero]
  have hset : (range (⌊x + h⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ x < (n : ℝ)) =
      (range (⌊2 * X + h⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) - h ≤ x ∧ x < p) := by
    ext p
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff (by linarith), Nat.le_floor_iff (by linarith [hx.2])]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith [hx.2], h2, by linarith, h3⟩
    · rintro ⟨_, h2, h3, h4⟩; exact ⟨by linarith, h2, h4⟩
  rw [hset]
  apply sum_congr rfl
  intro p hp
  rw [mem_filter] at hp
  rw [if_pos hp.2.1, Set.indicator_of_mem (Set.mem_Ico.2 hp.2.2), mul_one]

lemma integrableOn_gS {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) :
    IntegrableOn (gS h) (Set.Icc X (2 * X)) := by
  set M := ⌊2 * X + h⌋₊ + 1
  set G : ℝ → ℝ := fun x => (fS M h x - h) ^ 2
  have hmeas : Measurable (fS M h) := by
    unfold fS
    apply Finset.measurable_sum
    intro p _
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ico)
  have hG : Measurable G := (hmeas.sub measurable_const).pow_const 2
  set B := ∑ p ∈ range M, |Real.log p|
  have hbd : ∀ x, |fS M h x| ≤ B := by
    intro x
    unfold fS
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    have h1 : |(if p.Prime then Real.log p else 0)| ≤ |Real.log p| := by
      split_ifs <;> simp
    have h2 : |(Set.Ico ((p : ℝ) - h) p).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hm : x ∈ Set.Ico ((p : ℝ) - h) p
      · rw [Set.indicator_of_mem hm]; simp
      · rw [Set.indicator_of_notMem hm]; simp
    calc _ ≤ |Real.log p| * 1 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = _ := mul_one _
  have hGi : IntegrableOn G (Set.Icc X (2 * X)) := by
    refine Measure.integrableOn_of_bounded (M := (B + |h|) ^ 2) measure_Icc_lt_top.ne
      hG.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [G, Real.norm_eq_abs]
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hbd x])
  refine hGi.congr_fun (fun x hx => ?_) measurableSet_Icc
  simp only [G, gS]
  rw [fS_eq hX hh hx]

lemma gS_nonneg (h x : ℝ) : 0 ≤ gS h x := sq_nonneg _

lemma mass_nonneg' (x y : ℝ) : 0 ≤ mass unitWeights x y := by
  unfold mass unitWeights
  apply sum_nonneg
  intro p hp
  rw [mem_filter] at hp
  rw [one_mul]
  exact Real.log_nonneg (by exact_mod_cast hp.2.1.one_lt.le)

/-- On the start interval of a light cell, the window deficit is at least a quarter. -/
lemma gS_ge_on_start {K : Cell} (hlight : K.mass unitWeights < (K.len : ℝ) / 2) {x : ℝ}
    (hx : x ∈ Set.Ico (K.lo : ℝ) (K.lo + (K.len : ℝ) / 4)) :
    ((K.len : ℝ) / 4) ^ 2 ≤ gS (3 * (K.len : ℝ) / 4) x := by
  set H := (K.len : ℝ)
  have hH : 0 < H := Nat.cast_pos.2 K.len_pos
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.1
  have hsub : mass unitWeights x (x + 3 * H / 4) ≤ K.mass unitWeights := by
    unfold mass Cell.mass
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_range, Nat.lt_succ_iff] at hp
      obtain ⟨hp1, hp2, hp3⟩ := hp
      rw [Nat.le_floor_iff (by linarith)] at hp1
      simp only [mem_filter, Cell.points, mem_Ico]
      refine ⟨⟨?_, ?_⟩, hp2⟩
      · have : (K.lo : ℝ) < p := lt_of_le_of_lt hx.1 hp3
        exact_mod_cast this.le
      · have hhi : (K.hi : ℝ) = K.lo + H := by rw [Cell.hi_eq]; push_cast; rfl
        have : (p : ℝ) < K.hi := by linarith [hx.2]
        exact_mod_cast this
    · intro p hp _
      rw [mem_filter] at hp
      simp only [unitWeights, one_mul]
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  have h0 := mass_nonneg' x (x + 3 * H / 4)
  unfold gS
  have : H / 4 ≤ 3 * H / 4 - mass unitWeights x (x + 3 * H / 4) := by linarith
  nlinarith

/-- **Light count** via the Selberg integral. -/
lemma light_count {c CS : ℝ} (hCS : 0 ≤ CS) {L : ℕ} {S : Finset Cell} (hv : ValidCells c L S)
    (m : ℕ) (hm : 1 ≤ m)
    (hsel : ∀ h : ℝ, 1 ≤ h → h ≤ (bandBase L : ℝ) →
      (∫ x in Set.Icc (bandBase L : ℝ) (2 * bandBase L), (mass unitWeights x (x + h) - h) ^ 2) ≤
        CS * bandBase L * h * (Real.log (bandBase L)) ^ 2) :
    (((S.filter (fun J => J.level = m + 1)).filter
        (fun J => ¬ (((ch c L J).len : ℝ) / 2 ≤ (ch c L J).mass unitWeights))).card : ℝ) *
        (2 ^ m) ^ 2 ≤ 48 * CS * bandBase L * (Real.log (bandBase L)) ^ 2 := by
  set Lt := (S.filter (fun J => J.level = m + 1)).filter
    (fun J => ¬ (((ch c L J).len : ℝ) / 2 ≤ (ch c L J).mass unitWeights))
  set X : ℝ := (bandBase L : ℝ)
  set H : ℝ := 2 ^ m
  have hH : (1 : ℝ) ≤ H := one_le_pow₀ (by norm_num)
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  -- facts about members
  have hmem : ∀ J ∈ Lt, J ∈ S ∧ J.level = m + 1 ∧
      (ch c L J).mass unitWeights < ((ch c L J).len : ℝ) / 2 := by
    intro J hJ
    rw [mem_filter, mem_filter] at hJ
    exact ⟨hJ.1.1, hJ.1.2, lt_of_not_ge hJ.2⟩
  have hlenK : ∀ J ∈ Lt, ((ch c L J).len : ℝ) = H := by
    intro J hJ
    obtain ⟨_, hl, _⟩ := hmem J hJ
    simp only [ch, Cell.len, child_level, hl, H]; push_cast; rfl
  -- start intervals
  set I : Cell → Set ℝ := fun J => Set.Ico ((ch c L J).lo : ℝ) ((ch c L J).lo + H / 4)
  have hIspan : ∀ J ∈ Lt, I J ⊆ J.span := by
    intro J hJ x hx
    obtain ⟨hJS, _, _⟩ := hmem J hJ
    have h0 := (hv.badChild J hJS).1
    have h1 : (J.lo : ℝ) ≤ (ch c L J).lo := by exact_mod_cast lo_le_child h0 _
    have h2 : ((ch c L J).hi : ℝ) ≤ J.hi := by exact_mod_cast child_hi_le h0 _
    have h3 : ((ch c L J).hi : ℝ) = (ch c L J).lo + H := by
      rw [Cell.hi_eq]; push_cast; rw [hlenK J hJ]
    simp only [I, Set.mem_Ico] at hx
    simp only [Cell.span, Set.mem_Ico]
    constructor <;> linarith [hx.1, hx.2]
  have hIband : ∀ J ∈ Lt, I J ⊆ Set.Icc X (2 * X) := by
    intro J hJ x hx
    obtain ⟨hJS, _, _⟩ := hmem J hJ
    have hb := hv.inside J hJS
    have hx' := hIspan J hJ hx
    simp only [Cell.span, Set.mem_Ico] at hx'
    have h1 : (X : ℝ) ≤ J.lo := by simp only [X]; exact_mod_cast hb.2.1
    have h2 : (J.hi : ℝ) ≤ 2 * X := by
      have := hb.2.2; rw [two_pow_L L hb.1] at this
      simp only [X]; exact_mod_cast this
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hdisj : Set.Pairwise (↑Lt) (Function.onFun Disjoint I) := by
    intro J₁ h₁ J₂ h₂ hne
    have hd := hv.disjoint (hmem J₁ h₁).1 (hmem J₂ h₂).1 hne
    exact Disjoint.mono (hIspan J₁ h₁) (hIspan J₂ h₂) hd
  have hint := integrableOn_gS (X := X) (h := 3 * H / 4) hX0 (by positivity)
  -- each start interval
  have hlow : ∀ J ∈ Lt, (H / 4) ^ 2 * (H / 4) ≤ ∫ x in I J, gS (3 * H / 4) x := by
    intro J hJ
    have hl := (hmem J hJ).2.2
    have hc : ∀ x ∈ I J, (H / 4) ^ 2 ≤ gS (3 * H / 4) x := by
      intro x hx
      have := gS_ge_on_start hl (x := x) (by rw [hlenK J hJ]; exact hx)
      rwa [hlenK J hJ] at this
    calc (H / 4) ^ 2 * (H / 4) = ∫ _ in I J, (H / 4) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Ico_of_le (le_add_of_nonneg_right (by positivity))]; ring
      _ ≤ ∫ x in I J, gS (3 * H / 4) x :=
          setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
            (hint.mono_set (hIband J hJ)) measurableSet_Ico hc
  have hsum : (Lt.card : ℝ) * ((H / 4) ^ 2 * (H / 4)) ≤
      ∫ x in Set.Icc X (2 * X), gS (3 * H / 4) x := by
    calc (Lt.card : ℝ) * ((H / 4) ^ 2 * (H / 4)) = ∑ J ∈ Lt, (H / 4) ^ 2 * (H / 4) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ J ∈ Lt, ∫ x in I J, gS (3 * H / 4) x := sum_le_sum hlow
      _ = ∫ x in ⋃ J ∈ Lt, I J, gS (3 * H / 4) x :=
          (integral_biUnion_finset Lt (fun _ _ => measurableSet_Ico) hdisj
            (fun J hJ => hint.mono_set (hIband J hJ))).symm
      _ ≤ ∫ x in Set.Icc X (2 * X), gS (3 * H / 4) x := by
          apply setIntegral_mono_set hint
          · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x _ => gS_nonneg _ x)
          · exact Eventually.of_forall (fun x hx => by
              simp only [Set.mem_iUnion] at hx
              obtain ⟨J, hJ, hxJ⟩ := hx
              exact hIband J hJ hxJ)
  -- the Selberg bound at `h = 3H/4`
  by_cases hLt : Lt = ∅
  · rw [hLt, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨J, hJ⟩ := nonempty_iff_ne_empty.2 hLt
  have hHX : 2 * H ≤ X := by
    obtain ⟨hJS, hl, _⟩ := hmem J hJ
    have hb := hv.inside J hJS
    have h1 : J.len = J.hi - J.lo := by rw [Cell.hi_eq]; omega
    have h2 : J.hi - J.lo ≤ bandBase L := by
      have := hb.2.2; have := hb.2.1; rw [two_pow_L L hb.1] at *; omega
    have h3 : (J.len : ℝ) = 2 * H := by
      simp only [Cell.len, hl, H]; push_cast; rw [pow_succ]; ring
    have h4 : (J.len : ℝ) ≤ X := by simp only [X]; exact_mod_cast h1 ▸ h2
    linarith
  have hH2 : (2 : ℝ) ≤ H := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hS := hsel (3 * H / 4) (by linarith) (by linarith)
  have hS' : ∫ x in Set.Icc X (2 * X), gS (3 * H / 4) x ≤ CS * X * (3 * H / 4) * (Real.log X) ^ 2 := hS
  have h1 := hsum.trans hS'
  have hHpos : 0 < H := by linarith
  have e1 : (Lt.card : ℝ) * ((H / 4) ^ 2 * (H / 4)) = (Lt.card * H ^ 2) * (H / 64) := by ring
  have e2 : CS * X * (3 * H / 4) * (Real.log X) ^ 2 =
      (48 * CS * X * (Real.log X) ^ 2) * (H / 64) := by ring
  rw [e1, e2] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

/-! ### Eventual conditions -/

lemma ev_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, 4 * (L : ℝ) * Real.exp (-2 * δ ^ 2 * L) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (⌈2 / δ ^ 4⌉₊ + 1)] with L hL
  have hL' : 2 / δ ^ 4 + 1 ≤ (L : ℝ) := by
    have := Nat.le_ceil (2 / δ ^ 4)
    have h2 : ((⌈2 / δ ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2; linarith
  have hd4 : 0 < δ ^ 4 := by positivity
  have hLpos : (0 : ℝ) < L := by linarith [show 0 ≤ 2 / δ ^ 4 by positivity]
  set y := 2 * δ ^ 2 * (L : ℝ)
  have hy : 0 ≤ y := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have h1 : 2 ≤ δ ^ 4 * L := by
    have := (div_le_iff₀ hd4).1 (show 2 / δ ^ 4 ≤ L by linarith)
    linarith
  have h2 : 4 * (L : ℝ) ≤ Real.exp y := by
    have : y ^ 2 / 2 = 2 * (δ ^ 4 * L) * L := by simp only [y]; ring
    nlinarith
  have e : Real.exp (-2 * δ ^ 2 * L) = (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; simp only [y]; ring
  rw [e, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h2

lemma ev_lam {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam < 2) :
    ∀ᶠ L : ℕ in atTop, 4 * lam ^ L ≤ (bandBase L : ℝ) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ lam / 2)
    (by linarith : lam / 2 < 1)
  filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_ge_atTop 1] with L hL hL1
  have hb : (bandBase L : ℝ) = 2 ^ L / 2 := by
    unfold bandBase; push_cast
    rw [show L = (L - 1) + 1 by omega, pow_succ]; simp
  rw [hb]
  have e : lam ^ L = 2 ^ L * (lam / 2) ^ L := by rw [div_pow]; field_simp
  rw [e]
  have : (0 : ℝ) < 2 ^ L := by positivity
  nlinarith

lemma ev_band (X₀ : ℝ) : ∀ᶠ L : ℕ in atTop, X₀ ≤ (bandBase L : ℝ) := by
  filter_upwards [eventually_ge_atTop (⌈X₀⌉₊ + 1)] with L hL
  have h1 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
  have h2 : ⌈X₀⌉₊ ≤ L - 1 := by omega
  have h3 : (⌈X₀⌉₊ : ℝ) ≤ (bandBase L : ℝ) := by unfold bandBase; exact_mod_cast (h2.trans h1.le)
  exact (Nat.le_ceil X₀).trans h3

lemma one_le_log_band {L : ℕ} (hL : 3 ≤ L) : 1 ≤ Real.log (bandBase L : ℝ) := by
  have h4 : (4 : ℝ) ≤ bandBase L := by
    unfold bandBase
    have : 2 ^ 2 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  linarith

end CellCountProof

open CellCountProof in
/-- **Uniform scale count.** For `0 < c < c_RH`, under the ordinary Selberg mean-square input, any
valid families of band cells with a bad child satisfy `#{level j}·4^j ≪ N log² N`. -/
theorem cellCount_of_badChildren {c : ℝ} (hc₀ : 0 < c) (hc : c < E4.cRH)
    (hs : Selberg2Input unitWeights) (S : ℕ → Finset Cell) (hv : ∀ L, ValidCells c L (S L)) :
    CellCount S := by
  obtain ⟨CS, hCS, hsel⟩ := hs
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hsel
  set δ := (E4.cRH - c) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hc' : c + δ < E4.cRH := by rw [hδdef]; linarith
  set lam := 4 * A ^ (2 * (c + δ) - 1) with hlamdef
  have hlam : lam < 2 := lam_lt_two hc'
  have hlam0 : 0 ≤ lam := by
    have := Real.rpow_pos_of_pos A_pos (2 * (c + δ) - 1); rw [hlamdef]; positivity
  refine ⟨2 + 192 * CS, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, ev_band X₀, ev_exp hδ, ev_lam hlam0 hlam] with
    L hL3 hLX hLexp hLlam
  intro j
  set X : ℝ := (bandBase L : ℝ) with hXdef
  have hlog := one_le_log_band hL3
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hXlog : X ≤ X * (Real.log X) ^ 2 := by
    have : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hlog
    nlinarith
  have hsel' := hX₀ X hLX
  rw [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num]
  rcases j with _ | _ | m
  · -- level `0`: no cells
    have : (S L).filter (fun J => J.level = 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro J hJ
      rw [mem_filter] at hJ
      have := ((hv L).badChild J hJ.1).1
      omega
    rw [this, card_empty, Nat.cast_zero, zero_mul]
    positivity
  · -- level `1`: the trivial bound
    have h := card_level_mul_le (hv L) 1
    have h' : (((S L).filter (fun J => J.level = 0 + 1)).card : ℝ) * 2 ≤ X := by
      simp only [zero_add, pow_one] at h ⊢; simp only [hXdef]; exact_mod_cast h
    have : 0 ≤ 192 * CS * X * (Real.log X) ^ 2 := by positivity
    simp only [zero_add, pow_one] at h' ⊢
    nlinarith
  · -- level `m + 2`: heavy and light chosen children of level `m + 1`
    set Sj := (S L).filter (fun J => J.level = m + 1 + 1)
    set P : Cell → Prop := fun J => ((ch c L J).len : ℝ) / 2 ≤ (ch c L J).mass unitWeights
    have hsplit := Finset.card_filter_add_card_filter_not (s := Sj) P
    have hH := heavy_count hδ hLexp (hv L) (m + 1)
    have hLt := light_count hCS (hv L) (m + 1) (by omega) hsel'
    have e4 : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e4] at hLt
    have hcard : (Sj.card : ℝ) = (Sj.filter P).card + (Sj.filter (fun J => ¬ P J)).card := by
      rw [← hsplit]; push_cast; ring
    rw [hcard, pow_succ, show (4 : ℝ) ^ (m + 1) * 4 = 4 * 4 ^ (m + 1) by ring]
    have h1 : ((Sj.filter P).card : ℝ) * 4 ^ (m + 1) ≤ lam ^ L := hH
    have h2 : ((Sj.filter (fun J => ¬ P J)).card : ℝ) * 4 ^ (m + 1) ≤
        48 * CS * X * (Real.log X) ^ 2 := hLt
    have h3 : 4 * lam ^ L ≤ X := hLlam
    nlinarith

end

end Erdos10.WeightedBarrier
