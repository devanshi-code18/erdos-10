import E8.Cylinders

/-! # Lebesgue measure of the high set (Lemma 6.3(i)) -/
namespace E8
open Finset Set MeasureTheory

lemma fract_pow_shift (x : ℝ) (j : ℕ) :
    Int.fract ((2:ℝ)^j * Int.fract x) = Int.fract ((2:ℝ)^j*x) := by
  rw [show (2:ℝ)^j * Int.fract x = (2:ℝ)^j*x - (((2:ℤ)^j*⌊x⌋ : ℤ):ℝ) by
    push_cast; unfold Int.fract; ring]
  exact Int.fract_sub_intCast _ _

lemma word_of_point_count (α : ℝ) (L : ℕ) :
    (bitChanges L (word L ⌊(2:ℝ)^(L+1)*Int.fract (2*α)⌋₊)).card = transitionCount α L := by
  classical
  let y := Int.fract (2*α)
  have hy : 0 ≤ y := Int.fract_nonneg _
  have heq (j : Fin L) : j ∈ bitChanges L (word L ⌊(2:ℝ)^(L+1)*y⌋₊) ↔ isTransition α j.val := by
    rw [cylinder_transition L y hy j]
    unfold isTransition
    rw [fract_pow_shift (2*α),pow_succ]
    rw [mul_assoc]
  symm
  unfold transitionCount
  refine card_bij (fun i hi => (⟨i,mem_range.mp (mem_filter.mp hi).1⟩ : Fin L)) ?_ ?_ ?_
  · intro i hi
    exact (heq _).mpr (mem_filter.mp hi).2
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro j hj
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr j.isLt,(heq j).mp hj⟩,rfl⟩

noncomputable def dyadicCell (L b j : ℕ) : Set ℝ :=
  Set.Ico (((b:ℝ)+(j:ℝ)/(2:ℝ)^(L+1))/2)
    (((b:ℝ)+((j:ℝ)+1)/(2:ℝ)^(L+1))/2)

lemma volume_dyadicCell (L b j : ℕ) :
    volume (dyadicCell L b j) = ENNReal.ofReal (1/(2:ℝ)^(L+2)) := by
  rw [dyadicCell, Real.volume_Ico,show L+2=(L+1)+1 by rfl,pow_succ]
  congr 1
  ring

/-- Sharp endpoint convention: half-open cylinder intervals cover the entire
high set in `[0,1)`. -/
lemma highSet_covered (L : ℕ) (hL : 1400 ≤ L) :
    {α : ℝ | α ∈ Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖} ⊆
      ⋃ p ∈ (range 2).product (goodWords L (1/175)), dyadicCell L p.1 p.2 := by
  intro α hα
  have hα₀ : 0 ≤ α := hα.1.1
  have hα₁ : α < 1 := hα.1.2
  let x := 2*α
  let y := Int.fract x
  let b := ⌊x⌋₊
  let j := ⌊(2:ℝ)^(L+1)*y⌋₊
  have hx₀ : 0 ≤ x := by dsimp [x]; linarith
  have hx₁ : x < (2:ℕ) := by dsimp [x]; push_cast; linarith
  have hy₀ : 0 ≤ y := Int.fract_nonneg _
  have hy₁ : y < 1 := Int.fract_lt_one _
  have hb : b ∈ range 2 := mem_range.2 ((Nat.floor_lt hx₀).2 hx₁)
  have hj : j ∈ range (2^(L+1)) := by
    apply Finset.mem_range.mpr ((Nat.floor_lt (show 0 ≤ (2:ℝ)^(L+1)*y by positivity)).2 _)
    push_cast
    simpa using mul_lt_mul_of_pos_left hy₁ (by positivity : 0 < (2:ℝ)^(L+1))
  have hgood : j ∈ goodWords L (1/175) := by
    classical
    apply mem_filter.mpr
    refine ⟨hj,?_⟩
    have hc := word_of_point_count α L
    change (bitChanges L (word L j)).card = transitionCount α L at hc
    rw [hc]
    convert transitionCount_le α L hL hα.2 using 1
    norm_num [digitEta]
  refine mem_iUnion.2 ⟨(b,j),mem_iUnion.2 ⟨mem_product.mpr ⟨hb,hgood⟩,?_⟩⟩
  have he : x = (b:ℝ)+y := by
    dsimp [y,b]
    rw [show (⌊x⌋₊:ℝ) = (⌊x⌋:ℤ) by exact_mod_cast Int.natCast_floor_eq_floor hx₀]
    unfold Int.fract
    ring
  have hjl : (j:ℝ) ≤ (2:ℝ)^(L+1)*y := Nat.floor_le (by positivity)
  have hjh : (2:ℝ)^(L+1)*y < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (2:ℝ)^(L+1) := by positivity
  have ha : (j:ℝ)/(2:ℝ)^(L+1) ≤ y := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  have hb' : y < ((j:ℝ)+1)/(2:ℝ)^(L+1) := (lt_div_iff₀ hp).mpr (by rwa [mul_comm])
  change α ∈ dyadicCell L b j
  unfold dyadicCell
  dsimp [x] at he
  exact ⟨by linarith,by linarith⟩

/-- **Lemma 6.3(i), finite scale.** The paper's high set has Lebesgue
measure at most `2⋅2^(-L+9L/175)` on one period. -/
theorem highSet_volume (L : ℕ) (hL : 1400 ≤ L) :
    volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖} ≤
      ENNReal.ofReal (2*(2:ℝ)^((-(L:ℝ))+(9/175:ℝ)*L)) := by
  let s := (range 2).product (goodWords L (1/175))
  have hc : (s.card:ℝ) ≤ 4*binomialBall L (1/175) := by
    dsimp [s]
    rw [card_product,card_range,Nat.cast_mul]
    push_cast
    linarith [card_goodWords L (1/175)]
  refine (measure_mono (highSet_covered L hL)).trans ((measure_biUnion_finset_le s
    (fun p => dyadicCell L p.1 p.2)).trans ?_)
  simp_rw [volume_dyadicCell]
  have hnn : ∀ p ∈ s, 0 ≤ (fun _ : ℕ × ℕ => 1/(2:ℝ)^(L+2)) p := fun _ _ => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hl : (s.card:ℝ) ≤ 4*(2:ℝ)^((9/175:ℝ)*L) :=
    hc.trans (mul_le_mul_of_nonneg_left (binomialBall_full L) (by norm_num))
  have hden : (2:ℝ)^(L+2) = 4*2^L := by rw [pow_add]; ring
  calc
    _ ≤ (4*(2:ℝ)^((9/175:ℝ)*L))*(1/(2:ℝ)^(L+2)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (2:ℝ)^((-(L:ℝ))+(9/175:ℝ)*L) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
        Real.rpow_natCast,hden]
      field_simp
    _ ≤ _ := by
      have hp : 0 ≤ (2:ℝ)^((-(L:ℝ))+(9/175:ℝ)*L) := by positivity
      linarith

end E8
