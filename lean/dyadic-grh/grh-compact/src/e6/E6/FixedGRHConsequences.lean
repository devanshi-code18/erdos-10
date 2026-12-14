import E6.GRH
import DyadicGRH.TwistMain

/-! # Proposition 8.7 from the restricted additive estimate

The two consequences use Dirichlet arcs at height `√X`; they do not require the
unrestricted major-arc estimate for all moduli and offsets. The window is
exactly `[3X/4,2X]` with the original integer ceilings and floors.
-/

namespace Erdos10.GRH
open Filter Finset
open scoped Classical Topology
noncomputable section

/-- The integer immediately below the first integer in the closed prime window. -/
def lowerIndex (X : ℝ) : ℕ := ⌈3*X/4⌉₊-1

lemma lowerIndex_le {X : ℝ} (hX : 2≤X) : (lowerIndex X:ℝ)≤3*X/4 := by
  have hy : 0<3*X/4 := by linarith
  have hc : 1≤⌈3*X/4⌉₊ := Nat.ceil_pos.mpr hy
  unfold lowerIndex
  rw [Nat.cast_sub hc,Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hy.le]

lemma Icc_lower_subset {X : ℝ} (hX : 2≤X) : Icc 1 (lowerIndex X)⊆Icc 1 ⌊2*X⌋₊ := by
  have hb : 0≤2*X := by linarith
  have hL := lowerIndex_le hX
  have h : lowerIndex X≤⌊2*X⌋₊ := (Nat.le_floor_iff hb).mpr (by linarith)
  exact Icc_subset_Icc_right h

lemma Irange_eq_prefix_sdiff {X : ℝ} (hX : 2≤X) :
    Irange X=Icc 1 ⌊2*X⌋₊ \ Icc 1 (lowerIndex X) := by
  have hc : 1≤⌈3*X/4⌉₊ := Nat.ceil_pos.mpr (by linarith)
  ext m
  simp only [Irange,lowerIndex,Finset.mem_sdiff,mem_Icc]
  omega

lemma ee_eq_signedPhase (t : ℝ) : ee t=DyadicGRH.signedPhase t := by
  unfold ee DyadicGRH.signedPhase
  congr 1
  push_cast
  ring

lemma S_eq_signedPrefix_sub {X : ℝ} (hX : 2≤X) (α : ℝ) :
    S X α=DyadicGRH.signedPrefixLambda (2*X) α-
      DyadicGRH.signedPrefixLambda (lowerIndex X) α := by
  unfold S DyadicGRH.signedPrefixLambda
  simp only [Irange_eq_prefix_sdiff hX,ee_eq_signedPhase,Nat.floor_natCast]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff (Icc_lower_subset hX))

lemma v_eq_signedPrefix_sub {X : ℝ} (hX : 2≤X) (β : ℝ) :
    v X β=DyadicGRH.signedPrefixV (2*X) β-DyadicGRH.signedPrefixV (lowerIndex X) β := by
  unfold v DyadicGRH.signedPrefixV
  simp only [Irange_eq_prefix_sdiff hX,ee_eq_signedPhase,Nat.floor_natCast]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff (Icc_lower_subset hX))

/-- Subtract two checked prefix estimates, with no change of scale. -/
theorem dirichletArcMajor_of_signedAdditive (hAdd : DyadicGRH.SignedAdditiveGRH) : DirichletArcMajorBound := by
  obtain ⟨C,hC,h⟩ := hAdd
  refine ⟨2*C,by positivity,?_⟩
  intro X hX q hq hqX a ha β hβ
  let z : ℝ := (a:ℝ)/q+β
  let c := ((ArithmeticFunction.moebius q : ℝ)/(Nat.totient q:ℝ):ℂ)
  have h0 : 0≤2*X := by linarith
  have hU := h X hX (2*X) h0 le_rfl q hq hqX a ha β hβ
  have hL := h X hX (lowerIndex X) (Nat.cast_nonneg _)
    ((lowerIndex_le hX).trans (by linarith)) q hq hqX a ha β hβ
  change ‖S X z-c*v X β‖≤_
  rw [S_eq_signedPrefix_sub hX,v_eq_signedPrefix_sub hX]
  rw [show ∀ u l U L : ℂ, u-l-c*(U-L)=(u-c*U)-(l-c*L) by intros; ring]
  exact ((norm_sub_le _ _).trans (add_le_add hU hL)).trans_eq (by ring)

/-- Proposition 8.7(i), using just the restricted additive premise. -/
theorem prop_fixed_grh_i_of_signedAdditive (hAdd : DyadicGRH.SignedAdditiveGRH) : FixedLocalBound :=
  prop_fixed_grh_i_of_dirichlet_arc (dirichletArcMajor_of_signedAdditive hAdd)

/-- Proposition 8.7(i) with the restricted additive estimate proved on the public pin. -/
theorem prop_fixed_grh_i_grhLean : FixedLocalBound :=
  prop_fixed_grh_i_of_signedAdditive DyadicGRH.signedAdditiveGRH_grhLean

/-- Proposition 8.7(ii) with the restricted additive estimate proved on the public pin. -/
theorem prop_fixed_grh_ii_grhLean (δ : ℝ) (hδ : 0<δ) (hδ4 : δ<1/4) :
    ∀ ε>0, ∀ᶠ X in atTop, ∀ α : ℝ,
      ‖S X α-SQ X (X^((1:ℝ)/4-δ)) α‖≤X^((3:ℝ)/4+δ+ε) :=
  prop_fixed_grh_ii_of_local prop_fixed_grh_i_grhLean δ hδ hδ4

end
end Erdos10.GRH
