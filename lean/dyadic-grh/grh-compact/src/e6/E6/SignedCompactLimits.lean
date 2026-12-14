import E6.SignedCompactTransfer
import E6.SignedFreezeAssembly

/-! # From finite compact cores to the exhausted normalized major moments -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def compactTotal (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (Q : ℕ) : ℝ :=
  ∑ u∈centersAt Q,cellWeight u*denSize u*g (lim u)

lemma denSize_half (u : ℕ×ℕ) : (1/2:ℝ)≤denSize u := by unfold denSize; split_ifs <;> norm_num

lemma denSize_nonneg (u : ℕ×ℕ) : 0≤denSize u := (by norm_num : (0:ℝ)≤1/2).trans (denSize_half u)

lemma compactTotal_nonneg (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (hg : ∀ z, 0≤g z) (Q : ℕ) : 0≤compactTotal lim g Q :=
  sum_nonneg (fun u _=>mul_nonneg (mul_nonneg (sq_nonneg _) (denSize_nonneg u)) (hg _))

lemma compactTotal_mono (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (hg : ∀ z, 0≤g z) : Monotone (compactTotal lim g) := by
  intro Q R hQR
  unfold compactTotal
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨h,h',hb,hc⟩ := mem_centersAt.mp hu
    exact mem_centersAt.mpr ⟨h,h'.trans hQR,hb,hc⟩
  · intro u _ _
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (denSize_nonneg u)) (hg _)

lemma compactTotal_le_limit (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (hg : ∀ z, 0≤g z) {C : ℝ}
    (h : Tendsto (compactTotal lim g) atTop (nhds C)) (Q : ℕ) : compactTotal lim g Q≤C := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop Q] with R hR
  exact compactTotal_mono lim g hg hR

lemma compactModel_bounds (w : Layout) (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) (hg : ∀ z, 0≤g z)
    (Q : ℕ) {X T : ℝ} (hx : 0<X) (hT : 0<T) (ht : T/X≤1/2) :
    (((modelRange w X).card:ℝ)-X/T)*compactTotal lim g Q≤compactModel w lim g Q T X ∧
    compactModel w lim g Q T X≤((modelRange w X).card:ℝ)*compactTotal lim g Q := by
  let A : ℝ := ((modelRange w X).card:ℝ)
  have hwt (u : ℕ×ℕ) : 0≤cellWeight u*g (lim u) := mul_nonneg (sq_nonneg _) (hg _)
  unfold compactModel compactTotal
  constructor
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro u hu
    have hL := (compactBeta_energy w hx hT ht hu).1
    have hH : X/(2*T)≤(X/T)*denSize u := by
      calc
        _ = (X/T)*(1/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (denSize_half u) (by positivity)
    have hh := mul_le_mul_of_nonneg_left (show A*denSize u-(X/T)*denSize u≤
        ∫ β in compactBeta X T u,‖V w X β‖^2 by linarith only [hL,hH]) (hwt u)
    convert hh using 1 <;> ring
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro u hu
    have h := mul_le_mul_of_nonneg_left (compactBeta_energy w hx hT ht hu).2 (hwt u)
    convert h using 1 <;> ring

lemma core_half_eventually (T : ℝ) : ∀ᶠ X : ℝ in atTop, 0<X ∧ T/X≤1/2 := by
  filter_upwards [eventually_ge_atTop (max 1 (2*T))] with X hX
  have h₁ : 1≤X := (le_max_left _ _).trans hX
  have h₂ : 2*T≤X := (le_max_right _ _).trans hX
  have hx : 0<X := by linarith
  exact ⟨hx,(div_le_iff₀ hx).2 (by linarith)⟩

lemma compact_limit_upper (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (w : Layout) (lim : (ℕ×ℕ)→ℂ)
    (g : ℂ→ℝ) (hg : Continuous g) (hG : ∀ z,0≤g z) {B : ℝ} (hB : 0≤B)
    (hbound : ∀ z, ‖z‖≤1 → |g z|≤B) (hS : CompactPrimeInput A w) (hF : CompactPhaseInput L lim g)
    (Q : ℕ) {T C : ℝ} (hT : 0<T) (hC : compactTotal lim g Q≤C) :
    ∀ ε>0, ∀ᶠ X in atTop, compactActual A L g Q T X≤(C+ε)*X := by
  intro ε he
  let a := compactTotal lim g Q
  have ht : Tendsto (fun X : ℝ => ((modelRange w X).card:ℝ)/X*a) atTop (nhds a) := by
    simpa only [one_mul] using (model_length_ratio w).mul (tendsto_const_nhds (x := a))
  have h' := (tendsto_order.1 ht).2 (C+ε/2) (by linarith only [he,hC])
  filter_upwards [h',compactActual_close_model A L w lim g hg B hB hbound hS hF Q T hT (ε/2) (by positivity),
    core_half_eventually T] with X h' hE hX
  have hmul := mul_le_mul_of_nonneg_right h'.le hX.1.le
  have hrec : ((modelRange w X).card:ℝ)/X*a*X=((modelRange w X).card:ℝ)*a := by field_simp [hX.1.ne']
  rw [hrec] at hmul
  exact (show compactActual A L g Q T X≤compactModel w lim g Q T X+(ε/2)*X by linarith only [(abs_le.mp hE).2]).trans
    (by nlinarith only [hmul,(compactModel_bounds w lim g hG Q hX.1 hT hX.2).2])

lemma compact_limit_lower (A : ℝ→Finset ℕ) (L : ℝ→ℕ) (w : Layout) (lim : (ℕ×ℕ)→ℂ)
    (g : ℂ→ℝ) (hg : Continuous g) (hG : ∀ z,0≤g z) {B : ℝ} (hB : 0≤B)
    (hbound : ∀ z, ‖z‖≤1 → |g z|≤B) (hS : CompactPrimeInput A w) (hF : CompactPhaseInput L lim g)
    {C : ℝ} (hC : Tendsto (compactTotal lim g) atTop (nhds C)) :
    ∀ ε>0, ∀ᶠ r : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      (C-ε)*X≤compactActual A L g r ((r:ℝ)+1) X := by
  intro ε he
  have hp : Tendsto (fun r : ℕ => (r:ℝ)+1) atTop atTop := by
    exact tendsto_atTop_mono' _ (Eventually.of_forall (fun r : ℕ => show (r:ℝ)≤(r:ℝ)+1 by linarith))
      tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun r : ℕ => 1-1/((r:ℝ)+1)) atTop (nhds 1) := by
    have hi : Tendsto (fun r : ℕ => ((r:ℝ)+1)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hp
    simpa only [one_div,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hi
  have hh : Tendsto (fun r : ℕ => (1-1/((r:ℝ)+1))*compactTotal lim g r) atTop (nhds C) := by
    simpa only [one_mul] using hd.mul hC
  filter_upwards [(tendsto_order.1 hh).1 (C-ε/2) (by linarith)] with r hr
  let T : ℝ := (r:ℝ)+1
  let a := compactTotal lim g r
  have hT : 0<T := by dsimp [T]; positivity
  have h' : Tendsto (fun X : ℝ => (((modelRange w X).card:ℝ)/X-1/T)*a) atTop (nhds ((1-1/T)*a)) :=
    ((model_length_ratio w).sub (tendsto_const_nhds (x := 1/T))).mul (tendsto_const_nhds (x := a))
  filter_upwards [(tendsto_order.1 h').1 (C-ε/2) hr,core_half_eventually T,
    compactActual_close_model A L w lim g hg B hB hbound hS hF r T hT (ε/2) (by positivity)]
    with X h' hX hE
  have hmul := mul_le_mul_of_nonneg_right h'.le hX.1.le
  have hrec : (((modelRange w X).card:ℝ)/X-1/T)*a*X=(((modelRange w X).card:ℝ)-X/T)*a := by
    field_simp [hX.1.ne',hT.ne'] <;> ring
  rw [hrec] at hmul
  have hm := (compactModel_bounds w lim g hG r hX.1 hT hX.2).1
  change _ ≤ compactActual A L g r T X
  linarith only [hmul,hm,(abs_le.mp hE).1]

end
end Erdos10.Explicit.Signed
