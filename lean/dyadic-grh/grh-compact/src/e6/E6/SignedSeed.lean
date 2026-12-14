import E6.SignedArcs
import E6.SignedPairs
import E6.SignedScale

/-! # One-power minor-arc seed, with a separate pair estimate for each layout -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Topology Classical

noncomputable section

def singularAverage (L : ℕ) : ℝ :=
  (∑ i∈range L,∑ j∈(range L).erase i,singularSeries (gap i j))/(L:ℝ)^2

/-- The separate uniform Selberg upper sieve for the dyadic prime window. -/
def SelbergWindowInput : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0 < h → Even h → h < (2^(bitLength X):ℕ) →
    wPair (inputPrimes .window X) h ≤ (4+ε)*X*singularSeries h

/-- Romanoff's singular-series average for nonzero differences of two powers of two. -/
def SingularAverageInput (A₁ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop, singularAverage (bitLength X) ≤ A₁+ε

/-- The prime number theorem diagonal bound in the actual prime range. -/
def LogDiagonalInput (w : Layout) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (∑ p∈inputPrimes w X, Real.log (p:ℝ)^2) ≤ (1+ε)*X*Real.log X

/-- PNT diagonal, normalized by `L`; `log X/L → log 2`. -/
def OnePowerDiagInput (w : Layout) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (∑ p∈inputPrimes w X, Real.log (p:ℝ)^2)/(bitLength X:ℝ) ≤ (Real.log 2+ε)*X

lemma normalized_diagonal (w : Layout) (h : LogDiagonalInput w) : OnePowerDiagInput w := by
  intro ε he
  let η := min 1 (ε/(Real.log 2+2))
  have hd : 0<Real.log 2+2 := by positivity
  have hη : 0<η := lt_min (by norm_num) (div_pos he hd)
  have hη₁ : η≤1 := min_le_left _ _
  have he' : η*(Real.log 2+2)≤ε := (le_div_iff₀ hd).1 (min_le_right _ _)
  have hc : (1+η)*(Real.log 2+η)≤Real.log 2+ε := by
    nlinarith only [he',mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
  have hr := (tendsto_order.1 log_div_bitLength).2 (Real.log 2+η) (by linarith)
  filter_upwards [h η hη,hr,eventually_ge_atTop (0:ℝ)] with X hh hratio hX
  calc
    _ ≤ ((1+η)*X*Real.log X)/(bitLength X:ℝ) := div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    _ = (1+η)*X*(Real.log X/(bitLength X:ℝ)) := by rw [mul_div_assoc]
    _ ≤ (1+η)*X*(Real.log 2+η) := mul_le_mul_of_nonneg_left hratio.le (by positivity)
    _ = ((1+η)*(Real.log 2+η))*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hX

lemma wPair_nonneg (A : Finset ℕ) (h : ℕ) : 0≤wPair A h := by
  apply sum_nonneg
  intro pp _
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma gap_lt {i j L : ℕ} (hi : i<L) (hj : j<L) : gap i j < 2^L := by
  have hi' : jump i ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have hj' : jump j ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  have hpi : 0<jump i := by unfold jump; positivity
  have hpj : 0<jump j := by unfold jump; positivity
  unfold gap
  omega

lemma pair_bound_window (h : SelbergWindowInput) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ i ∈ range (bitLength X), ∀ j ∈ (range (bitLength X)).erase i,
      wPair (inputPrimes .window X) (gap i j) ≤ (pairFactor .window+ε)*X*singularSeries (gap i j) := by
  intro ε he
  filter_upwards [h ε he] with X hX
  intro i hi j hj
  exact hX _ (gap_pos (Ne.symm (ne_of_mem_erase hj))) (gap_even _ _)
    (gap_lt (mem_range.mp hi) (mem_range.mp (mem_of_mem_erase hj)))

lemma pair_bound_prefix (h : JohnstonTrudgianProp2)
    (hscale : ∀ᶠ X : ℝ in atTop, (2^(bitLength X):ℕ)<⌊X⌋₊) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ i ∈ range (bitLength X), ∀ j ∈ (range (bitLength X)).erase i,
      wPair (inputPrimes .prefix X) (gap i j) ≤ (pairFactor .prefix+ε)*X*singularSeries (gap i j) := by
  intro ε he
  filter_upwards [prefixPair_weighted h ε he,hscale,eventually_ge_atTop (2:ℝ)] with X hX hscale hX₂
  intro i hi j hj
  have hb := hX (gap i j) (gap_pos (Ne.symm (ne_of_mem_erase hj)))
    ((gap_lt (mem_range.mp hi) (mem_range.mp (mem_of_mem_erase hj))).trans hscale) (gap_even i j)
  have hN : 0 < (⌊X⌋₊:ℝ) := by
    have hn : 2 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by norm_cast)
    exact_mod_cast (show 0<⌊X⌋₊ by omega)
  have hn : 0≤(pairFactor .prefix+ε)*singularSeries (gap i j) := by
    apply nonneg_of_mul_nonneg_left _ hN
    exact (wPair_nonneg _ _).trans hb
  calc
    _ ≤ (pairFactor .prefix+ε)*singularSeries (gap i j)*(⌊X⌋₊:ℝ) := hb
    _ ≤ (pairFactor .prefix+ε)*singularSeries (gap i j)*X :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hn
    _ = _ := by ring

lemma onePower_total (w : Layout) (A₁ : ℝ) (hA₁ : 0≤A₁)
    (hL : ∀ᶠ X : ℝ in atTop, 0<bitLength X)
    (hpair : ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ i ∈ range (bitLength X), ∀ j ∈ (range (bitLength X)).erase i,
      wPair (inputPrimes w X) (gap i j) ≤ (pairFactor w+ε)*X*singularSeries (gap i j))
    (hsing : SingularAverageInput A₁) (hdiag : OnePowerDiagInput w) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      ∫ α in unitInterval,monomialDensity w X 1 α ≤ (pairFactor w*A₁+Real.log 2+ε)*X := by
  intro ε he
  let η : ℝ := min 1 (ε/(pairFactor w+A₁+2))
  have hc : 0≤pairFactor w := by cases w <;> norm_num [pairFactor]
  have hden : 0<pairFactor w+A₁+2 := by linarith
  have hη : 0<η := lt_min (by norm_num) (div_pos he hden)
  have hη1 : η≤1 := min_le_left _ _
  have hηε : η*(pairFactor w+A₁+2)≤ε := (le_div_iff₀ hden).1 (min_le_right _ _)
  have hslack : (pairFactor w+η)*(A₁+η)+Real.log 2+η≤pairFactor w*A₁+Real.log 2+ε := by
    nlinarith only [hηε,mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  filter_upwards [hpair η hη,hsing η hη,hdiag η hη,hL,eventually_ge_atTop (0:ℝ)] with X hp hs hd hLX hX
  let L := bitLength X
  let A := inputPrimes w X
  have hLr : 0<(L:ℝ) := by exact_mod_cast hLX
  have hp' : (∑ i∈range L,∑ j∈(range L).erase i,wPair A (gap i j)) ≤
      (pairFactor w+η)*X*(∑ i∈range L,∑ j∈(range L).erase i,singularSeries (gap i j)) := by
    simp only [Finset.mul_sum]
    exact sum_le_sum (fun i hi => sum_le_sum (hp i hi))
  have hf : (∫ α in unitInterval,monomialDensity w X 1 α) =
      ((L:ℝ)*∑ p∈A,Real.log (p:ℝ)^2+
        ∑ i∈range L,∑ j∈(range L).erase i,wPair A (gap i j))/(L:ℝ)^2 := by
    simpa only [unitInterval,monomialDensity,S,z,Nat.mul_one] using integral_one_power A L
  rw [hf,add_div]
  have hdiag' : (L:ℝ)*(∑ p∈A,Real.log (p:ℝ)^2)/(L:ℝ)^2 ≤ (Real.log 2+η)*X := by
    convert hd using 1
    field_simp [hLr.ne']; ring
  have hm := div_le_div_of_nonneg_right hp' (sq_nonneg (L:ℝ))
  rw [mul_div_assoc] at hm
  change _ ≤ (pairFactor w+η)*X*singularAverage L at hm
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0≤(pairFactor w+η)*X))
  calc
    _ ≤ ((pairFactor w+η)*(A₁+η)+Real.log 2+η)*X := by nlinarith only [hdiag',hm']
    _ ≤ _ := mul_le_mul_of_nonneg_right hslack hX

lemma onePower_minor (w : Layout) (A₁ : ℝ) (hA₁ : A₁≤a1cap)
    (htotal : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      ∫ α in unitInterval,monomialDensity w X 1 α ≤ (pairFactor w*A₁+Real.log 2+ε)*X)
    (hmaj : OnePowerMajorInput w A₁) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      ∫ α in minor X,monomialDensity w X 1 α ≤ (seedCap w+ε)*X := by
  intro ε he
  have hη : 0<ε/2 := by positivity
  have hc : 0≤pairFactor w-1 := by cases w <;> norm_num [pairFactor]
  have hseed := (add_le_add_left (mul_le_mul_of_nonneg_left hA₁ hc) ((2/3)*Real.log 2)).trans (seed_numeric w)
  filter_upwards [htotal (ε/2) hη,hmaj (ε/2) hη,eventually_ge_atTop (0:ℝ)] with X ht ha hX
  have hsplit := integral_inter_add_sdiff (arcRange_measurable X (Icc 1 ⌊cutoff X⌋₊))
    (mono_integrable w X 1 (show unitInterval⊆unitInterval from le_rfl))
  change (∫ α in unitInterval ∩ major X,monomialDensity w X 1 α)+
    (∫ α in minor X,monomialDensity w X 1 α)=(∫ α in unitInterval,monomialDensity w X 1 α) at hsplit
  rw [Set.inter_eq_right.mpr (show major X ⊆ unitInterval from arcRange_subset _ _)] at hsplit
  have h := mul_le_mul_of_nonneg_right hseed hX
  nlinarith only [ht,ha,hsplit,h]

end
end Erdos10.Explicit.Signed
