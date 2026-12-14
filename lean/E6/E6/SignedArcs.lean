import E6.SignedNumerics

/-! # Major-arc inputs and the signed Gram bound

The analytic inputs refer to the two individual pure moments, not the signed variance. The
nonprincipal major arcs are bounded by weighted Cauchy–Schwarz, with distinct caps at 9 and 10.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical

noncomputable section

def unitInterval : Set ℝ := Set.Icc 0 1

def cutoff (X : ℝ) : ℝ := X ^ (1/3:ℝ)/(Real.log X)^4

def arc (X : ℝ) (q b : ℕ) : Set ℝ :=
  Set.Icc ((b:ℝ)/q-cutoff X/((q:ℝ)*X)) ((b:ℝ)/q+cutoff X/((q:ℝ)*X))

def arcRange (X : ℝ) (Q : Finset ℕ) : Set ℝ := unitInterval ∩
  ⋃ q ∈ Q, ⋃ b ∈ (range (q+1)).filter (fun b => Nat.Coprime b q), arc X q b

def major (X : ℝ) : Set ℝ := arcRange X (Icc 1 ⌊cutoff X⌋₊)

def principal (X : ℝ) : Set ℝ := arcRange X (Icc 1 ⌊cutoff X⌋₊ ∩ Icc 1 2)

def remote (X : ℝ) : Set ℝ := major X \ principal X

def minor (X : ℝ) : Set ℝ := unitInterval \ major X

def monomialDensity (w : Layout) (X : ℝ) (j : ℕ) (α : ℝ) : ℝ :=
  ‖S w X α‖^2*‖z X α‖^(2*j)

def signedDensity (w : Layout) (X α : ℝ) : ℝ := ‖S w X α‖^2*‖signedPoly (z X α)‖^2

lemma arcRange_measurable (X : ℝ) (Q : Finset ℕ) : MeasurableSet (arcRange X Q) := by
  apply measurableSet_Icc.inter
  exact Finset.measurableSet_biUnion _ (fun _ _ => Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc))

lemma arcRange_subset (X : ℝ) (Q : Finset ℕ) : arcRange X Q ⊆ unitInterval := Set.inter_subset_left

lemma principal_subset (X : ℝ) : principal X ⊆ major X := by
  intro α h
  refine ⟨h.1,?_⟩
  rcases Set.mem_iUnion.mp h.2 with ⟨q,hq⟩
  rcases Set.mem_iUnion.mp hq with ⟨hq,hb⟩
  exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨(mem_inter.mp hq).1,hb⟩⟩

lemma phase_eq_ex' (t : ℝ) : phase t=ex t := rfl

lemma cont_S (w : Layout) (X : ℝ) : Continuous (S w X) := by
  unfold S primeSpectrum
  simp only [phase_eq_ex']
  exact continuous_finsetSum _ (fun p _ => continuous_const.mul (continuous_ex _))

lemma cont_dyadic (L : ℕ) : Continuous (dyadic L) := by
  unfold dyadic
  simp only [phase_eq_ex']
  exact (continuous_finsetSum _ (fun i _ => continuous_ex _)).div_const _

lemma cont_z (X : ℝ) : Continuous (z X) := cont_dyadic _

lemma cont_poly : Continuous signedPoly := by
  unfold signedPoly
  exact (((continuous_id : Continuous (fun z : ℂ => z)).pow 9).mul
    (continuous_id.sub (continuous_const : Continuous fun _ : ℂ => (correction:ℂ)))).div_const _

lemma mono_integrable (w : Layout) (X : ℝ) (j : ℕ) {T : Set ℝ} (hT : T ⊆ unitInterval) :
    IntegrableOn (monomialDensity w X j) T :=
  (((cont_S w X).norm.pow 2).mul ((cont_z X).norm.pow _)).integrableOn_Icc.mono_set hT

lemma signed_integrable (w : Layout) (X : ℝ) {T : Set ℝ} (hT : T ⊆ unitInterval) :
    IntegrableOn (signedDensity w X) T :=
  (((cont_S w X).norm.pow 2).mul ((cont_poly.comp (cont_z X)).norm.pow _)).integrableOn_Icc.mono_set hT

/-- The prime number theorem first moment, normalized by `L^j` and `X`, for the two counts.
The limit is two-sided, in particular for the term subtracted at `j = 9`. -/
def FirstMomentInput (w : Layout) : Prop :=
  ∀ j : ℕ, (j=9 ∨ j=10) → ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    |(∑ n ∈ outputTargets w X,count (inputPrimes w X) (bitLength X) j n)-X| ≤ ε*X

/-- The principal (`q = 1, 2`) major-arc mass. The localized polynomial tends to `P(1)=1`. -/
def PrincipalMajorInput (w : Layout) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in principal X,signedDensity w X α ≤ (2+ε)*X

/-- The pure monomial major-arc cap after removing `q = 1, 2`, from the diagonal
Ramanujan-series expansion, the fixed-q limit, and the GRH approximation error. -/
def RemoteMajorInput (w : Layout) (j : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in remote X,monomialDensity w X j α ≤ (2*DeltaK j+ε)*X

/-- The lower one-power major-arc bound includes the diagonal `log 2 / 3`. -/
def OnePowerMajorInput (w : Layout) (A₁ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (A₁+Real.log 2/3-ε)*X ≤ ∫ α in major X,monomialDensity w X 1 α

/-- The GRH minor-arc supremum with fixed positive exponent slack absorbing logarithms. -/
def MinorSupInput (w : Layout) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ α ∈ minor X,
    ‖S w X α‖^2 ≤ C*X^(15001/10000:ℝ)

lemma signed_first (w : Layout) (h : FirstMomentInput w) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (1-ε)*X≤∑ n∈outputTargets w X,signedCount w X n := by
  intro ε he
  have hη : 0 < ε/4 := by positivity
  filter_upwards [h 9 (Or.inl rfl) (ε/4) hη,h 10 (Or.inr rfl) (ε/4) hη,
    eventually_ge_atTop (0:ℝ)] with X h9 h10 hX
  have h9' := (abs_le.mp h9).2
  have h10' := (abs_le.mp h10).1
  simp only [signedCount,← sum_div,sum_sub_distrib,← Finset.mul_sum]
  apply (le_div_iff₀ (show 0<1-correction by norm_num [correction])).2
  norm_num [correction] at *
  nlinarith only [h9',h10',mul_nonneg he.le hX]

private lemma weighted_cs (u v U V a : ℝ) (hU : 0<U) (hV : 0<V) (ha : 0≤a) :
    (u+a*v)^2 ≤ (U+a*V)*(u^2/U+a*(v^2/V)) := by
  apply (le_of_mul_le_mul_right ?_ (mul_pos hU hV))
  have h : ((U+a*V)*(u^2/U+a*(v^2/V))-(u+a*v)^2)*(U*V)=a*(V*u-U*v)^2 := by
    field_simp [hU.ne',hV.ne']; ring
  nlinarith only [h,mul_nonneg ha (sq_nonneg (V*u-U*v))]

lemma signed_pointwise_major (w : Layout) (X α U V : ℝ) (hU : 0<U) (hV : 0<V) :
    signedDensity w X α ≤
      ((U+correction*V)/(1-correction)^2)*
        (monomialDensity w X 10 α/U+correction*(monomialDensity w X 9 α/V)) := by
  have hc : 0≤correction := by norm_num [correction]
  have hc' : 0<1-correction := by norm_num [correction]
  let ζ := z X α
  have hP : signedPoly ζ=(ζ^10-(correction:ℂ)*ζ^9)/(1-(correction:ℂ)) := by unfold signedPoly; ring
  have hden : ‖(1:ℂ)-(correction:ℂ)‖=1-correction := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc']
  have htri : ‖ζ^10-(correction:ℂ)*ζ^9‖ ≤ ‖ζ‖^10+correction*‖ζ‖^9 := by
    calc
      _ ≤ ‖ζ^10‖+‖(correction:ℂ)*ζ^9‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (weighted_cs (‖ζ‖^10) (‖ζ‖^9) U V correction hU hV hc)
  unfold signedDensity monomialDensity
  rw [hP,norm_div,hden,div_pow]
  calc
    _ ≤ ‖S w X α‖^2*((U+correction*V)*((‖ζ‖^10)^2/U+correction*((‖ζ‖^9)^2/V))/(1-correction)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; norm_num; ring

lemma signed_remote_bound (w : Layout) (h₉ : RemoteMajorInput w 9) (h₁₀ : RemoteMajorInput w 10)
    (hd₉ : DeltaK 9 ≤ delta9cap) (hd₁₀ : DeltaK 10 ≤ delta10cap) :
    ∀ᶠ X : ℝ in atTop, (∫ α in remote X,signedDensity w X α) ≤ 2*localCap*X := by
  let U : ℝ := 269299882/100000000000
  let V : ℝ := 425942542/100000000000
  have hU : 0<U := by norm_num [U]
  have hV : 0<V := by norm_num [V]
  have hu : 0<2*U^2-2*delta10cap := by norm_num [U,delta10cap]
  have hv : 0<2*V^2-2*delta9cap := by norm_num [V,delta9cap]
  have hcoef : 0≤(U+correction*V)/(1-correction)^2 := by unfold correction; positivity
  have hc : 0≤correction := by norm_num [correction]
  filter_upwards [h₉ _ hv,h₁₀ _ hu,eventually_ge_atTop (0:ℝ)] with X h9 h10 hX
  have h9' : (∫ α in remote X,monomialDensity w X 9 α)≤2*V^2*X := by
    exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  have h10' : (∫ α in remote X,monomialDensity w X 10 α)≤2*U^2*X := by
    exact h10.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  have hsub : remote X ⊆ unitInterval := Set.sdiff_subset.trans (arcRange_subset _ _)
  have hm : MeasurableSet (remote X) := (arcRange_measurable _ _).diff (arcRange_measurable _ _)
  have i10 := (mono_integrable w X 10 hsub).div_const U
  have i9 := ((mono_integrable w X 9 hsub).div_const V).const_mul correction
  calc
    _ ≤ ∫ α in remote X, ((U+correction*V)/(1-correction)^2)*
        (monomialDensity w X 10 α/U+correction*(monomialDensity w X 9 α/V)) :=
      setIntegral_mono_on (signed_integrable w X hsub) ((i10.add i9).const_mul _) hm
        (fun α _ => signed_pointwise_major w X α U V hU hV)
    _ = ((U+correction*V)/(1-correction)^2)*
        ((∫ α in remote X,monomialDensity w X 10 α)/U+
          correction*((∫ α in remote X,monomialDensity w X 9 α)/V)) := by
      rw [integral_const_mul,integral_add i10 i9,integral_const_mul,integral_div,integral_div]
    _ ≤ ((U+correction*V)/(1-correction)^2)*((2*U^2*X)/U+correction*((2*V^2*X)/V)) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h10' hU.le)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h9' hV.le) hc)) hcoef
    _ ≤ 2*localCap*X := by
      have hn : ((U+correction*V)/(1-correction)^2)*(2*U^2/U+correction*(2*V^2/V))≤2*localCap := by
        norm_num [U,V,localCap,correction]
      convert mul_le_mul_of_nonneg_right hn hX using 1
      ring

lemma signed_major_bound (w : Layout) (hp : PrincipalMajorInput w) (h9 : RemoteMajorInput w 9)
    (h10 : RemoteMajorInput w 10) (hd9 : DeltaK 9 ≤ delta9cap) (hd10 : DeltaK 10 ≤ delta10cap) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in major X,signedDensity w X α ≤ (2*(1+localCap)+ε)*X := by
  intro ε he
  filter_upwards [hp ε he,signed_remote_bound w h9 h10 hd9 hd10] with X h₁ h₂
  have hsplit := integral_inter_add_sdiff (arcRange_measurable X (Icc 1 ⌊cutoff X⌋₊ ∩ Icc 1 2))
    (signed_integrable w X (arcRange_subset X (Icc 1 ⌊cutoff X⌋₊)))
  change (∫ α in major X ∩ principal X,signedDensity w X α)+
    (∫ α in remote X,signedDensity w X α)=∫ α in major X,signedDensity w X α at hsplit
  rw [Set.inter_eq_right.mpr (principal_subset X)] at hsplit
  rw [← hsplit]
  linarith only [h₁,h₂,show (2+ε)*X+2*localCap*X=(2*(1+localCap)+ε)*X by ring]

end
end Erdos10.Explicit.Signed
