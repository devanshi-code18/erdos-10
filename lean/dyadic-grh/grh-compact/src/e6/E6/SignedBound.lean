import E6.SignedDiagonal

/-! # Signed fixed-budget density: assembly from the named analytic estimates -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical

noncomputable section

def rate : ℝ := (501/1000)*Real.log 2

lemma exception_volume (h : LiLiuProp52) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℕ, 0<L → volume.real (exceptional (25/32) L)≤C*Real.exp (-rate*(L:ℝ)) :=
  h (25/32) (by norm_num) (by norm_num) rate (by unfold rate; positivity) deviationRate_lower

lemma eventual_second_moment (w : Layout)
    (hL : ∀ᶠ X : ℝ in atTop, 0<bitLength X)
    (hscale : ∀ C : ℝ, 0≤C → ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      C*X^(15001/10000:ℝ)*Real.exp (-rate*(bitLength X:ℝ))≤ε*X)
    (hmaj : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      ∫ α in major X,signedDensity w X α≤(2*(1+localCap)+ε)*X)
    (hseed : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      ∫ α in minor X,monomialDensity w X 1 α≤(seedCap w+ε)*X)
    (hsup : MinorSupInput w) (hLit : LiLiuProp52) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (∑ n∈outputTargets w X,signedCount w X n^2)≤(secondCap w+ε)*X := by
  obtain ⟨C,hC,hsup⟩ := hsup
  obtain ⟨K,hK,hE⟩ := exception_volume hLit
  intro ε he
  have hm : 0 ≤ mCap := by norm_num [mCap]
  have hm₁ : mCap≤1 := by norm_num [mCap]
  have hη : 0<ε/3 := by positivity
  filter_upwards [hL,hscale (16*C*K) (by positivity) (ε/3) hη,hmaj (ε/3) hη,
    hseed (ε/3) hη,hsup,eventually_ge_atTop (0:ℝ)] with X hL hs ha hmnr hS hX
  let B : ℝ := C*X^(15001/10000:ℝ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hex : volume.real (exceptional (25/32) (bitLength X))*(16*B)≤(ε/3)*X := by
    have H := mul_le_mul_of_nonneg_right (hE _ hL) (show 0≤16*B by positivity)
    exact H.trans (by convert hs using 1; dsimp [B]; ring)
  have hI := (signedCount_sq_le_integral w X).trans (signed_integral_split w X B hB hS)
  have hh := mul_le_mul_of_nonneg_left hmnr hm
  have hrest : mCap*(ε/3)*X≤(ε/3)*X := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm₁) (mul_nonneg hη.le hX)]
  unfold secondCap
  nlinarith only [hI,ha,hh,hex,hrest]

/-- Named common analytic inputs. First moments and the logarithmic diagonal are derived
from the ordinary prime number theorem. The 9/10 major moments are pure moments.
No Hardy–Littlewood pair asymptotic or localization of the sharper prefix sieve is assumed. -/
structure CircleInputs (w : Layout) (A₁ : ℝ) : Prop where
  pnt : PrimeNumberInput
  principal : PrincipalRawInput w
  remote9 : RemoteMajorInput w 9
  remote10 : RemoteMajorInput w 10
  seedMajor : OnePowerMajorInput w A₁
  singular : SingularAverageInput A₁
  minorSup : MinorSupInput w

/-- Deduction with the finite-length scale lemmas supplied separately, to keep the
analytic interfaces free of the choice of cutoff asymptotics. -/
theorem signed_density_core (w : Layout) (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (hcap₉ : DeltaK 9≤delta9cap) (hcap₁₀ : DeltaK 10≤delta10cap)
    (hL : ∀ᶠ X : ℝ in atTop, 0<bitLength X)
    (hscale : ∀ C : ℝ, 0≤C → ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      C*X^(15001/10000:ℝ)*Real.exp (-rate*(bitLength X:ℝ))≤ε*X)
    (hcirc : CircleInputs w A₁) (hLit : LiLiuProp52)
    (hpair : ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∀ i∈range (bitLength X),∀ j∈(range (bitLength X)).erase i,
      wPair (inputPrimes w X) (gap i j)≤(pairFactor w+ε)*X*singularSeries (gap i j)) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(densityCap w+ε)*(X/2) := by
  have htotal := onePower_total w A₁ hA₀ hL hpair hcirc.singular
    (normalized_diagonal w (log_diagonal_of_pnt w hcirc.pnt))
  have hseed := onePower_minor w A₁ hA₁ htotal hcirc.seedMajor
  have hmaj := signed_major_bound w
    (principal_major_of_localization w (principal_localization_of_raw w hcirc.principal))
    hcirc.remote9 hcirc.remote10 hcap₉ hcap₁₀
  have hs := failures_of_moments w (secondCap w) (secondCap_pos w)
    (signed_first w (first_moment_of_pnt w hcirc.pnt))
    (eventual_second_moment w hL hscale hmaj hseed hcirc.minorSup hLit)
  intro ε hε
  filter_upwards [hs ε hε,eventually_ge_atTop (0:ℝ)] with X hX h₀
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith only [final_numeric w]) (by positivity))

end
end Erdos10.Explicit.Signed
