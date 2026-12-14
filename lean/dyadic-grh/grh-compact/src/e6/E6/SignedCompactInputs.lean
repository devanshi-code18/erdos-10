import E6.SignedCompactLimits
import E6.SignedPrimePNT

/-! # The compact core inputs derived from the additive estimate -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

lemma grh_compact_prime (w : Layout) (h : PrimeAdditiveEstimate w) :
    CompactPrimeInput (inputPrimes w) w := by
  obtain ⟨C,hC,h⟩ := h
  intro Q T hT η hη
  let K := C*Real.sqrt Q*Real.sqrt (1+T)
  have hK : 0≤K := by dsimp [K]; positivity
  let e := η/(K+1)
  have he : 0<e := by dsimp [e]; positivity
  have he' : K*e≤η := by
    have hh : e*(K+1)=η := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,he.le]
  filter_upwards [h,eventual_log_sq_le_sqrt e he,eventually_ge_atTop (max 1 (max ((Q:ℝ)^2) (((Q:ℝ)*T)^2)))]
    with X h hlog hX
  intro u hu β hβ
  obtain ⟨hq,hqQ,hb,hcop⟩ := mem_centersAt.mp hu
  have hX1 : 1≤X := (le_max_left _ _).trans hX
  have hx : 0<X := by linarith
  have hqr : 0<(u.1:ℝ) := by exact_mod_cast hq
  have hq₁ : (u.1:ℝ)≤Q := by exact_mod_cast hqQ
  have h1 : (Q:ℝ)≤Real.sqrt X := (Real.le_sqrt (by positivity) hx.le).2
    ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have h2 : (Q:ℝ)*T≤Real.sqrt X := (Real.le_sqrt (by positivity) hx.le).2
    ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have ht : T/X≤1/((u.1:ℝ)*Real.sqrt X) := by
    apply (div_le_div_iff₀ hx (by positivity)).2
    have hh := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hq₁ hT.le).trans h2) (Real.sqrt_nonneg X)
    nlinarith only [hh,Real.sq_sqrt hx.le]
  have hgcd : Int.gcd (u.2:ℤ) (u.1:ℤ)=1 := by simpa [Int.gcd_natCast_natCast] using hcop
  have hmodel := h u.1 hq (hq₁.trans h1) (u.2:ℤ) hgcd β (hβ.trans ht)
  have hβ' : |β| * X≤T := (le_div_iff₀ hx).mp hβ
  have hr1 : Real.sqrt ((u.1:ℝ)*X)≤Real.sqrt Q*Real.sqrt X := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hq₁ hx.le)
  have hr2 : Real.sqrt (1+|β| * X)≤Real.sqrt (1+T) := Real.sqrt_le_sqrt (by linarith)
  change ‖S w X (center u+β)-arcCoeff u.1*V w X β‖≤_
  have hb' : C*Real.sqrt ((u.1:ℝ)*X)*Real.sqrt (1+|β| * X)*(Real.log X)^2 ≤
      K*Real.sqrt X*(Real.log X)^2 := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hr1 hC.le) hr2 (Real.sqrt_nonneg _) (by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.log X))
    dsimp [K]
    nlinarith only [hh']
  refine (show ‖S w X (center u+β)-arcCoeff u.1*V w X β‖≤_ by simpa [center] using hmodel).trans
    (hb'.trans ?_)
  calc
    _ ≤ K*Real.sqrt X*(e*Real.sqrt X) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = K*e*X := by rw [show K*Real.sqrt X*(e*Real.sqrt X)=K*e*(Real.sqrt X)^2 by ring,Real.sq_sqrt hx.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right he' hx.le

lemma compactPhase_of_lipschitz (L : ℝ→ℕ) (lim : (ℕ×ℕ)→ℂ) (g : ℂ→ℝ) {D : ℝ} (hD : 0≤D)
    (hLip : ∀ u v : ℂ, ‖u‖≤1 → ‖v‖≤1 → |g u-g v|≤ D*‖u-v‖)
    (ht : Tendsto L atTop atTop) (hℓ : ∀ᶠ X : ℝ in atTop, L X≤LL X)
    (hC : ∀ Q u, u∈centersAt Q → arcCoeff u.1≠0 →
      ‖lim u‖≤1 ∧ Tendsto (fun X : ℝ=>dyadic (L X) (center u)) atTop (nhds (lim u))) :
    CompactPhaseInput L lim g := by
  intro Q T hT ε he
  let η := ε/(2*(D+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hs := core_length_freeze L ht hℓ T hT.le η hη
  have hAll : ∀ᶠ X : ℝ in atTop, ∀ u∈centersAt Q, arcCoeff u.1≠0 →
      ‖dyadic (L X) (center u)-lim u‖≤η := by
    apply (eventually_all_finset (centersAt Q)).2
    intro u hu
    by_cases h : arcCoeff u.1=0
    · exact Eventually.of_forall (fun _ hn=>False.elim (hn h))
    · obtain ⟨h₁,h₂⟩ := hC Q u hu h
      filter_upwards [Metric.tendsto_nhds.1 h₂ η hη] with X hh _
      exact (by simpa only [dist_eq_norm] using hh.le)
  filter_upwards [hs,hAll] with X hs hAll
  intro u hu β hβ hne
  have h₁ := hs (center u) β hβ
  have h₂ := hAll u hu hne
  have h := norm_add_le (dyadic (L X) (center u+β)-dyadic (L X) (center u)) (dyadic (L X) (center u)-lim u)
  rw [sub_add_sub_cancel] at h
  apply (hLip _ _ (norm_dyadic_le _ _) (hC Q u hu hne).1).trans
  have hA := mul_le_mul_of_nonneg_left (show ‖dyadic (L X) (center u+β)-lim u‖≤2*η by linarith only [h,h₁,h₂]) hD
  have hη' : η*(2*(D+1))=ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hA,hη',hη.le]


end
end Erdos10.Explicit.Signed
