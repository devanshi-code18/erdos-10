import E6.PRWindowPrimePowers
import E6.SignedPrimeWindow
import E6.SignedPrimePNT

/-! # The exact `PintzRuzsaInput` and the original window density deduction -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance
open scoped Classical Topology
noncomputable section

/-- The same coefficient as in `PintzRuzsaInput`, without its arbitrary slack. -/
def prWindowCoeff (k : ℕ) (d : ℝ) : ℝ := 2*(1+d)+814/100*rhoPR^(2*k-2)

lemma prWindowCoeff_nonneg (k : ℕ) {d : ℝ} (hd : 0≤d) : 0≤prWindowCoeff k d := by
  unfold prWindowCoeff rhoPR
  positivity

lemma prWindowCoeff_mono (k : ℕ) {d e : ℝ} (h : d≤e) : prWindowCoeff k d≤prWindowCoeff k e := by
  unfold prWindowCoeff
  linarith only [h]

/-- Keep every ordered tuple and restore its original von Mangoldt coefficient. -/
theorem pintzRuzsaInput_of_primeMoment {k : ℕ} (hk : 0<k) {d Δ : ℝ} (hd : 0≤d) (hdΔ : d≤Δ)
    (hp : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (∑ n∈targets X,RPsum (tupleShifts k X) n^2)≤
        (prWindowCoeff k d+ε)*X*((tupleShifts k X).length:ℝ)^2) :
    PintzRuzsaInput k Δ (tupleShifts k) := by
  intro ε hε
  have h := prWindow_vonMangoldt_of_prime hk (prWindowCoeff_nonneg k hd) hp ε hε
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X h hX
  have hh := add_le_add_left (prWindowCoeff_mono k hdΔ) ε
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh hX) (sq_nonneg ((tupleShifts k X).length:ℝ))
  exact h.trans (by simpa only [prWindowCoeff] using hc)

/-- Feed the derived second moment into the original 1.1017% window deduction. -/
theorem x3_k10_density_of_exact_window (hAdd : DyadicGRH.SignedAdditiveGRH)
    (h10 : DeltaK 10≤10979/10000000) (hPR : PintzRuzsaInput 10 (DeltaK 10) (tupleShifts 10)) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(11017/1000000+ε)*(X/2) := by
  have hPNT := primeNumber_of_primeAdditive (primeAdditiveEstimate_of_grh .prefix hAdd)
  exact x3_k10_density (DeltaK 10) (DeltaK_nonneg 10) h10 (tupleShifts 10) (tupleShifts_good 10)
    (prWindow_pntInput (by decide : 0<10) hPNT) hPR (eventually_tupleShifts_length 10)

end
end Erdos10.Explicit.Signed
