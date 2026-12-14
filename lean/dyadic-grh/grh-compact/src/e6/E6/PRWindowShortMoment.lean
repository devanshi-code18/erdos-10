import E6.SignedAdditiveAssembly
import E6.SignedPrimeWindow
import E6.SignedWitnessSeed
import E6.SignedPRTransferCor2
import E6.SignedTailAdapter
import E6.SignedRamanujanTail
import E6.SignedPolyCircle

/-!
# Shortened pure monomial energy in the dyadic window (Pintz–Ruzsa radius)

`prWindow_short_energy`: for every `k ≥ 2`, under the all-modulus additive estimate, the printed
Pintz–Ruzsa I §7 Cor. 1, and the window Selberg input,
`∫₀¹ |S(α)|² |z(α)|^{2k} ≤ (2(1+Δ_k) + 8.14·ρ^{2k−2} + ε) X` eventually, with `ρ = 0.716344`.

* principal arcs: `|z| ≤ 1` and `PrincipalRawInput.mass`;
* remote arcs: `remote_major_of_model` with `modelRemote_of_uniformTail`;
* minor arcs, off the radial bad set: `|z|^{2k} ≤ ρ^{2k−2}|z|²` (full-length radius
  `R = 0.71634375 > 0.7163435444776661` from the printed corollary, plus the shortened-length
  slack `ρ − R`), and the one-power seed `seedCap .window = 8.14` (`short_seed_of_prior`);
* the radial bad set: `|z| ≤ 1`, the sharp minor envelope `|S|² ≪ X^{3/2} log⁸ X` and the thin
  measure `X^{-1/2} L^{-97}`.
-/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical

noncomputable section

namespace PRShort

lemma polyEval_single {K k : ℕ} (hk : k ≤ K) (z : ℂ) : polyEval K (Pi.single k 1) z = z ^ k := by
  unfold polyEval
  rw [sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_apply, hik]
  · intro h; exact absurd (mem_range.2 (by omega)) h

lemma coeffNorm_single {K k : ℕ} (hk : k ≤ K) : coeffNorm K (Pi.single k 1) = 1 := by
  unfold coeffNorm
  rw [sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_apply, hik]
  · intro h; exact absurd (mem_range.2 (by omega)) h

lemma polyDensity_single (k : ℕ) (A : Finset ℕ) (L : ℕ) (α : ℝ) :
    polyDensity k (Pi.single k 1) A L α = pureDensity A L k α := by
  unfold polyDensity pureDensity
  rw [polyEval_single le_rfl, norm_pow, ← pow_mul, mul_comm k 2]

lemma monomialDensity_eq (w : Layout) (X : ℝ) (k : ℕ) (α : ℝ) :
    monomialDensity w X k α = pureDensity (inputPrimes w X) (bitLength X) k α := rfl

/-- the full-length radius strictly between the printed one and `ρ` -/
def Rmid : ℝ := 71634375 / 100000000

end PRShort

open PRShort in
/-- **Shortened pure monomial energy in the dyadic window.** -/
theorem prWindow_short_energy {k : ℕ} (hk : 2 ≤ k) (hA : Aone ≤ a1cap)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (∫ α in unitInterval, monomialDensity .window X k α) ≤
        (2 * (1 + Erdos10.Variance.DeltaK k) + 814 / 100 * rhoPR ^ (2 * k - 2) + ε) * X := by
  intro ε hε
  -- inputs
  have hW := primeAdditiveEstimate_of_grh .window hAdd
  have hPpre := primeAdditiveEstimate_of_grh .prefix hAdd
  have hErr := majorError_of_primeAdditive .window hW
  have hR := uniformRamanujanTail_of_approximation singularSeries_partial cutoff cutoffAt_outer
  have hJ := uniformRamanujanTail_of_approximation singularSeries_partial innerCutoff cutoffAt_inner
  have hPrin := (principal_of_modelError .window hErr).mass
  have hRem := remote_major_of_model .window k arcMomentDecomposition_checked hErr
    (modelRemote_of_uniformTail .window k hk hR)
  have hMajor := seed_major_of_model .window (2 * (1 + DeltaK 1)) (by linarith [DeltaK_nonneg 1])
    arcMomentDecomposition_checked hErr (modelSeed_of_uniformTail .window hJ)
  have hSeed := short_seed_of_prior .window (primeNumber_of_primeAdditive hPpre) hA
    singularAverageInput_deltaOne hMajor (pair_bound_window hS)
  obtain ⟨C, hC, hSharp⟩ := sharp_of_grh_prime .window hW
  have hRad := prRadialInput_of_printed_gen (7163435444776661 / 10 ^ 16) Rmid (1 / 2)
    (by unfold Rmid; norm_num) (by norm_num) (by norm_num) hPR
  have hThin := radial_power_exception Rmid (1 / 2) C hC hRad
  have hSlack := shortened_radius_slack (rhoPR - Rmid) (by unfold rhoPR Rmid; norm_num)
  -- constants
  set m := rhoPR ^ (2 * k - 2) with hmdef
  have hρ0 : (0 : ℝ) ≤ rhoPR := by unfold rhoPR; norm_num
  have hρ1 : rhoPR ≤ 1 := by unfold rhoPR; norm_num
  have hm0 : 0 ≤ m := pow_nonneg hρ0 _
  have hm1 : m ≤ 1 := pow_le_one₀ hρ0 hρ1
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hPrin η hη0, hRem η hη0, hSeed η hη0, hSharp, hThin η hη0, hSlack,
    eventually_ge_atTop (1 : ℝ)] with X hP hRm hSd hSh hTh hSl hX1
  have hX0 : (0 : ℝ) ≤ X := by linarith
  set A := inputPrimes .window X
  set L := bitLength X
  set M := major X
  set E := radialBad Rmid X
  set B := C * X ^ (1 + 1 / 2 : ℝ) * (Real.log X) ^ 8 with hBdef
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg hX1
    positivity
  have hMm : MeasurableSet M := arcRange_measurable X _
  have hMI : M ⊆ unitInterval := arcRange_subset X _
  have hEm : MeasurableSet E := radialBad_measurable Rmid X
  have hEI : E ⊆ unitInterval := fun α h => h.1
  -- good set
  have hgood : ∀ α ∈ (unitInterval \ M) \ E,
      ‖polyEval k (Pi.single k 1) (dyadic L α)‖ ^ 2 ≤ m * ‖dyadic L α‖ ^ 2 := by
    intro α hα
    have hnot : ¬ (α ∈ unitInterval ∧ Rmid < ‖dyadic (LL X) α‖) := hα.2
    have hfull : ‖dyadic (LL X) α‖ ≤ Rmid := by
      by_contra h; push_neg at h; exact hnot ⟨hα.1.1, h⟩
    have hz : ‖dyadic L α‖ ≤ rhoPR := by
      have h1 := hSl α
      have h2 : ‖dyadic L α‖ ≤ ‖dyadic L α - dyadic (LL X) α‖ + ‖dyadic (LL X) α‖ := by
        have := norm_add_le (dyadic L α - dyadic (LL X) α) (dyadic (LL X) α)
        rwa [sub_add_cancel] at this
      linarith
    rw [polyEval_single le_rfl, norm_pow, ← pow_mul]
    have e : 2 * k = (2 * k - 2) + 2 := by omega
    rw [mul_comm k 2, e, pow_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  -- the split
  have hsplit := poly_integral_split k (Pi.single k 1) A L hMm hMI hEm hEI hm0 hB0 hgood
    (fun α hα => hSh α hα)
  rw [coeffNorm_single le_rfl, one_pow, mul_one] at hsplit
  have hpd : ∀ T : Set ℝ, (∫ α in T, polyDensity k (Pi.single k 1) A L α) =
      ∫ α in T, monomialDensity .window X k α := by
    intro T
    apply integral_congr_ae
    exact Eventually.of_forall fun α => by rw [polyDensity_single, monomialDensity_eq]
  rw [hpd, hpd] at hsplit
  -- the major arcs
  have hmajor : (∫ α in M, monomialDensity .window X k α) ≤
      (2 + η) * X + (2 * DeltaK k + η) * X := by
    have hs := integral_inter_add_sdiff (arcRange_measurable X (Icc 1 ⌊cutoff X⌋₊ ∩ Icc 1 2))
      (mono_integrable .window X k hMI)
    have hpm : M ∩ arcRange X (Icc 1 ⌊cutoff X⌋₊ ∩ Icc 1 2) = principal X :=
      Set.inter_eq_right.mpr (principal_subset X)
    rw [hpm] at hs
    change (∫ α in principal X, monomialDensity .window X k α) +
      (∫ α in remote X, monomialDensity .window X k α) = _ at hs
    have hprin : (∫ α in principal X, monomialDensity .window X k α) ≤
        ∫ α in principal X, ‖S .window X α‖ ^ 2 := by
      have hPI : principal X ⊆ unitInterval := arcRange_subset X _
      apply setIntegral_mono_on (mono_integrable .window X k hPI)
        (((cont_S .window X).norm.pow 2).integrableOn_Icc.mono_set hPI)
        (arcRange_measurable X _)
      intro α _
      unfold monomialDensity
      have h1 : ‖z X α‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _)
      have h2 : 0 ≤ ‖S .window X α‖ ^ 2 := sq_nonneg _
      calc ‖S .window X α‖ ^ 2 * ‖z X α‖ ^ (2 * k) ≤ ‖S .window X α‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = ‖S .window X α‖ ^ 2 := mul_one _
    linarith
  -- the seed
  have hseed : (∫ α in unitInterval \ M, pureDensity A L 1 α) ≤ (814 / 100 + η) * X := by
    have := hSd
    simp only [seedCap] at this
    linarith
  have hseed' := mul_le_mul_of_nonneg_left hseed hm0
  have hmη : m * (η * X) ≤ η * X := by
    have : 0 ≤ η * X := by positivity
    nlinarith
  calc (∫ α in unitInterval, monomialDensity .window X k α)
      ≤ (∫ α in M, monomialDensity .window X k α) + m * (∫ α in unitInterval \ M, pureDensity A L 1 α) +
          volume.real E * B := hsplit
    _ ≤ ((2 + η) * X + (2 * DeltaK k + η) * X) + m * ((814 / 100 + η) * X) + η * X := by
        have hTh' : volume.real E * B ≤ η * X := hTh
        linarith
    _ ≤ (2 * (1 + DeltaK k) + 814 / 100 * m + ε) * X := by
        have e : m * ((814 / 100 + η) * X) = 814 / 100 * m * X + m * (η * X) := by ring
        rw [e]
        have : 4 * η = ε := by rw [hη]; ring
        nlinarith

end

end Erdos10.Explicit.Signed
