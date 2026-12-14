import E6.FixedRQModelLimit
import E6.FixedRQDensity
import E6.PRWindowLengthGeneral
import E6.PRWindowShortMoment

/-! # Exact bridge for Theorem 8.8 and its residue-class corollary -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Variance
open scoped Classical Topology
noncomputable section

/-- The original pure window moment, now at every fixed budget `k ≥ 2`. -/
theorem fixed_pureMoment_grhLean {k : ℕ} (hk : 2≤k) (hA : Aone≤a1cap)
    (hPR : PRCor1Printed) (hS : SelbergWindowInput) : PintzRuzsaInput k (DeltaK k) (tupleShifts k) := by
  have hAdd := DyadicGRH.signedAdditiveGRH_grhLean
  apply pintzRuzsaInput_of_primeMoment (by omega : 0<k) (DeltaK_nonneg k) le_rfl
  exact prWindow_length_transfer_general hk (prWindowCoeff_nonneg k (DeltaK_nonneg k)) hAdd hS
    (prWindow_short_energy hk hA hAdd hPR hS)

/-- The original variance input, not a replacement density theorem. The checked
Ramanujan model and mixed moment cancel the common major-arc term. -/
theorem fixed_varianceInput_grhLean {k : ℕ} (hk : 2≤k) {δ cR : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/5000) (hcR : 2≤cR) (hA : Aone≤a1cap)
    (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    GRHVarianceInput k δ ((3/4:ℝ)^(2*k-2)*(375/100*cR+65/100)) :=
  variance_of_polarized_moments (fixed_pureMoment_grhLean hk hA hPR hS)
    (fixed_model_square_limit hk hδ hδ') (fixed_mixed_moment_limit hk hδ hδ') (rho_term_le_variance k hcR)

/-- Theorem 8.8 with its actual model/variance inputs discharged. The published
large-value and sieve estimates and the two numerical caps remain explicit. -/
theorem thm_fixed_explicit_grhLean (k : ℕ) (hk : 10≤k)
    (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput)
    (h10 : DeltaK 10≤10979/10000000) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n=>¬IsRep k n).card:ℝ)≤(Bk C10up (vk k)+ε)*(X/2) := by
  have hk₂ : 2≤k := by omega
  exact fixed_density_of_exact_inputs DyadicGRH.signedAdditiveGRH_grhLean hk h10 hA
    (fixed_mainTermInput hk₂ (δ:=1/10000) (by norm_num) (by norm_num))
    (fixed_varianceInput_grhLean hk₂ (by norm_num) (by norm_num) Aone_ge_two hA hPR hS)

/-- The all-integers version of Theorem 8.8, indexed by total budget `k+1`. -/
theorem thm_fixed_explicit_all_grhLean (k : ℕ) (hk : 10≤k)
    (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput)
    (h10 : DeltaK 10≤10979/10000000) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targetsAll X).filter fun n=>¬IsRep (k+1) n).card:ℝ)≤
        ((Bk C10up (vk (k+1))+Bk C10up (vk k))/2+ε)*X :=
  all_failures_le k _ _ (thm_fixed_explicit_grhLean (k+1) (by omega) hA hPR hS h10)
    (thm_fixed_explicit_grhLean k hk hA hPR hS h10)

/-- The original Corollary 8.9, using the exact inputs at budgets 30 and 31. -/
theorem cor_fixed_classes_grhLean (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput)
    (h10 : DeltaK 10≤10979/10000000) (M : ℕ) (hM : 1≤M) (hM480 : M≤480) (r : ℕ) :
    ∃ c>0, ∀ᶠ Y : ℝ in atTop,
      c*Y≤(((Icc 1 ⌊Y⌋₊).filter fun n=>n ≡ r [MOD M] ∧ IsRep 31 n).card:ℝ) := by
  let δ : ℝ := 1/10000
  have hd : 0<δ := by norm_num [δ]
  have hd' : δ≤1/5000 := by norm_num [δ]
  have hp := primeNumber_of_primeAdditive
    (primeAdditiveEstimate_of_grh .prefix DyadicGRH.signedAdditiveGRH_grhLean)
  exact cor_fixed_classes δ (1+DeltaK 30) (1+DeltaK 31) Aone Aone
    (by linarith [DeltaK_nonneg 30]) (fixed_C_le_paper (by decide : 10≤30) h10)
    (by linarith [DeltaK_nonneg 31]) (fixed_C_le_paper (by decide : 10≤31) h10)
    Aone_nonneg (Aone_le_paper hA) Aone_nonneg (Aone_le_paper hA)
    (prWindow_pntInput (by decide : 0<30) hp) (fixed_mainTermInput (by decide : 2≤30) hd hd')
    (fixed_varianceInput_grhLean (by decide : 2≤30) hd hd' Aone_ge_two hA hPR hS)
    (prWindow_pntInput (by decide : 0<31) hp) (fixed_mainTermInput (by decide : 2≤31) hd hd')
    (fixed_varianceInput_grhLean (by decide : 2≤31) hd hd' Aone_ge_two hA hPR hS) M hM hM480 r

end
end Erdos10.Explicit.Signed
