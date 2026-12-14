import E6.FixedRQDeduction
import E6.SignedAdditiveAssembly
import E6.SignedPrimePNT
import E6.SignedPrimeWindow

/-! # Feed the original window inputs into the published density deductions -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance
open scoped Classical Topology
noncomputable section

lemma DeltaK_le_ten {k : ℕ} (hk : 10≤k) : DeltaK k≤DeltaK 10 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simp
  | succ j ih => exact (DeltaK_antitone (10+j) (by omega)).trans ih

lemma fixed_C_le_paper {k : ℕ} (hk : 10≤k) (h10 : DeltaK 10≤10979/10000000) : 1+DeltaK k≤C10up := by
  unfold C10up
  linarith only [(DeltaK_le_ten hk).trans h10]

lemma Aone_ge_two : 2≤Aone := by unfold Aone; linarith only [DeltaK_nonneg 1]

lemma Aone_le_paper (hA : Aone≤a1cap) : Aone≤28176/10000 :=
  hA.trans (by norm_num [a1cap])

lemma fixed_density_of_exact_inputs (hAdd : DyadicGRH.SignedAdditiveGRH) {k : ℕ} (hk : 10≤k)
    (h10 : DeltaK 10≤10979/10000000) (hA : Aone≤a1cap) {δ : ℝ}
    (hMain : MainTermInput k δ (1+DeltaK k))
    (hVar : GRHVarianceInput k δ ((3/4:ℝ)^(2*k-2)*(375/100*Aone+65/100))) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n=>¬IsRep k n).card:ℝ)≤(Bk C10up (vk k)+ε)*(X/2) := by
  have hp := primeNumber_of_primeAdditive (primeAdditiveEstimate_of_grh .prefix hAdd)
  exact thm_fixed_explicit k hk δ (1+DeltaK k) Aone (by linarith [DeltaK_nonneg k])
    (fixed_C_le_paper hk h10) Aone_nonneg (Aone_le_paper hA) (prWindow_pntInput (by omega) hp) hMain hVar

end
end Erdos10.Explicit.Signed
