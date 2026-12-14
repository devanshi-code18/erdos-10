import E6.SignedWitnessMinor
import E6.SignedFullFirst
import E6.SignedDiagonal

/-! # The original one-power seeds with the exact full or shortened normalization -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma PP_subset_prefix {ε₀ X : ℝ} (hX : 0≤X) (hP : ∀ p∈PP ε₀ X,p.Prime ∧ Odd p) :
    PP ε₀ X⊆inputPrimes .prefix X := by
  rw [prefix_primes_eq]
  intro p hp
  exact (mem_oddPrimePrefix hX).2 ⟨(hP p hp).1,(hP p hp).2,
    (Nat.le_floor_iff hX).mp (mem_Icc.mp (mem_filter.mp hp).1).2⟩

lemma PP_diagonal_of_pnt (ε₀ : ℝ) (he : ε₀<1) (hP : PrimeNumberInput) : DiagonalInput ε₀ := by
  intro η hη
  filter_upwards [hP η hη,eventually_PP_odd_prime ε₀ he,eventually_ge_atTop (1:ℝ)] with X hP hOdd hX
  have hx : 0≤X := by linarith
  have hsub := PP_subset_prefix hx hOdd
  have hmass : thetaOdd X≤(1+η)*X := by linarith only [(abs_le.mp hP).2]
  calc
    _ ≤ ∑ p ∈ PP ε₀ X,Real.log (p:ℝ)*Real.log X := by
      apply sum_le_sum
      intro p hp
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg p)
      exact Real.log_le_log (by exact_mod_cast (hOdd p hp).1.pos)
        ((mem_oddPrimePrefix hx).mp (by simpa only [← prefix_primes_eq] using hsub hp)).2.2
    _ = (∑ p∈PP ε₀ X,Real.log (p:ℝ))*Real.log X := by rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hX)
      apply le_trans _ hmass
      unfold thetaOdd
      rw [← prefix_primes_eq]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>Real.log_natCast_nonneg p)

lemma short_seed_of_prior (w : Layout) (hP : PrimeNumberInput) (hA : 2*(1+DeltaK 1)≤a1cap)
    (hSing : Erdos10.Explicit.Signed.SingularAverageInput (2*(1+DeltaK 1)))
    (hMajor : OnePowerMajorInput w (2*(1+DeltaK 1)))
    (hpair : ∀ ε>0, ∀ᶠ X in atTop, ∀ i∈range (bitLength X),∀ j∈(range (bitLength X)).erase i,
      wPair (inputPrimes w X) (gap i j)≤(pairFactor w+ε)*X*singularSeries (gap i j)) :
    PolySeedInput (inputPrimes w) bitLength major (seedCap w/2) := by
  have h₀ : 0≤2*(1+DeltaK 1) := by linarith [DeltaK_nonneg 1]
  have ht := onePower_total w _ h₀ eventually_bitLength_pos hpair hSing
    (normalized_diagonal w (log_diagonal_of_pnt w hP))
  have hm := onePower_minor w _ hA ht hMajor
  simpa only [PolySeedInput,pureDensity,minor,monomialDensity,z,S,show 2*(seedCap w/2)=seedCap w by ring] using hm

/-- Extract only the minor integral from the E6 unconditional `c=3.25` inputs.
This does not reuse the full monomial second-moment headline as a seed. -/
lemma uncond_seed_of_prior (ε₀ A₁ : ℝ) (hA : A₁ ≤ 25569/10000)
    (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : Erdos10.Uncond.SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) :
    PolySeedInput (PP ε₀) LL uncondMajor (325/100) := by
  intro ε hε
  let η : ℝ := 1/100000
  have hη : 0<η := by norm_num [η]
  let r : ℝ := 693148/1000000
  have hlog := (tendsto_order.1 tendsto_full_log_div_length).2 r (by dsimp [r]; linarith [Real.log_two_lt_d9])
  filter_upwards [hSeed η hη,hPair η hη,hSing η hη,hDiag η hη,hlog,full_length_pos,
    eventually_ge_atTop (1:ℝ)] with X hSd hPr hSg hDg hlog hL hX
  let L : ℝ := LL X
  have hL₀ : 0<L := by
    change 0<(LL X:ℝ)
    exact_mod_cast hL
  have hX₀ : 0<X := by linarith
  have hlog' : Real.log X≤r*L := ((div_lt_iff₀ hL₀).mp hlog).le
  have hI := integral_f1_eq ε₀ X
  rw [intervalIntegral_eq_Icc] at hI
  have hpairs : (∑ i : Fin (LL X), ∑ j ∈ univ.erase i, pairSum ε₀ X (hh i j)) ≤
      (33907/10000+η)*X*singSum X := by
    unfold singSum
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    apply hPr
    · exact hh_ne i j (fun h => ne_of_mem_erase hj (Fin.ext h).symm)
    · have h₁ := abs_hh_le i j (LL X) i.2 j.2
      have h₂ := two_pow_LL_le hX
      linarith
  have hI' : (∫ α in unitInterval,fk 1 ε₀ X α) ≤ L*((1+η)*X*Real.log X)+(33907/10000+η)*X*singSum X := by
    change (∫ α in unitInterval,fk 1 ε₀ X α)=_ at hI
    rw [hI]
    exact add_le_add (mul_le_mul_of_nonneg_left hDg hL₀.le) hpairs
  have hlogP : Real.log (Pl X)=thetaU*Real.log X := Real.log_rpow hX₀ _
  have hθ : thetaU≤1 := by norm_num [thetaU]
  rw [hlogP] at hSd
  have hh : (∫ α in unitInterval,fk 1 ε₀ X α) - (∫ α in uncondMajor X,fk 1 ε₀ X α) ≤
      ((23907/10000+2*η)*(A₁+η)+(1-thetaU+2*η)*r)*(X*L^2) := by
    have hh₁ := sub_le_sub hI' hSd
    have hh₂ : (23907/10000+2*η)*X*singSum X ≤ (23907/10000+2*η)*X*((A₁+η)*L^2) :=
      mul_le_mul_of_nonneg_left hSg (by positivity)
    have hh₃ : L*X*Real.log X*(1-thetaU+η*(1+thetaU)) ≤ L*X*Real.log X*(1-thetaU+2*η) := by
      rw [mul_assoc L X]
      have h := mul_le_mul_of_nonneg_left (show 1-thetaU+η*(1+thetaU)≤1-thetaU+2*η from
        by nlinarith only [mul_le_mul_of_nonneg_left (show 1+thetaU≤2 by linarith) hη.le])
        (show 0≤L*X*Real.log X from mul_nonneg (mul_nonneg hL₀.le hX₀.le) (Real.log_nonneg hX))
      nlinarith only [h]
    have hh₄ := mul_le_mul_of_nonneg_left hlog' (show 0≤L*X*(1-thetaU+2*η) by
      have : 0≤1-thetaU+2*η := by linarith
      positivity)
    change _ - (∫ α in uncondMajor X,fk 1 ε₀ X α) ≤
      L*((1+η)*X*Real.log X)+(33907/10000+η)*X*singSum X-
        (1-η)*(X*singSum X+L*X*(thetaU*Real.log X)) at hh₁
    calc
      _ ≤ L*((1+η)*X*Real.log X)+(33907/10000+η)*X*singSum X-
          (1-η)*(X*singSum X+L*X*(thetaU*Real.log X)) := hh₁
      _ = (23907/10000+2*η)*X*singSum X+
          L*X*Real.log X*(1-thetaU+η*(1+thetaU)) := by ring
      _ ≤ (23907/10000+2*η)*X*((A₁+η)*L^2)+ L*X*Real.log X*(1-thetaU+2*η) := add_le_add hh₂ hh₃
      _ ≤ (23907/10000+2*η)*X*((A₁+η)*L^2)+ L*X*(1-thetaU+2*η)*(r*L) := by
        apply add_le_add_right
        convert hh₄ using 1 <;> ring
      _ = _ := by ring
  have hb : (23907/10000+2*η)*(A₁+η)+(1-thetaU+2*η)*r ≤ (65/10:ℝ) := by
    dsimp [η,r]
    unfold thetaU
    linarith only [hA]
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hb (show 0≤X*L^2 by positivity))
  have hGG : Continuous (GG X) := by
    unfold GG
    exact continuous_finset_sum _ (fun i _=>continuous_ex _)
  have hF : Continuous (fk 1 ε₀ X) := ((cont_primeSpectrum (PP ε₀ X)).norm.pow 2).mul (hGG.norm.pow _)
  have hs : IntegrableOn (fk 1 ε₀ X) unitInterval := hF.integrableOn_Icc
  have hsplit := integral_inter_add_sdiff (uncondMajor_measurable X) hs
  rw [Set.inter_eq_right.mpr (show uncondMajor X⊆unitInterval from Set.inter_subset_left)] at hsplit
  simp_rw [pureDensity_full,Nat.mul_one,div_eq_mul_inv]
  rw [integral_mul_const,← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos hL₀ 2)).2
  change (∫ α in unitInterval\uncondMajor X,fk 1 ε₀ X α)≤_
  nlinarith only [hh',hsplit,mul_nonneg hε.le (show 0≤X*L^2 by positivity)]

end
end Erdos10.Explicit.Signed
