module
public import E1.Head
@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal Classical
noncomputable section
namespace Erdos10.E1

private lemma conditional_head_variance (hm : MertensReciprocal) (hl : MertensLogPrime)
    (k Y L : ℕ) (hY : 8≤Y) (hL : 0<L) (P Q : Finset ℕ) (hQ : ∀ q∈Q,TailPrime Y q)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)]
    (hR : (2:ZMod (Erdos10.Variance.PP Q))^L=1) (a : ZMod (Erdos10.Variance.PP P))
    (ha : (survivingHeads (k+1) (headPeriod Y) P a).Nonempty) :
    let u := fun x => Erdos10.Variance.shift (Erdos10.Variance.PP Q) (tupleDigits (k+1) (headPeriod Y) L x)
    let w := conditionalWeight (k+1) (headPeriod Y) L P a
    (Erdos10.Variance.PP Q:ℝ)⁻¹ * ∑ r, (weightedDens Q w u r-1)^2 ≤ romanoff Y := by
  dsimp only
  let M := headPeriod Y
  let N := Erdos10.Variance.PP Q
  let u := fun x => Erdos10.Variance.shift N (tupleDigits (k+1) M L x)
  let w := conditionalWeight (k+1) M L P a
  have hOdd (q : ℕ) (hq : q∈Q) : q.Prime ∧ 2<q := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have hAtom (e : ℕ) (he : e∈N.divisors.filter (1<·)) (r : ZMod e) :
      (∑ i, if (u i).cast=r then w i else 0) ≤ 1/(reducedOrder Y e.primeFactors:ℝ) := by
    have hd : e∣N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    obtain ⟨K,hK,hPP⟩ := by
      have hh := (Finset.mem_filter.mp he).1
      rw [Erdos10.Variance.divisors_eq Q] at hh
      exact Finset.mem_image.mp hh
    have hSub := Finset.mem_powerset.mp hK
    let _ : Fact (∀ q∈K,q.Prime) := ⟨fun q hq => (hQ q (hSub hq)).1⟩
    have hOrder : orderOf ((2:ZMod e)^M) = reducedOrder Y e.primeFactors := by
      subst e
      rw [prod_primeFactors_eq_of_primes K (fun q hq => (hQ q (hSub hq)).1)]
      exact ordTwo_pow_eq_reduced Y K
    have heOdd : Odd e := by rw [←hPP]; exact prod_odd_of_good K (fun q hq => hOdd q (hSub hq))
    have heR := Erdos10.Variance.two_pow_dvd Q hd hR
    have hh := conditionalShift_atom k M L hL P a ha e heOdd heR r
    rw [hOrder] at hh
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    have h := Erdos10.Variance.shift_cast hd (tupleDigits (k+1) M L i)
    change (u i).cast = _ at h
    rw [h]
  have hM := weighted_density_mean Q (fun q hq => (hOdd q hq).2.ne') w u (conditionalWeight_sum hL P a ha)
  have hV := weighted_variance_le_romanoff hm hl Y hY Q hQ w u (conditionalWeight_nonneg P a)
    (conditionalWeight_sum hL P a ha) hAtom
  have hN : (N:ℝ)≠0 := by exact_mod_cast Erdos10.Variance.PP_ne_zero Q
  change (N:ℝ)⁻¹*∑ r,(weightedDens Q w u r-1)^2 ≤ _
  have hIdentity (r : ZMod N) : (weightedDens Q w u r-1)^2 = weightedDens Q w u r^2-2*weightedDens Q w u r+1 := by ring
  simp_rw [hIdentity,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have hI := inv_mul_cancel₀ hN
  nlinarith only [hV,hM,hI]

/-- Integration over disjoint prime blocks is exactly the normalized finite
sum. `F` may depend on both blocks arbitrarily. -/
theorem pairProjection_lintegral (P Q : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 2<p) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] (hDis : Disjoint P Q)
    (F : ZMod (Erdos10.Variance.PP P) → ZMod (Erdos10.Variance.PP Q) → ℝ≥0∞) :
    (∫⁻ r,F (finiteProjection P hP r) (finiteProjection Q hQ r) ∂residueMeasure) =
      ((Erdos10.Variance.PP P:ℝ≥0∞)⁻¹) * ∑ a, ((Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹)*∑ b,F a b := by
  let f (ab : ZMod (Erdos10.Variance.PP P)×ZMod (Erdos10.Variance.PP Q)) := F ab.1 ab.2
  have hF : Measurable f := Measurable.of_discrete
  rw [←lintegral_map hF ((finiteProjection_measurable P hP).prodMk (finiteProjection_measurable Q hQ)),
    pairProjection_measure P Q hP hQ hDis,lintegral_smul_measure,lintegral_fintype,Fintype.sum_prod_type]
  simp only [Measure.count_singleton,mul_one,smul_eq_mul,mul_assoc,Finset.mul_sum,f]

lemma finite_sample_ofReal_variance (n : ℕ) [NeZero n] (f : ZMod n→ℝ) (a : ℝ)
    (ha : (n:ℝ)⁻¹*∑ r,(f r-1)^2≤a) :
    ((n:ℝ≥0∞)⁻¹)*(∑ r,ENNReal.ofReal ((f r-1)^2)) ≤ ENNReal.ofReal a := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_inv_of_pos hn,
    ←ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (f i-1)),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ha

lemma finiteDensityOn_congr (k : ℕ) {P Q : Finset ℕ} (h : P=Q)
    (hP : ∀ p∈P,p.Prime ∧ 2<p) (hQ : ∀ p∈Q,p.Prime ∧ 2<p)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ p∈Q,p.Prime)] (r : Residues) :
    finiteDensityOn k P hP r=finiteDensityOn k Q hQ r := by subst Q; rfl

/-- The concrete normalized head-ratio moment is at most `S(Y)` for every
large enough prime cutoff. The only premises are the two classical
Mertens estimates needed for summability, and at least one exponent. -/
theorem finiteHeadMomentBound_of_mertens (hm : MertensReciprocal) (hl : MertensLogPrime)
    (k : ℕ) (hk : 1≤k) : FiniteHeadMomentBound k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  intro Y hY
  let P := fullHead Y
  let M := headPeriod Y
  let pGood := fullHead_good Y
  let _ : Fact (∀ p∈P,p.Prime) := ⟨fun p hp => (pGood p hp).1⟩
  have hM : 0<M := Nat.lcmUpto_pos Y
  have hRP : (2:ZMod (Erdos10.Variance.PP P))^M=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change orderOf (((2:ℕ):ℕ):ZMod (Erdos10.Variance.PP P)) ∣ M
    rw [orderOf_crt_lcm P 2]
    exact Finset.lcm_dvd (fun p hp => (mem_fullHead_iff (pGood p hp)).mp hp)
  filter_upwards [eventually_ge_atTop (P.sup id)] with z hz
  let U := oddPrimesLE z
  let Q := U\P
  let uGood := oddPrimesLE_spec z
  have hPU : P⊆U := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(pGood p hp).2.ne',Nat.mem_primesLE.mpr
      ⟨(Finset.le_sup (f := id) hp).trans hz,(pGood p hp).1⟩⟩
  have qGood (q : ℕ) (hq : q∈Q) : q.Prime ∧ 2<q := uGood q (Finset.mem_sdiff.mp hq).1
  have qTail (q : ℕ) (hq : q∈Q) : TailPrime Y q := ⟨(qGood q hq).1,(qGood q hq).2,
    fun hd => (Finset.mem_sdiff.mp hq).2 ((mem_fullHead_iff (qGood q hq)).mpr hd)⟩
  let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (qGood q hq).1⟩
  let _ : Fact (∀ p∈U,p.Prime) := ⟨fun p hp => (uGood p hp).1⟩
  have hDis : Disjoint P Q := Finset.disjoint_sdiff
  have hUnion : P∪Q=U := Finset.union_sdiff_of_subset hPU
  let unionGood (p : ℕ) (hp : p∈P∪Q) := uGood p (show p∈U from hUnion ▸ hp)
  let _ : Fact (∀ p∈P∪Q,p.Prime) := ⟨fun p hp => (unionGood p hp).1⟩
  let L := Erdos10.Variance.ordTwo (Erdos10.Variance.PP (P∪Q))
  have hL : 0<L := odd_order_positive (prod_odd_of_good _ unionGood)
  have hR₀ : (2:ZMod (Erdos10.Variance.PP (P∪Q)))^L=1 := pow_orderOf_eq_one _
  have hRU : (2:ZMod (Erdos10.Variance.PP (P∪Q)))^(L*M)=1 := by rw [pow_mul,hR₀,one_pow]
  have hRQ : (2:ZMod (Erdos10.Variance.PP Q))^L=1 :=
    Erdos10.Variance.two_pow_dvd (P∪Q) (show Erdos10.Variance.PP Q∣Erdos10.Variance.PP (P∪Q) from
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right) (pow_orderOf_eq_one _)
  let u := fun x => Erdos10.Variance.shift (Erdos10.Variance.PP Q) (tupleDigits (k+1) M L x)
  let w := fun a => conditionalWeight (k+1) M L P a
  let F (a : ZMod (Erdos10.Variance.PP P)) (b : ZMod (Erdos10.Variance.PP Q)) : ℝ≥0∞ :=
    if (survivingHeads (k+1) M P a).Nonempty then ENNReal.ofReal ((weightedDens Q (w a) u b-1)^2) else 0
  have hF (r : Residues) : headRatioError (k+1) Y z r=F (finiteProjection P pGood r) (finiteProjection Q qGood r) := by
    let a := finiteProjection P pGood r
    let b := finiteProjection Q qGood r
    have hD := (finiteDensityOn_congr (k+1) hUnion unionGood uGood r).symm.trans
      (finite_head_split (k+1) M L P Q pGood qGood unionGood hDis hM hL hRP hRU r)
    change profiniteDensity (k+1) z r=finiteDensityOn (k+1) P pGood r*weightedDens Q (w a) u b at hD
    have hHead : finiteDensityOn (k+1) P pGood r=0 ↔ ¬(survivingHeads (k+1) M P a).Nonempty := by
      unfold finiteDensityOn
      rw [←Dens_period P _ M hM hRP]
      have hV := (Erdos10.Variance.VV_pos P (fun p hp => (pGood p hp).2.ne')).ne'
      have hM' : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
      unfold Erdos10.Variance.Dens
      rw [mul_eq_zero,or_iff_right (inv_ne_zero hV),mul_eq_zero,or_iff_right (inv_ne_zero (pow_ne_zero _ hM')),
        Nat.cast_eq_zero,Finset.card_eq_zero,Finset.not_nonempty_iff_eq_empty]
      rfl
    change (if finiteDensityOn (k+1) P pGood r=0 then 0 else
      ENNReal.ofReal ((profiniteDensity (k+1) z r/finiteDensityOn (k+1) P pGood r-1)^2)) = F a b
    rw [hD]
    by_cases h : (survivingHeads (k+1) M P a).Nonempty
    · have hh : finiteDensityOn (k+1) P pGood r≠0 := fun h0 => hHead.mp h0 h
      simp only [F,ite_eq_left h,ite_eq_right hh,mul_div_cancel_left₀ _ hh]
    · simp only [F,ite_eq_right h,ite_eq_left (hHead.mpr h)]
  simp_rw [hF]
  rw [pairProjection_lintegral P Q pGood qGood hDis]
  have hTail (a : ZMod (Erdos10.Variance.PP P)) : (((Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹)*∑ b,F a b)≤ENNReal.ofReal (romanoff Y) := by
    by_cases ha : (survivingHeads (k+1) M P a).Nonempty
    · simp only [F,ite_eq_left ha]
      exact finite_sample_ofReal_variance _ _ _ (conditional_head_variance hm hl k Y L hY hL P Q qTail hRQ a ha)
    · simp only [F,ite_eq_right ha,Finset.sum_const_zero,mul_zero]
      exact bot_le
  refine (mul_le_mul_right (Finset.sum_le_sum fun a _ => hTail a) _).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have h₀ : (Erdos10.Variance.PP P:ℝ≥0∞)≠0 := by exact_mod_cast Erdos10.Variance.PP_ne_zero P
  have hTop : (Erdos10.Variance.PP P:ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
  rw [←mul_assoc,ENNReal.inv_mul_cancel h₀ hTop,one_mul]

/-- Theorem 8.15, with only published prime sums and the explicit
almost-sure convergence of the E6 cutoff densities as inputs. All
conditional head/tail moments are proved, not assumed. -/
theorem fixed_romanoff_of_ae_limit (hm : MertensReciprocal) (hl : MertensLogPrime)
    (k : ℕ) (hk : 1≤k) (D : Residues→ℝ) (hDm : Measurable D)
    (hLim : ∀ᵐ r ∂residueMeasure, Tendsto (fun z => profiniteDensity k z r) atTop (𝓝 (D r))) :
    residueMeasure.real {r | D r=0}=piCov k :=
  fixed_romanoff_of_finite_moments hm hl k D hDm hLim (finiteHeadMomentBound_of_mertens hm hl k hk)

end Erdos10.E1
