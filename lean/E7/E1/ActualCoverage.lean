module
public import E1.ActualAsymptotic
@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

lemma piCov_le_one (k : ℕ) : piCov k ≤ 1 := by
  have h := measureReal_mono (μ:=residueMeasure) (Set.subset_univ {r | densityLimit k r=0})
  rw [measureReal_def,measureReal_def,measure_univ,ENNReal.toReal_one] at h
  exact (piCov_le_profinite_zero k (densityLimit k) (densityLimit_ae k)).trans h

private lemma coprime_products (P Q : Finset ℕ) (hp : ∀ p∈P,p.Prime) (hq : ∀ q∈Q,q.Prime)
    (h : Disjoint P Q) : Nat.Coprime (Erdos10.Variance.PP P) (Erdos10.Variance.PP Q) := by
  apply Nat.Coprime.prod_left
  intro p hp'
  apply Nat.Coprime.prod_right
  intro q hq'
  exact (Nat.coprime_primes (hp p hp') (hq q hq')).mpr (fun he => Finset.disjoint_left.mp h hp' (he ▸ hq'))

private lemma classMark_nonneg (m : ℕ) (a : ZMod m) (n : ℕ) : 0 ≤ classMark m a n := by unfold classMark; positivity

private lemma finite_cover_count (k X Y : ℕ) (hX : 0 < X) (η : ℝ) (hη : 0 ≤ η)
    [Fact (∀ p∈fullHead Y,p.Prime)]
    (hClasses : ∀ a : ZMod (Erdos10.Variance.PP (fullHead Y)),
      blockMean X (classMark (Erdos10.Variance.PP (fullHead Y)) a)  ≤  (1+η)*(Erdos10.Variance.PP (fullHead Y):ℝ)⁻¹) :
    (((Finset.Ioc X (2*X)).filter (fun n => integerResidues n∈coveringCylinder k (fullHead Y) (fullHead_good Y))).card:ℝ) ≤
      (piCov k+η)*(X:ℝ) := by
  let P := fullHead Y
  let m := Erdos10.Variance.PP P
  let D := Erdos10.Variance.Dens P k (Erdos10.Variance.ordTwo m)
  let Z : Finset (ZMod m) := univ.filter (fun a => D a=0)
  let C (n : ℕ) : Prop := integerResidues n∈coveringCylinder k P (fullHead_good Y)
  have hF (n : ℕ) : C n ↔ D (n:ZMod m)=0 := by
    change Erdos10.Variance.Dens P k (Erdos10.Variance.ordTwo m) (finiteProjection P (fullHead_good Y) (integerResidues n))=0 ↔ _
    rw [finiteProjection_integer]
  have hM : blockMean X (fun n => if C n then 1 else 0) ≤ (1+η)*finiteCoverProbability k P := by
    simp_rw [if_congr (hF _) rfl rfl]
    rw [blockMean_class_partition X m (fun a _ => if D a=0 then 1 else 0)]
    have he (a : ZMod m) : blockMean X (fun n => classMark m a n * (if D a=0 then 1 else 0))=
        if D a=0 then blockMean X (classMark m a) else 0 := by
      by_cases h : D a=0 <;> simp [h,blockMean]
    simp_rw [he,←Finset.sum_filter]
    refine (Finset.sum_le_sum (fun a _ => hClasses a)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold finiteCoverProbability
    change (Z.card:ℝ)*((1+η)*(m:ℝ)⁻¹)=(1+η)*((Z.card:ℝ)/(m:ℝ))
    ring
  have hC := cover_head_upper k Y
  change residueMeasure.real (coveringCylinder k P (fullHead_good Y)) ≤ piCov k at hC
  rw [covering_cylinder_measure] at hC
  rw [blockMean_filter_count] at hM
  have hh := hM.trans (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 1+η))
  have hX' : 0 < (X:ℝ) := by exact_mod_cast hX
  have hπ := piCov_le_one k
  change (((Finset.Ioc X (2*X)).filter C).card:ℝ) ≤ _
  have hℝ := (div_le_iff₀ hX').mp hh
  have hηπ := mul_le_mul_of_nonneg_left hπ hη
  exact hℝ.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hηπ]) hX'.le)

private lemma actualDensity_congr (k H n : ℕ) {P Q : Finset ℕ} (h : P=Q)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] : actualDensity k H P n=actualDensity k H Q n := by
  subst Q
  rfl

/-- Theorem 8.16, part 1. The bounded exceptional count is for the true
box and actual integers, including both closed-interval endpoints.
The only arithmetic inputs are the two Mertens bounds and the explicit
raw dimension-1/2 fundamental sieve lemma. -/
theorem fixed_actualcov_part1 (hm : MertensReciprocal) (hl : MertensLogPrime)
    (hSieve : FundamentalSieve12Input) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, 8 ≤ Y ∧ 4*romanoff Y ≤ ε/2 ∧
      let c := (1/2:ℝ)*(1/(2*(headPeriod Y:ℝ)))^k
      0 < c ∧ ∀ᶠ X : ℕ in atTop,
        let Q := oddPrimesLE (actualPrimeCutoff X)
        let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (oddPrimesLE_spec _ q hq).1⟩
        2*headPeriod Y ≤ exponentBoxLength k X ∧
        (((Finset.Icc X (2*X)).filter (fun n => actualDensity k (exponentBoxLength k X) Q n < c)).card:ℝ) ≤
          (piCov k+ε)*(X:ℝ) := by
  let η := min (ε/100) (1/10)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε/100 := min_le_left _ _
  have hη₁ : η ≤ 1/10 := min_le_right _ _
  have hSY := (fixed_SY hm hl).2.eventually_lt_const hη
  obtain ⟨Y,hY,hYsmall⟩ := ((eventually_ge_atTop 8).and hSY).exists
  refine ⟨Y,hY,by linarith only [hηε,hYsmall,hε],?_⟩
  dsimp only
  let M := headPeriod Y
  let P := fullHead Y
  let _ : Fact (∀ p∈P,p.Prime) := ⟨fun p hp => (fullHead_good Y p hp).1⟩
  let m := Erdos10.Variance.PP P
  let c := (1/2:ℝ)*(1/(2*(M:ℝ)))^k
  have hMp : 0 < M := Nat.lcmUpto_pos Y
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (Erdos10.Variance.PP_ne_zero P)
  have hRP : (2:ZMod m)^M=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change orderOf (((2:ℕ):ℕ):ZMod (Erdos10.Variance.PP P)) ∣ M
    rw [orderOf_crt_lcm P 2]
    exact Finset.lcm_dvd (fun p hp => (mem_fullHead_iff (fullHead_good Y p hp)).mp hp)
  refine ⟨by positivity,?_⟩
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/η)
  filter_upwards [(tendsto_atTop.1 (exponentBoxLength_atTop k hk)) (2*M),
    (tendsto_atTop.1 actualPrimeCutoff_atTop) (P.sup id),actual_box_weight_error hm k hk M η hη,
    hSieve m hm₀ η hη,actual_class_equidistribution_upper hSieve m hm₀ η hη,
    eventually_ge_atTop J] with X hH hz hMass hObs hClasses hxJ
  let H := exponentBoxLength k X
  let U := oddPrimesLE (actualPrimeCutoff X)
  let Q := U\P
  let pGood := fullHead_good Y
  let uGood := oddPrimesLE_spec (actualPrimeCutoff X)
  have qGood (q : ℕ) (hq : q∈Q) := uGood q (Finset.mem_sdiff.mp hq).1
  have hPU : P⊆U := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(pGood p hp).2.ne',Nat.mem_primesLE.mpr
      ⟨(Finset.le_sup (f := id) hp).trans hz,(pGood p hp).1⟩⟩
  have qTail (q : ℕ) (hq : q∈Q) : TailPrime Y q := ⟨(qGood q hq).1,(qGood q hq).2,
    fun hd => (Finset.mem_sdiff.mp hq).2 ((mem_fullHead_iff (qGood q hq)).mpr hd)⟩
  let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (qGood q hq).1⟩
  let _ : Fact (∀ p∈U,p.Prime) := ⟨fun p hp => (uGood p hp).1⟩
  have hDis : Disjoint P Q := Finset.disjoint_sdiff
  have hUnion : P∪Q=U := Finset.union_sdiff_of_subset hPU
  let unionGood (p : ℕ) (hp : p∈P∪Q) := uGood p (show p∈U from hUnion ▸ hp)
  let _ : Fact (∀ p∈P∪Q,p.Prime) := ⟨fun p hp => (unionGood p hp).1⟩
  let A := Finset.Ioc X (2*X)
  let C := A.filter (fun n => integerResidues n∈coveringCylinder k P pGood)
  let head := actualDensity k H P
  let tail := actualTailDensity k H P Q
  have hJ' : (J:ℝ) ≤ X := by exact_mod_cast hxJ
  have hX' : 0 < (X:ℝ) := (div_pos one_pos hη).trans (hJ.trans_le hJ')
  have hX : 0 < X := by exact_mod_cast hX'
  have hOne : (1:ℝ) ≤ η*X := by
    have hh := (div_lt_iff₀ hη).mp (hJ.trans_le hJ')
    nlinarith only [hh]
  have hCov : (C.card:ℝ) ≤ (piCov k+η)*(X:ℝ) := finite_cover_count k X Y hX η hη.le hClasses
  have hHead (n : ℕ) (hn : n∈A) (hnot : n∉C) : 2*c ≤ head n := by
    have hh := actual_head_lower k H Y hH n (fun h => hnot (Finset.mem_filter.mpr ⟨hn,h⟩))
    unfold c
    linarith only [hh]
  have hSubset : Q⊆U := Finset.sdiff_subset
  have hCoprime : Nat.Coprime m (Erdos10.Variance.PP Q) := coprime_products P Q (fun p hp => (pGood p hp).1)
    (fun q hq => (qGood q hq).1) hDis
  have hVar : blockMean X (fun n => (tail n-1)^2) ≤ 7*η := by
    let T (a : ZMod m) (n : ℕ) :=
      if (survivingHeads k H P a).Nonempty then
        (weightedDens Q (survivingBoxWeight k H P a) (Erdos10.Variance.shift (Erdos10.Variance.PP Q))
          (n:ZMod (Erdos10.Variance.PP Q))-1)^2 else 0
    have hEq : (fun n => (tail n-1)^2) = fun n : ℕ => T (n:ZMod m) n := by
      funext n
      unfold T tail actualTailDensity
      split <;> simp_all
    rw [hEq,blockMean_class_partition]
    have hPoint (a : ZMod m) : blockMean X (fun n => classMark m a n * T a n) ≤ (m:ℝ)⁻¹*(7*η) := by
      by_cases ha : (survivingHeads k H P a).Nonempty
      · simp only [T,ite_eq_left ha]
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
        have hb : (Erdos10.Variance.PP Q:ℝ)⁻¹ * ∑ b, (weightedDens Q (survivingBoxWeight k H P a)
            (Erdos10.Variance.shift (Erdos10.Variance.PP Q)) b-1)^2  ≤  2*η := by
          have hj' : k=j+1 := hj
          have hB := actual_box_variance_le hm hl j H Y hY hH P Q qTail hRP a (by rwa [←hj'])
          dsimp only at hB
          rw [←hj'] at hB
          exact hB.trans (by linarith only [hYsmall,hMass Q hSubset])
        have hh := sieve_centered_tail_moment X m a Q (fun q hq => (qGood q hq).2.ne') η (2*η) hη.le
          (survivingBoxWeight k H P a) (Erdos10.Variance.shift (Erdos10.Variance.PP Q))
          (survivingBoxWeight_nonneg k H P a) (survivingBoxWeight_sum k H P a ha) (hClasses a)
          (hObs Q hSubset hCoprime a) hb
        refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hh₂ := mul_le_mul_of_nonneg_left hη₁ hη.le
        nlinarith only [hh₂,hη]
      · simp only [T,ite_eq_right ha,mul_zero,blockMean,Finset.sum_const_zero]
        positivity
    refine (Finset.sum_le_sum (fun a _ => hPoint a)).trans_eq ?_
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm₀.ne'
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,←mul_assoc,mul_inv_cancel₀ hm',one_mul]
  have hTail : 4*∑ n∈A,(tail n-1)^2  ≤  (28*η)*(X:ℝ) := by
    unfold blockMean at hVar
    rw [←div_eq_inv_mul] at hVar
    have h := (div_le_iff₀ hX').mp hVar
    change 4*∑ n∈Finset.Ioc X (2*X),(tail n-1)^2  ≤  _
    linarith only [h]
  have hCount := actual_exception_bound_of_moments A C head tail c X (piCov k+η) (28*η) (by unfold c; positivity) hHead hCov hTail
  have hSplit (n : ℕ) : actualDensity k H U n=head n*tail n := by
    have h := actual_density_split k H P Q pGood qGood unionGood hDis n
    exact (actualDensity_congr k H n hUnion.symm).trans h
  simp_rw [←hSplit] at hCount
  refine ⟨hH,?_⟩
  have hA : (Finset.Icc X (2*X)).filter (fun n => actualDensity k H U n < c) ⊆
      insert X (A.filter (fun n => actualDensity k H U n < c)) := by
    intro n hn
    obtain ⟨hn,hlt⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    by_cases he : n=X
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,h₂⟩,hlt⟩))
  have hA' : (((Finset.Icc X (2*X)).filter (fun n => actualDensity k H U n < c)).card:ℝ) ≤
      (((Finset.Ioc X (2*X)).filter (fun n => actualDensity k H U n < c)).card:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hA).trans (Finset.card_insert_le _ _)
  have hd := mul_le_mul_of_nonneg_right (show 30*η ≤ ε by linarith only [hηε,hε]) hX'.le
  change (((Finset.Icc X (2*X)).filter (fun n => actualDensity k H U n < c)).card:ℝ)  ≤  _
  nlinarith only [hA',hCount,hOne,hd]

end Erdos10.E1
