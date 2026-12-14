module
public import E1.Cosets
@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
namespace Erdos10.E1

/-- Probability measure on a coordinate: normalized counting measure. -/
def residueCoordinate (q : OddPrime) : Measure (Fin q.val) :=
    (q.val:ℝ≥0∞)⁻¹ • Measure.count

instance (q : OddPrime) : IsProbabilityMeasure (residueCoordinate q) := by
  constructor
  rw [residueCoordinate,smul_apply,Measure.count_univ,smul_eq_mul,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast q.prop.1.ne_zero) (by simp)

/-- Product of the independent uniform odd-prime residue laws, the projection
of profinite Haar measure used by all local densities in this section. -/
def residueMeasure : Measure Residues := Measure.infinitePi residueCoordinate

instance : IsProbabilityMeasure residueMeasure := by unfold residueMeasure; infer_instance

/-- Finite projection through the exact CRT in E6. -/
def finiteProjection (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)]
    (r : Residues) : ZMod (Erdos10.Variance.PP Q) :=
  (Erdos10.Variance.crt Q).symm (fun i =>
    ZMod.finEquiv (i:ℕ) (r ⟨i,hQ i i.2⟩))

private def oddSet (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) : Finset OddPrime :=
  Q.attach.map ⟨fun (i : {q // q∈Q}) => ⟨i.val,hQ i.val i.prop⟩,
    fun _ _ h => Subtype.ext (congrArg (fun q : OddPrime => q.val) h)⟩

private lemma mem_oddSet {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ 2<q) (q : OddPrime) : q∈oddSet Q hQ ↔ q.val∈Q := by
  constructor
  · intro h
    obtain ⟨i,hi,heq⟩ := Finset.mem_map.mp h
    exact (congrArg Subtype.val heq) ▸ i.prop
  · intro h
    exact Finset.mem_map.mpr ⟨⟨q.val,h⟩,Finset.mem_attach _ _, by apply Subtype.ext; rfl⟩

private def crtCylinder (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (x : ZMod (Erdos10.Variance.PP Q)) (q : OddPrime) : Set (Fin q.val) :=
  if h : q.val∈Q then {(ZMod.finEquiv q.val).symm (Erdos10.Variance.crt Q x ⟨q.val,h⟩)} else Set.univ

private lemma CRT_preimage (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)]
    (x : ZMod (Erdos10.Variance.PP Q)) :
    finiteProjection Q hQ ⁻¹' {x} = ((oddSet Q hQ : Finset OddPrime) : Set OddPrime).pi (crtCylinder Q x) := by
  ext r
  simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Finset.mem_coe]
  constructor
  · intro h q hq
    have hq' := (mem_oddSet hQ q).mp hq
    have heq := congrArg (fun z => Erdos10.Variance.crt Q z ⟨q.val,hq'⟩) h
    simp only [finiteProjection,RingEquiv.apply_symm_apply] at heq
    rw [crtCylinder,dite_eq_left hq',Set.mem_singleton_iff]
    apply (ZMod.finEquiv q.val).injective
    have hCast : (⟨q.val,hQ q.val hq'⟩:OddPrime)=q := Subtype.ext rfl
    cases q
    exact heq.trans (by simp)
  · intro h
    apply (Erdos10.Variance.crt Q).injective
    rw [finiteProjection,RingEquiv.apply_symm_apply]
    funext i
    let q : OddPrime := ⟨i,hQ i i.2⟩
    have hq : q∈oddSet Q hQ := (mem_oddSet hQ q).mpr i.prop
    have hh := h q hq
    rw [crtCylinder,dite_eq_left (show q.val∈Q from i.prop),Set.mem_singleton_iff] at hh
    exact (RingEquiv.eq_symm_apply _).mp hh

/-- The finite projection of the infinite law is measurable. -/
theorem finiteProjection_measurable (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)] :
    Measurable (finiteProjection Q hQ) := by
  apply measurable_to_countable
  intro x
  rw [CRT_preimage]
  refine MeasurableSet.pi (Finset.countable_toSet _) (fun q _ => ?_)
  unfold crtCylinder
  split
  · exact measurableSet_singleton _
  · exact MeasurableSet.univ

/-- Exact finite marginal, with the standard counting measure normalization. -/
theorem finiteProjection_measure (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)] :
    residueMeasure.map (finiteProjection Q hQ) = (Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹ • Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (finiteProjection_measurable Q hQ) (measurableSet_singleton _),CRT_preimage,
    smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]
  unfold residueMeasure
  rw [Measure.infinitePi_pi]
  · have he (q : OddPrime) (hq : q∈oddSet Q hQ) :
        residueCoordinate q (crtCylinder Q x q) = (q.val:ℝ≥0∞)⁻¹ := by
      rw [crtCylinder,dite_eq_left ((mem_oddSet hQ q).mp hq),residueCoordinate,smul_apply,
        Measure.count_singleton,smul_eq_mul,mul_one]
    rw [Finset.prod_congr rfl he,oddSet,Finset.prod_map]
    change (∏ i∈Q.attach, ((i:ℕ):ℝ≥0∞)⁻¹) = (Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹
    rw [Finset.prod_attach Q (fun i : ℕ => (i:ℝ≥0∞)⁻¹),Erdos10.Variance.PP,Nat.cast_prod]
    calc
      _ = (((∏ i∈Q,(((i:ℕ):ℝ≥0)⁻¹)) : ℝ≥0):ℝ≥0∞) := by
        rw [ENNReal.ofNNReal_finsetProd]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        rw [ENNReal.coe_inv (by exact_mod_cast (hQ i hi).1.ne_zero),ENNReal.coe_natCast]
      _ = _ := by
        have hInv : (∏ i∈Q,((i:ℕ):ℝ≥0)⁻¹) = (∏ i∈Q,((i:ℕ):ℝ≥0))⁻¹ :=
          Finset.prod_inv_distrib (s := Q) (f := fun i : ℕ => (i:ℝ≥0))
        rw [hInv,ENNReal.coe_inv (Finset.prod_ne_zero_iff.mpr fun i hi => by exact_mod_cast (hQ i hi).1.ne_zero),ENNReal.ofNNReal_finsetProd]
        simp
  · intro q _
    unfold crtCylinder
    split
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ

/-- Odd prime exhaustion by the natural prime cutoff. -/
def oddPrimesLE (z : ℕ) : Finset ℕ := (Nat.primesLE z).erase 2

lemma oddPrimesLE_spec (z q : ℕ) (hq : q∈oddPrimesLE z) : q.Prime ∧ 2<q := by
  obtain ⟨h2,hq⟩ := Finset.mem_erase.mp hq
  have hp := Nat.prime_of_mem_primesLE hq
  exact ⟨hp,lt_of_le_of_ne hp.two_le h2.symm⟩

/-- Paper finite-cutoff density, on the common infinite residue space. -/
def profiniteDensity (k z : ℕ) (r : Residues) : ℝ := by
  let Q := oddPrimesLE z
  let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (oddPrimesLE_spec z q hq).1⟩
  let T := Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)
  exact Erdos10.Variance.Dens Q k T (finiteProjection Q (oddPrimesLE_spec z) r)

/-- The same family indexed by an arbitrary finite head. -/
def finiteDensityOn (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)]
    (r : Residues) : ℝ :=
  Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) (finiteProjection Q hQ r)

/-- The same cylinder set as the finite covering event, defined by the zero
of E6's finite-cutoff density. -/
def coveringCylinder (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) [Fact (∀ q∈Q,q.Prime)] : Set Residues :=
  {r | finiteDensityOn k Q hQ r=0}

/-- Kernel-verified link between the product probability of a covering
cylinder and E6's finite counting probability. -/
theorem covering_cylinder_measure (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] : residueMeasure.real (coveringCylinder k Q hQ) = finiteCoverProbability k Q := by
  let P := Erdos10.Variance.PP Q
  let Z : Finset (ZMod P) := univ.filter (fun a => Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo P) a=0)
  have he : coveringCylinder k Q hQ = finiteProjection Q hQ ⁻¹' (Z:Set (ZMod P)) := by
    ext r
    simp [coveringCylinder,finiteDensityOn,Z,P]
  have hm : MeasurableSet (Z:Set (ZMod P)) := Z.finite_toSet.measurableSet
  rw [measureReal_def,he,←Measure.map_apply (finiteProjection_measurable Q hQ) hm,
    finiteProjection_measure Q hQ,smul_apply,smul_eq_mul,Measure.count_apply_finset,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,mul_comm,←div_eq_mul_inv]
  rfl

private def natShift (k n : ℕ) (a : Fin k → ℕ) : ZMod n := ∑ i,(2:ZMod n)^(a i)

private lemma natShift_reduce (k n : ℕ) (a : Fin k → ℕ) :
    natShift k n (fun i => a i % Erdos10.Variance.ordTwo n)=natShift k n a := by
  unfold natShift
  exact Finset.sum_congr rfl (fun i _ => pow_mod_orderOf _ _)

lemma prod_odd_of_good (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) : Odd (Erdos10.Variance.PP Q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert p Q hp ih =>
      simp only [Erdos10.Variance.PP,Finset.prod_insert hp]
      have h := hQ p (Finset.mem_insert_self p Q)
      exact (h.1.odd_of_ne_two h.2.ne').mul (ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq)))

private lemma finiteDensityOn_zero_iff (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] (r : Residues) :
    finiteDensityOn k Q hQ r=0 ↔ ∀ a : Fin k→ℕ, ¬IsUnit (finiteProjection Q hQ r-natShift k (Erdos10.Variance.PP Q) a) := by
  let P := Erdos10.Variance.PP Q
  let T := Erdos10.Variance.ordTwo P
  have hV : Erdos10.Variance.VV Q≠0 := (Erdos10.Variance.VV_pos Q (fun q hq => (hQ q hq).2.ne')).ne'
  have hT : 0<T := odd_order_positive (prod_odd_of_good Q hQ)
  have hT' : (T:ℝ)≠0 := by positivity
  unfold finiteDensityOn Erdos10.Variance.Dens
  rw [mul_eq_zero,or_iff_right (inv_ne_zero hV),mul_eq_zero,or_iff_right (inv_ne_zero (pow_ne_zero _ hT')),
    Nat.cast_eq_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h a ha
    let b (i : Fin k) : Fin T := ⟨a i%T,Nat.mod_lt _ hT⟩
    apply h b
    change IsUnit (finiteProjection Q hQ r - natShift k P (fun i => a i%T))
    rw [natShift_reduce]
    exact ha
  · intro h a
    exact h (fun i => (a i).val)

/-- Enlarging the finite prime set cannot undo a covering. -/
theorem covering_cylinder_mono (k : ℕ) {P Q : Finset ℕ} (hPQ : P⊆Q)
    (hP : ∀ q∈P,q.Prime ∧ 2<q) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈P,q.Prime)] [Fact (∀ q∈Q,q.Prime)] :
    coveringCylinder k P hP ⊆ coveringCylinder k Q hQ := by
  intro r hr
  change finiteDensityOn k P hP r=0 at hr
  change finiteDensityOn k Q hQ r=0
  rw [finiteDensityOn_zero_iff] at hr ⊢
  intro a h
  apply hr a
  apply (Erdos10.Variance.isUnit_iff_crt P _).mpr
  intro p
  have hp : p.val∈Q := hPQ p.prop
  have hh := (Erdos10.Variance.isUnit_iff_crt Q _).mp h ⟨p.val,hp⟩
  have he (S : Finset ℕ) (hS : ∀ s∈S,s.Prime ∧ 2<s) [Fact (∀ s∈S,s.Prime)]
      (j : S) : Erdos10.Variance.crt S (finiteProjection S hS r - natShift k (Erdos10.Variance.PP S) a) j =
        ZMod.finEquiv (j:ℕ) (r ⟨j,hS j j.prop⟩) - natShift k j.val a := by
    rw [map_sub,Pi.sub_apply,finiteProjection,RingEquiv.apply_symm_apply]
    have h' : Erdos10.Variance.crt S (natShift k (Erdos10.Variance.PP S) a) j = natShift k j.val a := by
      unfold natShift
      rw [map_sum]
      simp only [Finset.sum_apply,map_pow,map_ofNat,Pi.pow_apply]
      rfl
    rw [h']
  rw [he Q hQ] at hh
  rw [he P hP]
  exact hh

/-- Finite coverings are contained, up to a null set, in the zero event of
any almost-sure limit of the true finite-cutoff densities. -/
theorem piCov_le_profinite_zero (k : ℕ) (D : Residues→ℝ)
    (hLim : ∀ᵐ r ∂residueMeasure, Tendsto (fun z => profiniteDensity k z r) atTop (𝓝 (D r))) :
    piCov k≤residueMeasure.real {r | D r=0} := by
  unfold piCov
  apply csSup_le
  · exact ⟨_,∅,by simp,rfl⟩
  · rintro x ⟨Q,hQ,rfl⟩
    have : Fact (∀ q∈Q,q.Prime) := ⟨fun q h => (hQ q h).1⟩
    rw [←covering_cylinder_measure k Q hQ]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr
    apply measure_mono_ae
    filter_upwards [hLim] with r hr hCover
    have hEvt : ∀ᶠ z in atTop, profiniteDensity k z r=0 := by
      refine (eventually_ge_atTop (Q.sup id)).mono (fun z hz => ?_)
      have hz' : Q⊆oddPrimesLE z := by
        intro p hp
        exact Finset.mem_erase.mpr ⟨(hQ p hp).2.ne',Nat.mem_primesLE.mpr
          ⟨(Finset.le_sup (f := id) hp).trans hz,(hQ p hp).1⟩⟩
      let _ : Fact (∀ p∈oddPrimesLE z,p.Prime) := ⟨fun p hp => (oddPrimesLE_spec z p hp).1⟩
      exact covering_cylinder_mono k hz' hQ (oddPrimesLE_spec z) hCover
    exact tendsto_nhds_unique hr (tendsto_const_nhds.congr' (hEvt.mono (fun _ h => h.symm)))

/-- Disjoint prime sets give independent uniform CRT projections. -/
theorem pairProjection_measure (P Q : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 2<p) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] (hDis : Disjoint P Q) :
    residueMeasure.map (fun r => (finiteProjection P hP r,finiteProjection Q hQ r)) =
      (((Erdos10.Variance.PP P:ℝ≥0∞)⁻¹)*((Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹)) • Measure.count := by
  let A := oddSet P hP
  let B := oddSet Q hQ
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (fun q hqa hqb => Finset.disjoint_left.mp hDis (mem_oddSet hP q |>.mp hqa) (mem_oddSet hQ q |>.mp hqb))
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  let t (q : OddPrime) := if q∈A then crtCylinder P a q else crtCylinder Q b q
  have hEq : (fun r => (finiteProjection P hP r,finiteProjection Q hQ r)) ⁻¹' {(a,b)} =
      ((A∪B : Finset OddPrime):Set OddPrime).pi t := by
    rw [show (fun r => (finiteProjection P hP r,finiteProjection Q hQ r)) ⁻¹' {(a,b)} =
        (finiteProjection P hP ⁻¹' {a}) ∩ (finiteProjection Q hQ ⁻¹' {b}) by ext r; simp]
    rw [CRT_preimage,CRT_preimage]
    ext r
    simp only [Set.mem_inter_iff,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro h q hq
      rcases Finset.mem_union.mp hq with ha|hb
      · simpa only [t,ite_eq_left ha] using h.1 q ha
      · have hx := fun ha => Finset.disjoint_left.mp hAB ha hb
        simpa only [t,ite_eq_right hx] using h.2 q hb
    · intro h
      constructor
      · intro q ha
        have hqa : q∈A := ha
        have hh := h q (Finset.mem_union_left B hqa)
        change r q∈(if q∈A then crtCylinder P a q else crtCylinder Q b q) at hh
        rwa [ite_eq_left hqa] at hh
      · intro q hb
        have hx := fun ha => Finset.disjoint_left.mp hAB ha hb
        simpa only [t,ite_eq_right hx] using h q (Finset.mem_union_right _ hb)
  have hMeas (S : Finset ℕ) [Fact (∀ q∈S,q.Prime)] (x : ZMod (Erdos10.Variance.PP S)) (q : OddPrime) :
      MeasurableSet (crtCylinder S x q) := by
    unfold crtCylinder
    split
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ
  rw [Measure.map_apply ((finiteProjection_measurable P hP).prodMk (finiteProjection_measurable Q hQ))
      (measurableSet_singleton _),hEq,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]
  unfold residueMeasure
  rw [Measure.infinitePi_pi _ (fun q _ => by unfold t; split; exact hMeas P a q; exact hMeas Q b q),Finset.prod_union hAB]
  have hAtom (S : Finset ℕ) (hS : ∀ q∈S,q.Prime∧2<q) [Fact (∀ q∈S,q.Prime)] (x : ZMod (Erdos10.Variance.PP S)) :
      ∏ q∈oddSet S hS,residueCoordinate q (crtCylinder S x q) = (Erdos10.Variance.PP S:ℝ≥0∞)⁻¹ := by
    rw [←Measure.infinitePi_pi _ (fun q _ => hMeas S x q),←CRT_preimage,←show residueMeasure=Measure.infinitePi residueCoordinate from rfl,
      ←Measure.map_apply (finiteProjection_measurable S hS) (measurableSet_singleton _),finiteProjection_measure S hS,
      smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]
  have ha : (∏ q∈A,residueCoordinate q (t q))=(Erdos10.Variance.PP P:ℝ≥0∞)⁻¹ := by
    rw [←hAtom P hP a]
    exact Finset.prod_congr rfl (fun q hq => by rw [show t q=crtCylinder P a q from ite_eq_left hq])
  have hb : (∏ q∈B,residueCoordinate q (t q))=(Erdos10.Variance.PP Q:ℝ≥0∞)⁻¹ := by
    rw [←hAtom Q hQ b]
    exact Finset.prod_congr rfl (fun q hq => by rw [show t q=crtCylinder Q b q from ite_eq_right (fun h => Finset.disjoint_left.mp hAB h hq)])
  rw [ha,hb]

end Erdos10.E1
