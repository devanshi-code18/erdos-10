module
public import E1.ActualCoverage
@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- The budget-specific conclusion of Theorem 9.4. That theorem supplies
some positive even `K` and this predicate at `K`; any residue system is
equivalently a single residue on the product by the Chinese remainder theorem. -/
def UniformCongruenceAvoidanceAt (K : ℕ) : Prop := ∀ (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime∧2<q),
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
    ∀ r : ZMod (Erdos10.Variance.PP Q), ∃ a : Fin K→ℕ, (∀ i,0 < a i) ∧
      IsUnit (r-∑ i,(2:ZMod (Erdos10.Variance.PP Q))^(a i))

/-- The unused exponents may be fixed and moved into the target residue.
This establishes monotonicity for the entire theorem, not for a fixed shift. -/
theorem uniformCongruenceAvoidance_mono {K k : ℕ} (h : UniformCongruenceAvoidanceAt K) (hk : K≤k) :
    UniformCongruenceAvoidanceAt k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro Q hQ
  dsimp only
  intro r
  let N := Erdos10.Variance.PP Q
  let b : Fin j→ℕ := fun _ => 1
  let v : ZMod N := ∑ i,(2:ZMod N)^(b i)
  obtain ⟨a,ha,hA⟩ := h Q hQ (r-v)
  refine ⟨Fin.append a b,?_ ,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using ha j
    · simp [b]
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    rw [←show v=(∑ i,(2:ZMod N)^b i) from rfl]
    convert hA using 1
    ring

theorem piCov_zero_of_uniformCongruence (K k : ℕ) (h : UniformCongruenceAvoidanceAt K) (hk : K≤k) : piCov k=0 := by
  have hh := uniformCongruenceAvoidance_mono h hk
  have hAll (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime∧2<q) :
      @finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩=0 := by
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
    let N := Erdos10.Variance.PP Q
    let L := Erdos10.Variance.ordTwo N
    have hL : 0<L := odd_order_positive (prod_odd_of_good Q hQ)
    have hv := Erdos10.Variance.VV_pos Q (fun p hp => (hQ p hp).2.ne')
    have hL' : (0:ℝ)<L := by exact_mod_cast hL
    have hD (r : ZMod N) : Erdos10.Variance.Dens Q k L r ≠ 0 := by
      obtain ⟨a,_,hA⟩ := hh Q hQ r
      let b (i : Fin k) : Fin L := ⟨a i%L,Nat.mod_lt _ hL⟩
      have hEq : Erdos10.Variance.shift N b=∑ i,(2:ZMod N)^(a i) := by
        unfold Erdos10.Variance.shift
        exact Finset.sum_congr rfl (fun i _ => pow_mod_orderOf _ _)
      have hm : b∈survivingHeads k L Q r := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,hEq ▸ hA⟩
      have hC : (0:ℝ)<(survivingHeads k L Q r).card := by exact_mod_cast (Finset.card_pos.mpr ⟨b,hm⟩)
      unfold Erdos10.Variance.Dens
      change (Erdos10.Variance.VV Q)⁻¹ * (((L:ℝ)^k)⁻¹*((survivingHeads k L Q r).card:ℝ)) ≠ 0
      exact ne_of_gt (by positivity)
    unfold finiteCoverProbability
    have hF : (univ.filter (fun r : ZMod N => Erdos10.Variance.Dens Q k L r=0))=∅ := by
      ext r
      simp [hD]
    change ((univ.filter (fun r : ZMod N => Erdos10.Variance.Dens Q k L r=0)).card:ℝ)/(N:ℝ)=0
    simp [hF]
  unfold piCov
  have hset : {a | ∃ (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime∧2<q),
      a = @finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩} = {(0:ℝ)} := by
    ext a
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      exact Set.mem_singleton_iff.mpr (hAll Q hQ)
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨∅,by simp,h.trans (hAll ∅ (by simp)).symm⟩
  rw [hset,csSup_singleton]

/-- The final sentence of 8.15, using the separately stated Theorem 9.4. -/
theorem fixed_romanoff_zero_of_congruence (hm : MertensReciprocal) (hl : MertensLogPrime)
    (K k : ℕ) (hk : 1≤k) (h : UniformCongruenceAvoidanceAt K) (hkK : K≤k) :
    residueMeasure.real {r | densityLimit k r=0}=0 :=
  (fixed_romanoff hm hl k hk).trans (piCov_zero_of_uniformCongruence K k h hkK)

/-- Adding `2^0` represents the successor with one extra exponent. -/
theorem oddPrimeRepresented_succ {k n : ℕ} (h : oddPrimeRepresented k n) : oddPrimeRepresented (k+1) (n+1) := by
  obtain ⟨p,j,hp,ho,hj,a,ha⟩ := h
  refine ⟨p,j+1,hp,ho,by omega,Fin.cons 0 a,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,pow_zero]
  omega

def allFailureDensity (k X : ℕ) : ℝ :=
    ((((Finset.Ioc 0 X).filter (fun n => ¬oddPrimeRepresented k n)).card:ℝ)/(X:ℝ))

/-- The parity lift is an exact finite counting comparison. -/
theorem allFailureDensity_le_odd (k X : ℕ) : allFailureDensity (k+1) X ≤ oddFailureDensity k X := by
  let F := (Finset.Ioc 0 X).filter (fun n => ¬oddPrimeRepresented (k+1) n)
  let B := (Finset.Ioc 0 X).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)
  let G (n : ℕ) := if Odd n then n else n-1
  let f (n : ℕ) : ℕ×Bool := (G n,decide (Odd n))
  have hf : ∀ n∈F,f n∈B×ˢ(Finset.univ:Finset Bool) := by
    intro n hn
    obtain ⟨⟨h₀,hX⟩,hn⟩ := Finset.mem_filter.mp hn |>.imp Finset.mem_Ioc.mp id
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    by_cases h : Odd n
    · simp only [f,G,ite_eq_left h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₀,hX⟩,h,fun hrep =>
        let ⟨p,j,hp,ho,hj,a,ha⟩ := hrep
        hn ⟨p,j,hp,ho,by omega,a,ha⟩⟩
    · simp only [f,G,ite_eq_right h]
      have hE : Even n := Nat.not_odd_iff_even.mp h
      have h₂ : 0<n-1 := by obtain ⟨i,hi⟩ := hE; omega
      have hEven : Odd (n-1) := by
        obtain ⟨i,hi⟩ := hE
        exact ⟨i-1,by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₂,(Nat.sub_le ..).trans hX⟩,hEven,fun hrep =>
        hn (by simpa only [Nat.sub_add_cancel h₀] using oddPrimeRepresented_succ hrep)⟩
  have hInj : (F:Set ℕ).InjOn f := by
    intro n hn m hm heq
    have h₀ := congrArg Prod.fst heq
    have h₁ := congrArg Prod.snd heq
    have hN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hM := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    simp only [f] at h₀ h₁
    have hOdd : Odd n↔Odd m := by
      constructor
      · intro h
        exact of_decide_eq_true (h₁.symm.trans (decide_eq_true h))
      · intro h
        exact of_decide_eq_true (h₁.trans (decide_eq_true h))
    by_cases h : Odd n
    · simpa only [G,ite_eq_left h,ite_eq_left (hOdd.mp h)] using h₀
    · have h' : ¬Odd m := fun hm => h (hOdd.mpr hm)
      simp only [G,ite_eq_right h,ite_eq_right h'] at h₀
      omega
  have hC := Finset.card_le_card_of_injOn f hf hInj
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,mul_comm] at hC
  change (F.card:ℝ)/(X:ℝ) ≤ (2*(B.card:ℝ))/(X:ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)

/-- The density-one corollaries in 8.17, with the paper's two named
arithmetic inputs plus the classical Mertens estimates. -/
theorem fixed_density_one_of_congruence (hm : MertensReciprocal) (hl : MertensLogPrime)
    (hLocal : FixedLocal83Interface) (hHL : AveragedHardyLittlewood) (K : ℕ) (hK : 2≤K)
    (h : UniformCongruenceAvoidanceAt K) :
    Tendsto (oddFailureDensity K) atTop (𝓝 0) ∧ Tendsto (allFailureDensity (K+1)) atTop (𝓝 0) := by
  have hD := fixed_density hm hl hLocal hHL K hK
  rw [piCov_zero_of_uniformCongruence K K h le_rfl] at hD
  refine ⟨hD,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD ?_ (allFailureDensity_le_odd K)⟩
  intro n
  unfold allFailureDensity
  positivity

end Erdos10.E1
