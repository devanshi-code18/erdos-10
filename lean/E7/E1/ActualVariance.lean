module
public import E1.Actual
@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- Total nonempty squarefree weight from the finite prime set. -/
def finiteDivisorMass (Q : Finset ℕ) : ℝ := ∑ t∈Q.powerset.erase ∅,divisorWeight t

theorem finiteDivisorMass_le (hm : MertensReciprocal) : ∃ C : ℝ, 0<C ∧
    ∀ z : ℕ, 3≤z → ∀ Q : Finset ℕ, Q⊆oddPrimesLE z → finiteDivisorMass Q≤C*Real.log z := by
  obtain ⟨C,_,hM⟩ := hm
  refine ⟨Real.exp (C+1),Real.exp_pos _,?_⟩
  intro z hz Q hQ
  have hPrime (q : ℕ) (hq : q∈Q) := oddPrimesLE_spec z q (hQ hq)
  have hA (q : ℕ) (hq : q∈Q) : primeWeight q = (1:ℝ)/q+2/((q:ℝ)*((q:ℝ)-2)) := by
    have hq2 : (2:ℝ)<q := by exact_mod_cast (hPrime q hq).2
    have hq0 : (0:ℝ)<q := by linarith
    have hq₂ : 0<(q:ℝ)-2 := by linarith
    unfold primeWeight
    field_simp
    ring
  have hSubset : Q⊆Nat.primesLE z := fun _ hq => (Finset.mem_erase.mp (hQ hq)).2
  have hP := Finset.sum_le_sum_of_subset_of_nonneg hSubset (f:=fun p : ℕ => (1:ℝ)/p) (fun _ _ _ => by positivity)
  have hz' : (3:ℝ)≤z := by exact_mod_cast hz
  have hMr := (abs_le.mp (hM z (by linarith))).2
  rw [Nat.floor_natCast] at hMr
  have hCorr := correction_bound Q (fun q hq => ⟨(hPrime q hq).1.odd_of_ne_two (hPrime q hq).2.ne', (hPrime q hq).2⟩)
  have hW : (∑ q∈Q,primeWeight q) ≤ Real.log (Real.log z)+(C+1) := by
    rw [Finset.sum_congr rfl hA,Finset.sum_add_distrib]
    linarith only [hP,hMr,hCorr]
  have hl : 0<Real.log z := Real.log_pos (by linarith)
  unfold finiteDivisorMass
  rw [sum_weight_nonempty]
  calc
    _ ≤ ∏ q∈Q,(1+primeWeight q) := by
      exact sub_le_self _ (by norm_num)
    _ ≤ Real.exp (∑ q∈Q,primeWeight q) := weight_prod_bound Q
    _ ≤ _ := by
      have h := Real.exp_le_exp.mpr hW
      rw [Real.exp_add,Real.exp_log hl,mul_comm] at h
      exact h

/-- Variance on a non-covered head for the actual box law. The error term
retains its precise dependence on the head period and the tail cutoff. -/
theorem actual_box_variance_le (hm : MertensReciprocal) (hl : MertensLogPrime)
    (k H Y : ℕ) (hY : 8≤Y) (hH : 2*headPeriod Y≤H) (P Q : Finset ℕ) (hQ : ∀ q∈Q,TailPrime Y q)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)]
    (hRP : (2:ZMod (Erdos10.Variance.PP P))^headPeriod Y=1)
    (a : ZMod (Erdos10.Variance.PP P)) (ha : (survivingHeads (k+1) H P a).Nonempty) :
    let W := weightedDens Q (survivingBoxWeight (k+1) H P a) (Erdos10.Variance.shift (Erdos10.Variance.PP Q))
    (Erdos10.Variance.PP Q:ℝ)⁻¹ * ∑ b, (W b-1)^2 ≤ romanoff Y + (2*(headPeriod Y:ℝ)/(H:ℝ))*finiteDivisorMass Q := by
  dsimp only
  let M := headPeriod Y
  let N := Erdos10.Variance.PP Q
  let u := Erdos10.Variance.shift (K:=k+1) (T:=H) N
  let w := survivingBoxWeight (k+1) H P a
  let μ := 2*(M:ℝ)/(H:ℝ)
  let α (t : Finset ℕ) := 1/(reducedOrder Y t:ℝ)+μ
  have hGood (q : ℕ) (hq : q∈Q) : q.Prime∧2<q := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have hAtom (e : ℕ) (he : e∈N.divisors.filter (1<·)) (r : ZMod e) :
      (∑ i, if (u i).cast=r then w i else 0) ≤ α e.primeFactors := by
    have hd : e∣N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    obtain ⟨K,hK,hPP⟩ := by
      have hh := (Finset.mem_filter.mp he).1
      rw [Erdos10.Variance.divisors_eq Q] at hh
      exact Finset.mem_image.mp hh
    have hSub := Finset.mem_powerset.mp hK
    let _ : Fact (∀ q∈K,q.Prime) := ⟨fun q hq => (hQ q (hSub hq)).1⟩
    have hOrder : orderOf ((2:ZMod e)^M) = reducedOrder Y e.primeFactors := by
      subst e
      rw [prod_primeFactors_eq_of_primes K (fun q hq => (hGood q (hSub hq)).1)]
      exact ordTwo_pow_eq_reduced Y K
    have heOdd : Odd e := by rw [←hPP]; exact prod_odd_of_good K (fun q hq => hGood q (hSub hq))
    have hh := survivingBox_atom k H M (Nat.lcmUpto_pos Y) hH P hRP a ha e heOdd r
    rw [hOrder] at hh
    refine le_trans (le_of_eq ?_) hh
    apply Finset.sum_congr rfl
    intro i _
    have h := Erdos10.Variance.shift_cast hd i
    change (u i).cast = _ at h
    rw [h]
  have hSum := survivingBoxWeight_sum (k+1) H P a ha
  have hV := weighted_variance_le_atoms Q hGood w u (survivingBoxWeight_nonneg (k+1) H P a) hSum α (fun _ => by unfold α μ; positivity) hAtom
  have hMass : (∑ t∈Q.powerset.erase ∅,divisorWeight t*α t) ≤ romanoff Y+μ*finiteDivisorMass Q := by
    have hE (t : Finset ℕ) (ht : t∈Q.powerset.erase ∅) : divisorWeight t*α t = RomanoffTerm Y t+μ*divisorWeight t := by
      have hh := Finset.mem_erase.mp ht
      have ht' : t.Nonempty∧∀ q∈t,TailPrime Y q :=
        ⟨Finset.nonempty_iff_ne_empty.mpr hh.1,fun q hq => hQ q ((Finset.mem_powerset.mp hh.2) hq)⟩
      rw [RomanoffTerm,ite_eq_left ht']
      unfold α
      ring
    rw [Finset.sum_congr rfl hE,Finset.sum_add_distrib,←Finset.mul_sum]
    have hSummable : Summable (RomanoffTerm Y) := by
      obtain ⟨C,_,h⟩ := (fixed_SY hm hl).1
      exact (h Y hY).1
    exact add_le_add_left (hSummable.sum_le_tsum _ (fun t _ => romanoffTerm_nonneg Y t)) _
  have hV' := hV.trans hMass
  have hMean := weighted_density_mean Q (fun q hq => (hGood q hq).2.ne') w u hSum
  have hN : (N:ℝ)≠0 := by exact_mod_cast Erdos10.Variance.PP_ne_zero Q
  change (N:ℝ)⁻¹*∑ r,(weightedDens Q w u r-1)^2 ≤ _
  have hIdentity (r : ZMod N) : (weightedDens Q w u r-1)^2 = weightedDens Q w u r^2-2*weightedDens Q w u r+1 := by ring
  simp_rw [hIdentity,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have hI := inv_mul_cancel₀ hN
  nlinarith only [hV',hMean,hI]

end Erdos10.E1
