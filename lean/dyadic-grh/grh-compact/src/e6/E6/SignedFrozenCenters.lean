import E6.SignedFreezeCell

/-! # Combinatorial summation over the frozen reduced centers -/

namespace Erdos10.Explicit.Signed
open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def centersAt (Q : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 Q)×ˢ(range (Q+1))).filter (fun u => u.2≤u.1 ∧ Nat.Coprime u.2 u.1)

def frozenMoment (Q L j : ℕ) : ℝ :=
  ∑ u∈centersAt Q,cellWeight u*denSize u*centerPower L j u

lemma mem_centersAt {Q : ℕ} {u : ℕ×ℕ} : u∈centersAt Q ↔
    1≤u.1 ∧ u.1≤Q ∧ u.2≤u.1 ∧ Nat.Coprime u.2 u.1 := by
  simp only [centersAt,mem_filter,mem_product,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,h₃,h₄⟩; exact ⟨h₁,h₂,h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨⟨⟨h₁,h₂⟩,by omega⟩,h₃,h₄⟩

lemma sum_centersAt (Q : ℕ) (f : ℕ×ℕ→ℝ) :
    (∑ u∈centersAt Q,f u) = ∑ q∈Icc 1 Q,∑ b∈(range (q+1)).filter (fun b=>Nat.Coprime b q),f (q,b) := by
  rw [centersAt,sum_filter,sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter]
  apply sum_congr
  · ext b
    simp only [mem_filter,mem_range]
    have hh := (mem_Icc.mp hq).2
    omega
  · intros; rfl

lemma centers_b_eq_cop {q : ℕ} (hq : 1<q) :
    (range (q+1)).filter (fun b=>Nat.Coprime b q)=Erdos10.GRH.cop q := by
  unfold Erdos10.GRH.cop
  ext b
  simp only [mem_filter,mem_range]
  constructor
  · rintro ⟨hb,hc⟩
    refine ⟨?_,hc⟩
    by_contra hn
    have he : b=q := by omega
    subst b
    simp [Nat.Coprime] at hc
    omega
  · rintro ⟨hb,hc⟩; exact ⟨by omega,hc⟩

lemma centers_one : (range (1+1)).filter (fun b=>Nat.Coprime b 1) = ({0,1}:Finset ℕ) := by decide

lemma dyadic_at_zero_one (L : ℕ) : dyadic L 0 = dyadic L 1 := by
  unfold dyadic
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_zero,mul_one]
  have hz : phase (0:ℝ)=1 := by simp [phase]
  rw [hz]
  exact (by exact_mod_cast phase_int ((2^(i+1):ℕ):ℤ) : phase (((2^(i+1):ℕ):ℝ))=1).symm

lemma frozenMoment_eq (Q L j : ℕ) : frozenMoment Q L j=discreteMoment Q L j := by
  unfold frozenMoment discreteMoment
  rw [sum_centersAt]
  refine sum_congr rfl fun q hq => ?_
  have hq₁ := (mem_Icc.mp hq).1
  by_cases he : q=1
  · subst q
    rw [centers_one,cop_one_eq_singleton,sum_insert (by decide),sum_singleton,sum_singleton]
    norm_num [cellWeight,denSize,centerPower,center,arcCoeff_one,← dyadic_at_zero_one]
    ring
  · have hgt : 1<q := by omega
    rw [centers_b_eq_cop hgt,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    simp [cellWeight,denSize,centerPower,center,he]

lemma weight_sum_bound (Q : ℕ) :
    (∑ u∈centersAt Q,cellWeight u)≤1+diagonalWeight (Q:ℝ) := by
  rw [sum_centersAt]
  unfold diagonalWeight
  rw [Nat.floor_natCast]
  have hg (q : ℕ) (hq : q∈Icc 1 Q) :
      (∑ b∈(range (q+1)).filter (fun b=>Nat.Coprime b q),cellWeight (q,b)) =
        (ArithmeticFunction.moebius q:ℝ)^2/(Nat.totient q:ℝ)+(if q=1 then 1 else 0) := by
    by_cases he : q=1
    · subst q
      rw [centers_one,sum_insert (by decide),sum_singleton]
      norm_num [cellWeight,arcCoeff_one,ArithmeticFunction.isMultiplicative_moebius.map_one]
    · have hq₁ : 1<q := by have := (mem_Icc.mp hq).1; omega
      rw [centers_b_eq_cop hq₁]
      simp only [cellWeight, Prod.fst, sum_const, nsmul_eq_mul, if_neg he, add_zero]
      have hc : (Erdos10.GRH.cop q).card=Nat.totient q := by
        simp [Erdos10.GRH.cop,Nat.totient,Nat.coprime_comm]
      rw [hc, mul_comm]
      exact arcCoeff_sq_mul_totient q (by omega)
  rw [sum_congr rfl hg,sum_add_distrib,Finset.sum_ite_eq']
  by_cases h : 1∈Icc 1 Q <;> simp [h] <;> linarith

lemma arcCenters_eq_centersAt (X : ℝ) : arcCenters X=centersAt ⌊cutoff X⌋₊ := rfl

lemma innerCenters_subset {X : ℝ} (hX : 3≤X) : centersAt ⌊innerCutoff X⌋₊⊆arcCenters X := by
  intro u hu
  rw [arcCenters_eq_centersAt,mem_centersAt]
  have hp : 1≤Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hinner : innerCutoff X≤cutoff X := by
    unfold innerCutoff
    exact div_le_self (cutoff_nonneg (by linarith)) (one_le_pow₀ hp)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_centersAt.mp hu
  exact ⟨h₁,h₂.trans (Nat.floor_le_floor hinner),h₃,h₄⟩

lemma eventually_weight_sum_le : ∀ᶠ X : ℝ in atTop, (∑ u∈arcCenters X,cellWeight u)≤2*Real.log X := by
  filter_upwards [diagonalWeight_outer_le, eventually_ge_atTop (3:ℝ)] with X hX h₃
  have hlog : 1≤Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hc : 0≤cutoff X := cutoff_nonneg (by linarith)
  have hcut : ⌊(⌊cutoff X⌋₊:ℝ)⌋₊=⌊cutoff X⌋₊ := Nat.floor_natCast _
  rw [arcCenters_eq_centersAt]
  have hh := weight_sum_bound ⌊cutoff X⌋₊
  unfold diagonalWeight at hh hX
  rw [hcut] at hh
  linarith only [hh,hX,hlog]

end
end Erdos10.Explicit.Signed
