import E6.SignedFullAverage

/-! # Johnston--Trudgian on the actual unconditional prime prefix cutoff -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond
open scoped Topology Classical
noncomputable section

lemma singularSeries_nonneg_witness (h : ℕ) : 0 ≤ singularSeries h := by
  have ht : 0≤twinConstant := by
    unfold twinConstant
    apply tprod_nonneg
    intro p
    split_ifs with hp
    · have h3 : (3:ℝ)≤p := by exact_mod_cast hp.2
      have hd : 0<((p:ℝ)-1)^2 := pow_pos (by linarith) _
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hd).2
      nlinarith [sq_nonneg ((p:ℝ)-2)]
    · positivity
  unfold singularSeries
  refine mul_nonneg (by positivity) (prod_nonneg fun p hp=>?_)
  have hp' : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

lemma sing_nonneg_witness (h : ℤ) : 0 ≤ sing h := by
  unfold sing
  split_ifs
  · rw [twinC2_eq_signed]
    exact singularSeries_nonneg_witness h.natAbs
  · exact le_rfl

lemma pairSum_eq_wPair_abs (ε₀ X : ℝ) (h : ℤ) : pairSum ε₀ X h=wPair (PP ε₀ X) h.natAbs := by
  unfold pairSum wPair
  rw [sum_filter,sum_product]
  by_cases hh : 0≤h
  · conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    have he : ((q:ℤ)-p=h) ↔ q=p+h.natAbs := by
      have h' := Int.natAbs_of_nonneg hh
      omega
    simp only [he]
    split_ifs <;> ring
  · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have he : ((q:ℤ)-p=h) ↔ p=q+h.natAbs := by
      have h' : (h.natAbs:ℤ)=-h := by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hh)]
      omega
    simp only [he]

lemma even_natAbs_witness {h : ℤ} (hh : Even h) : Even h.natAbs := by
  have h' : Even ((h.natAbs:ℕ):ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 h with hc|hc
    · rwa [abs_of_nonneg hc]
    · rw [abs_of_nonpos hc]; exact hh.neg
  exact even_iff_two_dvd.mpr (by exact_mod_cast (even_iff_two_dvd.mp h'))

lemma pairSum_zero_of_bad {ε₀ X : ℝ} (hP : ∀ p∈PP ε₀ X,p.Prime ∧ Odd p) {h : ℤ}
    (hbad : ¬ Even h ∨ ⌊X⌋₊≤h.natAbs) : pairSum ε₀ X h=0 := by
  unfold pairSum
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg fun hh=>?_ 
  rcases hbad with he|he
  · obtain ⟨r,hr⟩ := (hP p hp).2
    obtain ⟨s,hs⟩ := (hP q hq).2
    exact he ⟨(s:ℤ)-(r:ℤ),by omega⟩
  · have hp' := mem_Icc.mp (mem_filter.mp hp).1
    have hq' := mem_Icc.mp (mem_filter.mp hq).1
    rw [← hh] at he
    rcases le_total p q with hpq|hpq
    · rw [Int.natAbs_natCast_sub_natCast_of_ge hpq] at he
      omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le hpq] at he
      omega

lemma uncond_pair_of_JT (ε₀ : ℝ) (he : ε₀ < 1) (hJT : JohnstonTrudgianProp2) : PairSieveInput ε₀ := by
  intro ε hε
  filter_upwards [prefixPair_weighted hJT ε hε,eventually_PP_odd_prime ε₀ he,eventually_ge_atTop (2:ℝ)]
    with X hPair hOdd hX
  have hx : 0≤X := by linarith
  intro h hh _
  by_cases hgood : Even h ∧ h.natAbs<⌊X⌋₊
  · have hs : sing h=singularSeries h.natAbs := by
      rw [sing,if_pos ⟨hgood.1,hh⟩,twinC2_eq_signed,singularSeries]
    have hbound := hPair h.natAbs (Int.natAbs_pos.mpr hh) hgood.2 (even_natAbs_witness hgood.1)
    have hSub := PP_subset_prefix hx hOdd
    rw [pairSum_eq_wPair_abs,hs]
    calc
      _ ≤ wPair (inputPrimes .prefix X) h.natAbs := by
        unfold wPair
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ (product_subset_product hSub hSub)
        · exact fun _ _ _=>mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
      _ ≤ (33907/10000+ε)*singularSeries h.natAbs*(⌊X⌋₊:ℝ) := hbound
      _ ≤ (33907/10000+ε)*singularSeries h.natAbs*X :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by have := singularSeries_nonneg_witness h.natAbs; positivity)
      _ = _ := by ring
  · have hz := pairSum_zero_of_bad (h := h) hOdd (by push_neg at hgood; by_cases hev : Even h; exact Or.inr (hgood hev); exact Or.inl hev)
    rw [hz]
    have := sing_nonneg_witness h
    positivity

end
end Erdos10.Explicit.Signed
