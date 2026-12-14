import E5.WeightedMomentBarrierHeavyEnergy
import E5.WeightedMomentBarrierScaleSums

/-! # Uniform local energy budgets per band and scale -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory Asymptotics
open scoped Classical Topology
noncomputable section

lemma twice_bandBase {L : ℕ} (hL : 0<L) : 2*bandBase L = (2:ℕ)^L := by
  unfold bandBase
  conv_rhs => rw [← Nat.sub_add_cancel hL, pow_succ, Nat.mul_comm]

lemma level_succ_le_two_pow (j : ℕ) : j+1≤(2:ℕ)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; have : 0<(2:ℕ)^j := by positivity
                 omega

lemma bandBase_ge_level {L : ℕ} (hL : 0<L) : L≤bandBase L := by
  unfold bandBase
  have h := level_succ_le_two_pow (L-1)
  omega

lemma bandBase_tendsto : Tendsto (fun L : ℕ => (bandBase L:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  exact_mod_cast bandBase_ge_level hL

lemma eventually_log_sq_linear (A : ℝ) (hA : 0≤A) (d : ℝ) (hd : 0<d) :
    ∀ᶠ x : ℝ in atTop, A*(Real.log x)^2≤d*x := by
  let ε := d/(A+1)
  have he : 0<ε := by dsimp [ε]; positivity
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound he
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with x hh hx
  have hx' : 0≤x := by linarith
  rw [Real.rpow_one,Real.norm_of_nonneg hx',Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  have hε : ε*(A+1)=d := div_mul_cancel₀ _ (by positivity)
  have hab := mul_le_mul_of_nonneg_left hh hA
  have hpass := congrArg (fun y : ℝ => y*x) hε
  nlinarith only [hab,hpass,mul_nonneg he.le hx']

/-- Maximum length of any changed cell. `A N log²N` is the count-scale product bound. -/
lemma member_len_sq_le_of_count {S : ℕ→Finset Cell} {A : ℝ} {L : ℕ}
    (hc : ∀ j : ℕ, (((S L).filter (fun J=>J.level=j)).card:ℝ)*(2:ℝ)^(2*j) ≤ A*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2)
    {J : Cell} (hJ : J∈S L) :
    (J.len:ℝ)^2≤A*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2 := by
  have hcard : (1:ℝ)≤((S L).filter (fun K=>K.level=J.level)).card := by
    exact_mod_cast card_pos.mpr (⟨J,mem_filter.mpr ⟨hJ,rfl⟩⟩ : ((S L).filter (fun K=>K.level=J.level)).Nonempty)
  calc
    _ = 1*(2:ℝ)^(2*J.level) := by simp [Cell.len, pow_mul, Nat.mul_comm 2 J.level]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (hc J.level)

structure BandBudgets (S : ℕ→Finset Cell) (A B : ℝ) : Prop where
  nonneg : 0≤A ∧ 0≤B
  count : ∀ᶠ L : ℕ in atTop, ∀ j : ℕ,
    (((S L).filter (fun J=>J.level=j)).card:ℝ)*(2:ℝ)^(2*j)≤A*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2
  massSq : ∀ᶠ L : ℕ in atTop, ∀ j : ℕ,
    (∑ J∈(S L).filter (fun J=>J.level=j),(J.mass unitWeights)^2)≤B*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2

lemma bandBudgets_of_count {c : ℝ} {S : ℕ→Finset Cell} (hv : ∀ L, ValidCells c L (S L))
    (hcount : CellCount S) (hs : Selberg2Input unitWeights) : ∃ A B : ℝ, BandBudgets S A B := by
  obtain ⟨A,hA,hc⟩ := hcount
  obtain ⟨B,hB,hs⟩ := hs
  have hNh : Tendsto (fun L : ℕ => (bandBase L:ℝ)/2) atTop atTop := bandBase_tendsto.atTop_div_const (by norm_num)
  have hlog := bandBase_tendsto.eventually (eventually_log_sq_linear A hA (1/16) (by norm_num))
  refine ⟨A,16*A+12*B,⟨⟨hA,by positivity⟩,hc,?_⟩⟩
  filter_upwards [hc,bandBase_tendsto.eventually hs,hNh.eventually hs,hlog,
    bandBase_tendsto.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with L hc hS hS' hlog hN hL
  intro j
  let N : ℝ := bandBase L
  let H : ℝ := (2:ℝ)^j
  let V := (S L).filter (fun J=>J.level=j)
  let M (J : Cell) := J.mass unitWeights
  let F := V.filter (fun J=>M J≤4*H)
  let G := V.filter (fun J=>¬ M J≤4*H)
  have hN₀ : 0<N := by linarith
  have hH : 1≤H := one_le_pow₀ (by norm_num)
  have hTs : 0≤(16*A+12*B)*N*(Real.log N)^2 := by positivity
  by_cases hv' : V.Nonempty
  · obtain ⟨J,hJ⟩ := hv'
    have hJ' := mem_filter.mp hJ
    have hcell : (J.len:ℝ)=H := by simp [Cell.len,hJ'.2,H]
    have hlen := member_len_sq_le_of_count hc hJ'.1
    rw [hcell] at hlen
    change H^2 ≤ A*N*(Real.log N)^2 at hlen
    have hlen' : H≤N/4 := by
      apply le_of_pow_le_pow_left₀ (by positivity : 2≠0) (by positivity) (n := 2)
      have hh := mul_le_mul_of_nonneg_right hlog hN₀.le
      nlinarith only [hlen,hh]
    have hdis : (↑G : Set Cell).PairwiseDisjoint Cell.span := fun J hJ K hK hne =>
      (hv L).disjoint (mem_filter.mp (mem_filter.mp hJ).1).1 (mem_filter.mp (mem_filter.mp hK).1).1 hne
    have hG : (∑ J∈G,M J^2)≤12*B*N*(Real.log N)^2 := by
      refine heavy_energy_le G hN hH hlen' hB ?_ hdis ?_ ?_
      · intro J hJ
        obtain ⟨hJv,hm⟩ := mem_filter.mp hJ
        obtain ⟨hJ,hl⟩ := mem_filter.mp hJv
        have hi := (hv L).inside J hJ
        have hh : (J.hi:ℝ)≤2*N := by
          have hq := hi.2.2.trans_eq (twice_bandBase hL).symm
          dsimp [N]
          exact_mod_cast hq
        have hLo : N≤(J.lo:ℝ) := by
          dsimp [N]
          exact_mod_cast hi.2.1
        exact ⟨by simp [Cell.len,hl,H],hLo,hh,lt_of_not_ge hm⟩
      · simpa only [show 2*((bandBase L:ℝ)/2)=(bandBase L:ℝ) by ring] using hS' (2*H) (by linarith) (by linarith)
      · exact hS (2*H) (by linarith) (by linarith)
    have hF : (∑ J∈F,M J^2)≤16*A*N*(Real.log N)^2 := by
      have hF' : (∑ J∈F,M J^2)≤∑ _∈F,16*H^2 := by
        apply sum_le_sum
        intro K hK
        have hh := pow_le_pow_left₀ K.mass_unit_nonneg (mem_filter.mp hK).2 2
        nlinarith only [hh]
      have hcard : (F.card:ℝ)≤V.card := by exact_mod_cast card_le_card (filter_subset _ _)
      have hCd : (V.card:ℝ)*H^2≤A*N*(Real.log N)^2 := by
        dsimp [H]
        rw [← pow_mul,Nat.mul_comm j 2]
        exact hc j
      rw [sum_const,nsmul_eq_mul] at hF'
      have hh := mul_le_mul_of_nonneg_right hcard (show 0≤16*H^2 by positivity)
      nlinarith only [hF',hh,hCd]
    change (∑ J∈V,M J^2)≤_
    have hsplit := sum_filter_add_sum_filter_not (s := V) (p := fun J=>M J≤4*H) (f := fun J=>M J^2)
    change (∑ J∈F,M J^2)+(∑ J∈G,M J^2)=(∑ J∈V,M J^2) at hsplit
    change _ ≤ (16*A+12*B)*N*(Real.log N)^2
    linarith only [hsplit,hF,hG]
  · change (∑ J∈V,M J^2)≤(16*A+12*B)*N*(Real.log N)^2
    rw [not_nonempty_iff_eq_empty.mp hv',sum_empty]
    exact hTs

end
end Erdos10.WeightedBarrier
