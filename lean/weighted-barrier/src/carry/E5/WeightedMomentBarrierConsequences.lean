import E5.WeightedMomentBarrierStatement

/-! # Consequences of perturbations and the Mersenne obstruction -/

namespace Erdos10.WeightedBarrier
open Filter Finset Asymptotics
open scoped Classical Topology
noncomputable section

lemma exp_eventually_le_rpow (δ b ε : ℝ) (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ L : ℕ in atTop, Real.exp (-δ*(L:ℝ))≤ε*(L:ℝ)^b := by
  have he := (isLittleO_exp_neg_mul_rpow_atTop hδ b).bound hε
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he
  filter_upwards [ht] with L hL
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hL

lemma tiltInput_of_perturbation {w : Weights} (h₀ : TiltInput unitWeights) (hw : TiltPerturbation w) : TiltInput w := by
  intro A T hA hT
  obtain ⟨B,hB,h₀⟩ := h₀ A T hA hT
  obtain ⟨δ,D,hδ,hD,hw⟩ := hw T hT
  refine ⟨B+D,add_nonneg hB hD,?_⟩
  filter_upwards [h₀,hw,exp_eventually_le_rpow δ (-A) 1 hδ (by norm_num)] with L h₀ hw hsmall
  intro ρ φ hr
  let a := tiltSum w L (tiltArg ρ φ)
  let b := tiltSum unitWeights L (tiltArg ρ φ)
  let m := tiltMain L (tiltArg ρ φ)
  have hb : ‖b-m‖≤B*(L:ℝ)^(-A)*‖m‖ := h₀ ρ φ hr
  have hd : ‖a-b‖≤D*Real.exp (-δ*(L:ℝ))*‖m‖ := hw ρ φ hr
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hD) (norm_nonneg m)
  change ‖a-m‖≤(B+D)*(L:ℝ)^(-A)*‖m‖
  calc
    _ = ‖(a-b)+(b-m)‖ := by congr 1; ring
    _ ≤ ‖a-b‖+‖b-m‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith only [hb,hd,he]

lemma cylinderInput_of_perturbation {w : Weights} (h₀ : CylinderInput unitWeights) (hw : CylinderPerturbation w) :
    CylinderInput w := by
  intro ε hε
  obtain ⟨δ,D,hδ,hD,hw⟩ := hw
  let τ := ε/((D+1)*Real.log 2)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hτ : 0<τ := by dsimp [τ]; positivity
  filter_upwards [h₀ (ε/2) (by positivity),hw,exp_eventually_le_rpow δ 0 τ hδ hτ,
    eventually_gt_atTop (0:ℕ)] with L h₀ hw hsmall hL P v hr
  let m := cylinderMain L P v
  let s : ℝ := ((cylinder L P v).card:ℝ)/(L:ℝ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hm : m=2*s/Real.log 2 := by dsimp [m,s,cylinderMain]; ring
  have hd := hw P v hr
  have hd' : |cylinderCount w L P v - cylinderCount unitWeights L P v|≤(D*τ)*s := by
    rw [Real.rpow_zero,mul_one] at hsmall
    change _ ≤ D*Real.exp (-δ*(L:ℝ))*((cylinder L P v).card:ℝ)/(L:ℝ) at hd
    rw [mul_div_assoc] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hD) hs)
  have hτ' : τ*(D+1)*Real.log 2=ε := by dsimp [τ]; field_simp
  have hτ'' : D*τ≤ε/Real.log 2 := by
    rw [le_div_iff₀ hlog]
    have h := mul_nonneg hτ.le hlog.le
    nlinarith only [h,hτ']
  have hp : (D*τ)*s≤(ε/2)*m := by
    have h := mul_le_mul_of_nonneg_right hτ'' hs
    rw [hm]
    exact h.trans_eq (by ring)
  change |cylinderCount w L P v - m|≤ε*m
  calc
    _ ≤ |cylinderCount w L P v-cylinderCount unitWeights L P v|+
        |cylinderCount unitWeights L P v-m| := abs_sub_le _ _ _
    _ ≤ _ := by
      have hs := h₀ P v hr
      change |cylinderCount unitWeights L P v-m|≤(ε/2)*m at hs
      linarith only [hd',hp,hs]

lemma mersenneExcluded_mono {w : Weights} {a b : ℝ} (hab : a≤b) (hb : MersenneExcluded w b) :
    MersenneExcluded w a := by
  filter_upwards [hb] with L hL p hp hpn hpos
  exact (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)).trans_lt (hL p hp hpn hpos)

lemma budgetEventually_mono {w : Weights} {a b : ℝ} (hab : a≤b) (ha : BudgetEventually w a) :
    BudgetEventually w b := by
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  obtain ⟨p,hp,hpn,hw,hp'⟩ := hn
  have hlog : 0≤Real.logb 2 (n:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn₁)
  exact ⟨p,hp,hpn,hw,hp'.trans (mul_le_mul_of_nonneg_right hab hlog)⟩

lemma mersenne_tendsto : Tendsto (fun L : ℕ => 2^L-1) atTop atTop := by
  refine tendsto_atTop_mono (fun L=>?_ ) tendsto_id
  change L≤2^L-1
  have h : L+1≤(2:ℕ)^L := by
    induction L with
    | zero => simp
    | succ L ih => rw [pow_succ]; omega
  omega

lemma logb_mersenne_le (L : ℕ) (hL : 0<L) : Real.logb 2 ((2^L-1:ℕ):ℝ)≤(L:ℝ) := by
  have hP : 1<(2:ℕ)^L := Nat.one_lt_two_pow hL.ne'
  have hP' : (0:ℝ)<((2^L-1:ℕ):ℝ) := by exact_mod_cast (show 0<(2:ℕ)^L-1 by omega)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hP',Real.rpow_natCast]
  have h : (2:ℕ)^L-1≤2^L := Nat.sub_le _ _
  exact_mod_cast h

lemma not_budgetEventually_of_mersenneExcluded {w : Weights} {c : ℝ} (hc : 0≤c)
    (he : MersenneExcluded w c) : ¬ BudgetEventually w c := by
  intro hb
  have hb' := mersenne_tendsto.eventually hb
  have ht := he.and (hb'.and (eventually_gt_atTop (0:ℕ)))
  obtain ⟨L,hE,hB,hL⟩ := ht.exists
  obtain ⟨p,hp,hpn,hw,hp'⟩ := hB
  change (E4.wt (2^L-1-p):ℝ)≤c*Real.logb 2 ((2^L-1:ℕ):ℝ) at hp'
  exact not_lt_of_ge (hp'.trans (mul_le_mul_of_nonneg_left (logb_mersenne_le L hL) hc)) (hE p hp hpn hw)

lemma cRH_pos : 0<E4.cRH := by linarith [E4.cRH_bounds.1]

lemma positive_between_c_and_cRH {c : ℝ} (hc : c<E4.cRH) :
    ∃ d : ℝ, c≤d ∧ 0<d ∧ d<E4.cRH := by
  refine ⟨max c (E4.cRH/2),le_max_left _ _,?_,max_lt hc (by linarith [cRH_pos])⟩
  exact lt_of_lt_of_le (by linarith [cRH_pos] : 0<E4.cRH/2) (le_max_right _ _)

theorem noBlackBoxBelow_of_barrier (h : WeightedMomentBarrierStatement) : NoBlackBoxBelowStatement := by
  intro h₀ c hc hb
  obtain ⟨d,hcd,hd,hdr⟩ := positive_between_c_and_cRH hc
  obtain ⟨w,hw,he,hp,hs,ht,hC⟩ := h h₀.pointwise h₀.selberg d hdr
  have hi : InputClass w := ⟨hw,hp,hs,tiltInput_of_perturbation h₀.tilts ht,
    cylinderInput_of_perturbation h₀.cylinders hC⟩
  exact not_budgetEventually_of_mersenneExcluded hd.le he (budgetEventually_mono hcd (hb w hi))

theorem sharpness_of_lower_and_upper (hl : NoBlackBoxBelowStatement)
    (hu : ∀ w : Weights, BoundedWeights w → Selberg2Input w → ∀ ε : ℝ, 0<ε → BudgetEventually w (E4.cRH+ε)) :
    SharpnessStatement := by
  intro h₀
  refine ⟨fun ε hε w hw=>hu w hw.bounded hw.selberg ε hε,?_⟩
  intro c hc
  by_contra hn
  have hcl : c<E4.cRH := lt_of_not_ge hn
  let ε := (E4.cRH-c)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have he : c+ε<E4.cRH := by dsimp [ε]; linarith
  exact hl h₀ (c+ε) he (hc ε hε)

end
end Erdos10.WeightedBarrier
