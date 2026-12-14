import E6.SignedFullScale
import E6.SignedPolyCount

/-! # Prefix first moments: full length, with a shortened subbox only for the lower bound -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond
open scoped Classical Topology
noncomputable section

lemma weighted_count_eq (A T : Finset ℕ) (L j : ℕ) :
    (∑ n∈T,count A L j n) =
    (∑ a : Fin j→Fin L, ∑ p∈A, if p+sa a∈T then Real.log (p:ℝ) else 0)/(L:ℝ)^j := by
  unfold count
  rw [← sum_div]
  apply congrArg (fun t : ℝ => t/(L:ℝ)^j)
  rw [Finset.sum_comm (s := T) (t := A),
    Finset.sum_comm (s := (univ : Finset (Fin j→Fin L))) (t := A)]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := T) (t := (univ : Finset (Fin j→Fin L)))]
  exact sum_congr rfl fun a _ => Finset.sum_ite_eq T (p+sa a) (fun _ => Real.log (p:ℝ))

lemma tendsto_thetaOdd_ratio (hp : PrimeNumberInput) :
    Tendsto (fun X : ℝ => thetaOdd X / X) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hp (ε/2) (by positivity),eventually_ge_atTop (1:ℝ)] with X h hX
  have hx : 0<X := by linarith
  rw [Real.dist_eq,show thetaOdd X/X-1=(thetaOdd X-X)/X by field_simp [hx.ne'],abs_div,abs_of_pos hx]
  exact (div_lt_iff₀ hx).2 (h.trans_lt (mul_lt_mul_of_pos_right (by linarith) hx))

lemma tendsto_short_first (w : Layout) (j : ℕ) (hj : j≤10) (hPNT : PrimeNumberInput) :
    Tendsto (fun X : ℝ => (∑ n∈outputTargets w X,count (inputPrimes w X) (bitLength X) j n)/X) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [shifted_pnt w hPNT (ε/2) (by positivity),eventually_bitLength_pos,eventually_ge_atTop (1:ℝ)]
    with X hP hL hX
  have hx : 0<X := by linarith
  let L := bitLength X
  let F : Finset (Fin j→Fin L) := univ
  have hB : (F.card:ℝ)=(L:ℝ)^j := by simp [F,Fintype.card_fun]
  have hℓ : 0<(L:ℝ)^j := pow_pos (by exact_mod_cast hL) _
  have hmem (a : Fin j→Fin L) : sa a≤10*2^L := (sa_le a).trans (Nat.mul_le_mul_right _ hj)
  have hm (a : Fin j→Fin L) := shiftedMass_eq (w := w) (hP _ (hmem a)).1 (hmem a) (sa_even a)
  have hE (a : Fin j→Fin L) : |shiftedMass w X (sa a)-X|≤(ε/2)*X := (hP _ (hmem a)).2
  rw [count_first_eq]
  simp_rw [hm]
  have hs : (∑ a∈F,X)=X*(L:ℝ)^j := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]
  have hs' : (∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j-X =
      (∑ a∈F,(shiftedMass w X (sa a)-X))/(L:ℝ)^j := by
    rw [sum_sub_distrib,hs,sub_div,mul_div_cancel_right₀ _ hℓ.ne']
  have habs : |(∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j-X|≤(ε/2)*X := by
    rw [hs',abs_div,abs_of_pos hℓ]
    apply (div_le_iff₀ hℓ).2
    calc
      _ ≤ ∑ a∈F, |shiftedMass w X (sa a)-X| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _∈F,(ε/2)*X := sum_le_sum (fun a _ => hE a)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]
  rw [Real.dist_eq]
  have hh : ((∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j)/X-1=
      ((∑ a∈F,shiftedMass w X (sa a))/(L:ℝ)^j-X)/X := by field_simp [hx.ne']
  rw [hh,abs_div,abs_of_pos hx]
  exact (div_lt_iff₀ hx).2 (habs.trans_lt (mul_lt_mul_of_pos_right (by linarith) hx))

lemma eventually_PP_odd_prime (ε₀ : ℝ) (hε₀ : ε₀<1) :
    ∀ᶠ X : ℝ in atTop, ∀ p∈PP ε₀ X, p.Prime ∧ Odd p := by
  have h := (tendsto_rpow_atTop (show 0<(1-ε₀:ℝ) by linarith)).eventually_ge_atTop 2
  filter_upwards [h] with X h p hp
  obtain ⟨hP,hc⟩ := (mem_filter.mp hp).2
  have h₂ : p≠2 := by intro he; subst p; norm_num at hc; linarith
  exact ⟨hP, hP.odd_of_ne_two h₂⟩

lemma tendsto_cutoff_prime_mass (ε₀ : ℝ) (he : 0<ε₀) (he' : ε₀<1) (hPNT : PrimeNumberInput) :
    Tendsto (fun X : ℝ => thetaOdd (X^(1-ε₀:ℝ))/X) atTop (nhds 0) := by
  have hv : Tendsto (fun X : ℝ=>X^(1-ε₀:ℝ)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have hsmall := tendsto_rpow_neg_atTop he
  have h' := (((tendsto_thetaOdd_ratio hPNT).comp hv).mul hsmall)
  simp only [one_mul] at h'
  apply h'.congr' _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hx : 0<X := by linarith
  have hy : 0<X^(1-ε₀:ℝ) := Real.rpow_pos_of_pos hx _
  change thetaOdd (X^(1-ε₀:ℝ))/X^(1-ε₀:ℝ)*X^(-ε₀)=_
  rw [show X^(-ε₀) = X^(1-ε₀:ℝ)/X by
    calc X^(-ε₀) = X^(1-ε₀-1:ℝ) := congrArg (fun r : ℝ => X^r) (by ring)
      _ = _ := by rw [Real.rpow_sub hx,Real.rpow_one]]
  field_simp [hy.ne']

lemma PP_shift_filter {ε₀ X : ℝ} {s : ℕ} (hX : (s:ℝ)≤X) (h₀ : 0≤X^(1-ε₀:ℝ))
    (he : Even s) (hP : ∀ p∈PP ε₀ X, p.Prime ∧ Odd p) :
    (PP ε₀ X).filter (fun p=>p+s∈oddUpTo X)=oddPrimePrefix (X-s) \ oddPrimePrefix (X^(1-ε₀:ℝ)) := by
  have hx : 0≤X := (Nat.cast_nonneg _).trans hX
  ext p
  rw [mem_filter,Finset.mem_sdiff,mem_oddPrimePrefix (by linarith : 0≤X-(s:ℝ)),mem_oddPrimePrefix h₀]
  constructor
  · rintro ⟨hPp,hps⟩
    have hp := hP p hPp
    have ⟨_,hc⟩ := (mem_filter.mp hPp).2
    have hupper := (mem_Icc.mp (mem_filter.mp hps).1).2
    have hupper' := (Nat.le_floor_iff hx).mp hupper
    rw [Nat.cast_add] at hupper'
    exact ⟨⟨hp.1,hp.2,by linarith⟩,fun hh=>not_le_of_gt hc hh.2.2⟩
  · rintro ⟨⟨hp,ho,hx'⟩,hn⟩
    have hc : X^(1-ε₀:ℝ)<p := lt_of_not_ge (fun h=>hn ⟨hp,ho,h⟩)
    have hy : (p:ℝ)+(s:ℝ)≤X := by linarith
    have hz : (p:ℝ)≤X := by linarith [Nat.cast_nonneg (α := ℝ) s]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_floor_iff hx).2 hz⟩,hp,hc⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hp.pos; omega,(Nat.le_floor_iff hx).2 (by exact_mod_cast hy)⟩,
        ho.add_even he⟩⟩

lemma PP_shift_mass {ε₀ X : ℝ} {s : ℕ} (hx : (s:ℝ)≤X) (hcut : 0≤X^(1-ε₀:ℝ))
    (he : Even s) (hP : ∀ p∈PP ε₀ X, p.Prime ∧ Odd p) :
    thetaOdd (X-s)-thetaOdd (X^(1-ε₀:ℝ))≤
      ∑ p∈PP ε₀ X, if p+s∈oddUpTo X then Real.log (p:ℝ) else 0 := by
  rw [← sum_filter,PP_shift_filter hx hcut he hP]
  unfold thetaOdd
  have h := sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ))
    (Finset.inter_subset_left (s₁ := oddPrimePrefix (X-s)) (s₂ := oddPrimePrefix (X^(1-ε₀:ℝ))))
  have ht : oddPrimePrefix (X-s) \ (oddPrimePrefix (X-s) ∩ oddPrimePrefix (X^(1-ε₀:ℝ))) =
      oddPrimePrefix (X-s) \ oddPrimePrefix (X^(1-ε₀:ℝ)) := by ext p; simp
  rw [ht] at h
  let U := oddPrimePrefix (X-s)
  let V := oddPrimePrefix (X^(1-ε₀:ℝ))
  have hV : U∩V⊆V := Finset.inter_subset_right
  have h' := sum_le_sum_of_subset_of_nonneg hV
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast ((mem_oddPrimePrefix hcut).mp hp).1.pos : (1:ℝ)≤p))
  linarith only [h,h']

lemma PP_shift_mass_upper {ε₀ X : ℝ} (hX : 0≤X) (hP : ∀ p∈PP ε₀ X, p.Prime ∧ Odd p) (s : ℕ) :
    (∑ p∈PP ε₀ X, if p+s∈oddUpTo X then Real.log (p:ℝ) else 0)≤thetaOdd X := by
  rw [← sum_filter]
  unfold thetaOdd
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpp := (mem_filter.mp hp).1
    have hf := (mem_Icc.mp (mem_filter.mp hpp).1).2
    exact (mem_oddPrimePrefix hX).2 ⟨(hP _ hpp).1,(hP _ hpp).2,(Nat.le_floor_iff hX).mp hf⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast ((mem_oddPrimePrefix hX).mp hp).1.pos : (1:ℝ)≤p)

def liftTuples {m n : ℕ} (h : m≤n) (j : ℕ) : (Fin j→Fin m) ↪ (Fin j→Fin n) where
  toFun a i := Fin.castLE h (a i)
  inj' := fun a b e => funext (fun i => Fin.ext (congrArg (fun c : Fin j→Fin n => (c i:ℕ)) e))

lemma sa_liftTuples {m n : ℕ} (h : m≤n) (j : ℕ) (a : Fin j→Fin m) : sa (liftTuples h j a)=sa a := rfl

theorem tendsto_uncond_prefix_first (j : ℕ) (hj : j≤10) (ε₀ : ℝ) (hε₀ : 0<ε₀) (hε₁ : ε₀<1)
    (hP : PrimeNumberInput) :
    Tendsto (fun X : ℝ => (∑ n∈outputTargets .prefix X,count (PP ε₀ X) (LL X) j n)/X) atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    let η := (1-b)/4
    have hη : 0<η := by dsimp [η]; positivity
    have ht := (bitLength_div_LL.pow j).mul (tendsto_const_nhds (x := 1-2*η))
    simp only [one_pow,one_mul] at ht
    have hlow := (tendsto_order.1 ht).1 b (by dsimp [η]; linarith)
    have hcut := (tendsto_order.1 (tendsto_cutoff_prime_mass ε₀ hε₀ hε₁ hP)).2 η hη
    filter_upwards [hlow,hcut,shifted_pnt .prefix hP η hη,eventually_PP_odd_prime ε₀ hε₁,
      full_length_pos,eventually_ge_atTop (1:ℝ)] with X hlow hcut hshift hodd hL hX
    have hx : 0<X := by linarith
    have hcut' := (div_lt_iff₀ hx).mp hcut
    let m := bitLength X
    let n := LL X
    let E := liftTuples (bitLength_le_LL X) j
    let f (a : Fin j→Fin n) : ℝ := ∑ p∈PP ε₀ X, if p+sa a∈oddUpTo X then Real.log (p:ℝ) else 0
    have hF : ((m:ℝ)/(n:ℝ))^j*(1-2*η)*((n:ℝ)^j*X) ≤ ∑ a : Fin j→Fin n,f a := by
      have hf (a : Fin j→Fin m) : (1-2*η)*X≤f (E a) := by
        have hm : sa a≤10*2^m := (sa_le a).trans (Nat.mul_le_mul_right _ hj)
        have h := hshift (sa a) hm
        have h₁ := (abs_le.mp h.2).1
        change -_≤thetaOdd (X-(sa a:ℝ))-X at h₁
        have h₂ := PP_shift_mass (ε₀ := ε₀) h.1 (Real.rpow_nonneg hx.le _) (sa_even a) hodd
        change _≤∑ p∈PP ε₀ X, if p+sa a∈oddUpTo X then Real.log (p:ℝ) else 0 at h₂
        dsimp [f,E]
        rw [sa_liftTuples]
        linarith only [h₁,h₂,hcut']
      have hn : (n:ℝ)≠0 := by exact_mod_cast hL.ne'
      calc
        _ = (m:ℝ)^j*((1-2*η)*X) := by rw [div_pow]; field_simp [hn] <;> ring
        _ = ∑ _ : Fin j→Fin m, (1-2*η)*X := by simp [Fintype.card_fun,nsmul_eq_mul]
        _ ≤ ∑ a : Fin j→Fin m,f (E a) := sum_le_sum (fun a _=>hf a)
        _ = ∑ a∈univ.map E,f a := (sum_map _ _ _).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sum_nonneg fun p hp => by
          split_ifs
          · exact Real.log_nonneg (by exact_mod_cast (hodd p hp).1.pos : (1:ℝ)≤p)
          · exact le_rfl)
    rw [weighted_count_eq,div_div]
    have hn' : 0<(n:ℝ)^j*X := by
      have hn : (0:ℝ)<n := by exact_mod_cast hL
      exact mul_pos (pow_pos hn _) hx
    apply (lt_div_iff₀ hn').2
    exact (mul_lt_mul_of_pos_right hlow hn').trans_le hF
  · intro b hb
    have hu := (tendsto_order.1 (tendsto_thetaOdd_ratio hP)).2 b hb
    filter_upwards [hu,eventually_PP_odd_prime ε₀ hε₁,full_length_pos,eventually_ge_atTop (1:ℝ)] with X hu hodd hL hX
    have hx : 0<X := by linarith
    have hn : (0:ℝ)<(LL X:ℝ)^j := pow_pos (by exact_mod_cast hL) _
    rw [weighted_count_eq]
    apply lt_of_le_of_lt _ hu
    apply div_le_div_of_nonneg_right _ hx.le
    apply (div_le_iff₀ hn).2
    calc
      _ ≤ ∑ _ : Fin j→Fin (LL X),thetaOdd X := sum_le_sum (fun a _=>PP_shift_mass_upper hx.le hodd (sa a))
      _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul,mul_comm]

end
end Erdos10.Explicit.Signed
