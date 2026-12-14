import E5.WeightedMomentBarrierLongEnergy

/-! # Weight-robust block argument at a fixed integer

This is the block packing behind `E4.core`, with the von Mangoldt sum replaced by
nonnegative mass on actual primes. A block with no supported low-weight remainder
has mass at most `2 log n` times the number of exceptional remainders.
-/

namespace Erdos10.WeightedBarrier
open Real Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

def blockPrimes (n y s : ℕ) : Finset ℕ := ((Ioc (n-y*(s+1)) (n-y*s)).filter Nat.Prime)

lemma block_sub (n y s p : ℕ) (hfit : y*(s+1)≤n) (hp : p∈blockPrimes n y s) :
    n-p=y*s+(n-y*s-p) ∧ n-y*s-p<y := by
  simp only [blockPrimes,mem_filter,mem_Ioc] at hp
  have e : y*(s+1)=y*s+y := by ring
  rw [e] at hfit hp
  omega

lemma mass_le_of_window_subset {w : Weights} (hw : BoundedWeights w) {a b x y : ℝ}
    (ha : a≤x) (hb : y≤b) (hy : 0≤y) : mass w x y ≤ mass w a b := by
  rw [mass_eq_sum,mass_eq_sum]
  have hB : 0≤b := hy.trans hb
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have ⟨hP,hx,hy⟩ := (mem_windowPrimes hy).mp hp
    exact (mem_windowPrimes hB).mpr ⟨hP,ha.trans_lt hx,hy.trans hb⟩
  · intro p hp _
    exact mul_nonneg (hw p ((mem_windowPrimes hB).mp hp).1).1 (Real.log_natCast_nonneg p)

lemma block_mass_le_of_no_witness {w : Weights} (hw : BoundedWeights w) (n l s T : ℕ) (hfit : 2^l*(s+1)≤n)
    (hn : 1≤n)
    (hnone : ∀ p∈blockPrimes n (2^l) s,0<w p → T<E4.wt (n-2^l*s-p)) :
    mass w ((n:ℝ)-(2:ℝ)^l*((s:ℝ)+1)) ((n:ℝ)-(2:ℝ)^l*s) ≤
      2*((((range (2^l)).filter (fun r=>T<E4.wt r)).card:ℕ):ℝ)*Real.log n := by
  let Q := blockPrimes n (2^l) s
  let S := Q.filter (fun p=>0<w p)
  let R := (range (2^l)).filter (fun r=>T<E4.wt r)
  have hfit' : 2^l*s≤n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hfit
  have ha : (((n-2^l*(s+1):ℕ):ℝ))=(n:ℝ)-(2:ℝ)^l*((s:ℝ)+1) := by rw [Nat.cast_sub hfit]; push_cast; ring
  have hb : (((n-2^l*s:ℕ):ℝ))=(n:ℝ)-(2:ℝ)^l*s := by rw [Nat.cast_sub hfit']; push_cast; ring
  have hQ : windowPrimes (((n-2^l*(s+1):ℕ):ℝ)) (((n-2^l*s:ℕ):ℝ))=Q := by
    ext p
    simp only [Q, mem_windowPrimes (Nat.cast_nonneg _),blockPrimes,mem_filter,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    tauto
  have hS : (∑ p∈S,w p*Real.log (p:ℝ))=(∑ p∈Q,w p*Real.log (p:ℝ)) := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hP := (mem_filter.mp hp).2
    have h₀ : w p=0 := le_antisymm (le_of_not_gt (fun h=>hn (mem_filter.mpr ⟨hp,h⟩))) (hw p hP).1
    simp [h₀]
  have hR : S.card≤R.card := by
    apply card_le_card_of_injOn (fun p=>n-2^l*s-p)
    · intro p hp
      change p∈S at hp
      obtain ⟨hp,hpos⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (block_sub n (2^l) s p hfit hp).2,hnone p hp hpos⟩
    · intro p hp q hq he
      change p∈S at hp
      change q∈S at hq
      have hp' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hq' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      change n-2^l*s-p=n-2^l*s-q at he
      omega
  rw [← ha,← hb,mass_eq_sum,hQ,← hS]
  calc
    _ ≤ ∑ _∈S,2*Real.log (n:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,hP⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hpN : (p:ℝ)≤n := by exact_mod_cast (mem_Ioc.mp hI).2.trans (Nat.sub_le _ _)
      exact mul_le_mul (hw p hP).2 (Real.log_le_log (by exact_mod_cast hP.pos) hpN)
        (Real.log_natCast_nonneg p) (by norm_num)
    _ = (S.card:ℝ)*(2*Real.log (n:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hR' : (S.card:ℝ)≤R.card := by exact_mod_cast hR
      have h := mul_le_mul_of_nonneg_right hR' (show 0≤2*Real.log (n:ℝ) by positivity)
      dsimp [R] at h
      nlinarith only [h]

lemma card_le_of_mass_selberg {ι : Type*} {w : Weights} {C X h : ℝ} (hX : 0≤X) (hh : 0<h)
    (hsel : (∫ x in Set.Icc X (2*X),(mass w x (x+h)-h)^2)≤C*h*X*(Real.log X)^2)
    (S : Finset ι) (a : ι→ℝ)
    (hsub : ∀ i∈S,Set.Icc (a i) (a i+h)⊆Set.Icc X (2*X))
    (hd : (↑S:Set ι).PairwiseDisjoint (fun i=>Set.Icc (a i) (a i+h)))
    (hlight : ∀ i∈S,∀ x∈Set.Icc (a i) (a i+h),mass w x (x+h)≤h/2) :
    (S.card:ℝ)*h*(h/2)^2≤C*h*X*(Real.log X)^2 := by
  let f (x : ℝ) := (mass w x (x+h)-h)^2
  let A (i : ι) := Set.Icc (a i) (a i+h)
  let U := Set.Icc X (2*X)
  have hf : IntegrableOn f U := integrable_mass_error_sq w (by linarith)
  have hf' (i : ι) (hi : i∈S) : IntegrableOn f (A i) := hf.mono_set (hsub i hi)
  have hwin (i : ι) (hi : i∈S) : h*(h/2)^2≤∫ x in A i,f x := by
    have hc : ∫ _ in A i,(h/2)^2 = h*(h/2)^2 := by
      rw [setIntegral_const,show volume.real (A i)=h by
        dsimp [A]; rw [volume_real_Icc_of_le (by linarith)]; ring,smul_eq_mul]
    rw [← hc]
    apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hf' i hi) measurableSet_Icc
    intro x hx
    have h₀ : h/2≤h-mass w x (x+h) := by linarith [hlight i hi x hx]
    have h₁ := pow_le_pow_left₀ (show 0≤h/2 by positivity) h₀ 2
    dsimp [f]
    nlinarith only [h₁]
  have hsum : (S.card:ℝ)*(h*(h/2)^2)≤∑ i∈S,∫ x in A i,f x := by
    have hs := sum_le_sum hwin
    rwa [sum_const,nsmul_eq_mul] at hs
  have hInt : (∑ i∈S,∫ x in A i,f x)≤∫ x in U,f x := by
    rw [← integral_biUnion_finset S (fun i _=>measurableSet_Icc) hd hf']
    exact setIntegral_mono_set hf (Eventually.of_forall (fun _=>sq_nonneg _))
      (Eventually.of_forall (Set.iUnion₂_subset hsub))
  calc
    _ = (S.card:ℝ)*(h*(h/2)^2) := by ring
    _ ≤ _ := hsum
    _ ≤ _ := hInt
    _ ≤ _ := hsel

/-- Weighted version of the fixed-`n` block deduction. -/
lemma weighted_block_core {w : Weights} (hw : BoundedWeights w) (C : ℝ) (n l L' k₀ T : ℕ)
    (hn : 1≤n) (hl : 1≤l) (hfit : 2^l*2^L'*8≤n)
    (hsel : (∫ x in Set.Icc ((n:ℝ)/2) (2*((n:ℝ)/2)),
      (mass w x (x+(2:ℝ)^l/2)-(2:ℝ)^l/2)^2)≤C*((2:ℝ)^l/2)*((n:ℝ)/2)*(Real.log ((n:ℝ)/2))^2)
    (htail : (((range (2^l)).filter (fun r=>T<E4.wt r)).card:ℝ)*Real.log n ≤ (2:ℝ)^l/8)
    (hcount : C*((2:ℝ)^l/2)*((n:ℝ)/2)*(Real.log ((n:ℝ)/2))^2 <
      (L'.choose k₀:ℝ)*((2:ℝ)^l/2)*((2:ℝ)^l/2/2)^2) :
    ∃ p : ℕ,p.Prime ∧ (7*n:ℝ)/8<p ∧ p≤n ∧ 0<w p ∧ E4.wt (n-p)≤k₀+T := by
  let y : ℕ := 2^l
  let H : ℝ := (2:ℝ)^l/2
  let S := (range (2^L')).filter (fun s=>E4.wt s=k₀)
  let a (s : ℕ) := (n:ℝ)-(2:ℝ)^l*((s:ℝ)+1)
  have hS : S.card=L'.choose k₀ := E4.card_wt_eq L' k₀
  have hH : 0<H := by dsimp [H]; positivity
  have hfit' (s : ℕ) (hs : s∈S) : y*(s+1)*8≤n := by
    exact (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left y (mem_range.mp (mem_filter.mp hs).1))).trans hfit
  have hfit'' (s : ℕ) (hs : s∈S) : y*(s+1)≤n :=
    (Nat.le_mul_of_pos_right _ (by decide)).trans (hfit' s hs)
  have hfitR (s : ℕ) (hs : s∈S) : (2:ℝ)^l*((s:ℝ)+1)*8≤n := by exact_mod_cast hfit' s hs
  by_cases hg : ∃ s∈S,∃ p∈blockPrimes n y s,0<w p ∧ E4.wt (n-y*s-p)≤T
  · obtain ⟨s,hs,p,hp,hpos,hr⟩ := hg
    obtain ⟨hsub,hy⟩ := block_sub n y s p (hfit'' s hs) hp
    change n-p=2^l*s+(n-y*s-p) at hsub
    have hw₀ := (mem_filter.mp hs).2
    have hp' := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hp'.1
    have hlow : a s<(p:ℝ) := by
      have hh : ((n-y*(s+1):ℕ):ℝ)<(p:ℝ) := by exact_mod_cast hlo
      rw [Nat.cast_sub (hfit'' s hs)] at hh
      simpa [a,y,Nat.cast_pow,Nat.cast_add] using hh
    refine ⟨p,hp'.2,by dsimp [a] at hlow; linarith [hfitR s hs],hhi.trans (Nat.sub_le _ _),hpos,?_⟩
    rw [hsub,E4.wt_two_pow_mul_add l s _ hy,hw₀]
    exact Nat.add_le_add_left hr _
  · exfalso
    have hs' : ∀ s∈S, Set.Icc (a s) (a s+H)⊆Set.Icc ((n:ℝ)/2) (2*((n:ℝ)/2)) := by
      intro s hs x hx
      have h := hfitR s hs
      have hs₀ : 0 ≤ (s:ℝ) := by positivity
      have hpow : 0 ≤ (2:ℝ)^l := by positivity
      change a s≤x ∧ x≤a s+H at hx
      dsimp [a,H] at hx
      exact ⟨by linarith only [hx.1,h],by nlinarith only [hx.2,hpow,mul_nonneg hs₀ hpow]⟩
    have hd : (↑S:Set ℕ).PairwiseDisjoint (fun s=>Set.Icc (a s) (a s+H)) := by
      intro s _ t _ hst
      change Disjoint (Set.Icc (a s) (a s+H)) (Set.Icc (a t) (a t+H))
      apply Set.disjoint_left.mpr
      intro x hx ht
      change a s≤x ∧ x≤a s+H at hx
      change a t≤x ∧ x≤a t+H at ht
      dsimp [a,H] at hx ht
      have hp : 0<(2:ℝ)^l := by positivity
      rcases lt_or_gt_of_ne hst with h|h
      · have he : (s:ℝ)+1≤t := by exact_mod_cast h
        have he' := mul_le_mul_of_nonneg_left he hp.le
        linarith only [hx.1,ht.2,he',hp]
      · have he : (t:ℝ)+1 ≤ (s:ℝ) := by exact_mod_cast h
        have he' := mul_le_mul_of_nonneg_left he hp.le
        linarith only [ht.1,hx.2,he',hp]
    have hlight : ∀ s∈S,∀ x∈Set.Icc (a s) (a s+H), mass w x (x+H)≤H/2 := by
      intro s hs x hx
      have hx₀ : 0≤x := (by positivity : 0≤(n:ℝ)/2).trans (hs' s hs hx).1
      have hsmall : x+H≤(n:ℝ)-(2:ℝ)^l*s := by
        have h := hx.2
        change x≤a s+H at h
        dsimp [a,H] at h ⊢
        linarith
      have h₁ := mass_le_of_window_subset hw hx.1 hsmall (show 0≤x+H by linarith)
      have h₂ := block_mass_le_of_no_witness hw n l s T (hfit'' s hs) hn (fun p hp hpos=>
        lt_of_not_ge (fun hr=>hg ⟨s,hs,p,hp,hpos,hr⟩))
      change mass w (a s) ((n:ℝ)-(2:ℝ)^l*s) ≤ _ at h₂
      have he := h₁.trans h₂
      dsimp [H] at *
      linarith only [he,htail]
    have hbad := card_le_of_mass_selberg (w:=w) (C:=C) (X:=(n:ℝ)/2) (h:=H) (by positivity) hH hsel S a hs' hd hlight
    exact (not_lt_of_ge (by simpa only [hS,H] using hbad)) hcount

end
end Erdos10.WeightedBarrier
