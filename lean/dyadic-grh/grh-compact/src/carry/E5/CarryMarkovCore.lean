import E5.CarryMarkovPrime
import E5.CarryMarkovWindow
import E5.CarryCore

/-! # Weighted extraction of a prime from finite-word collision and tail bounds -/

namespace E5.Carry.Markov

open Finset Filter Real
open scoped Topology

private lemma markov_scaled_errors_le {ρ e η α C A B κ : ℝ}
    (hρ : 0<ρ) (hρ₃ : ρ≤1/3) (he : 0≤e) (he' : e≤Real.log 2)
    (hδ : 0<Real.log 2/2-ρ*(2*Real.log 2-e)) (hη : 0<η)
    (hα : Real.binEntropy α<Real.log 2) (hC : 0≤C) (hA : 0≤A) (hB : 0≤B) (hκ : 0<κ) :
    ∀ᶠ L : ℕ in atTop, ∀ r n : ℕ, ρ*(L:ℝ)-1≤r → (r:ℝ)≤ρ*L → 2^L≤n → n<2^(L+1) →
      C*Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*(A*Real.exp (-e*(r:ℝ))) < (2:ℝ)^(L-2*r)/64 ∧
      (2:ℝ)^(L-2*r)*Real.log (n:ℝ)*(B*Real.exp (-κ*(r:ℝ))) < (2:ℝ)^(L-2*r)/64 ∧
      Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) < (2:ℝ)^(L-2*r)/64 := by
  filter_upwards [scaled_errors_le hρ hρ₃ he he' hδ hη hα (mul_nonneg hC hA) (by norm_num : 0<(1:ℝ)),
    eventually_ge_atTop (8:ℕ), polynomial_exp_eventually (mul_pos hκ hρ) 1
      (2*B*Real.exp κ) (by norm_num : (0:ℝ)<1/64)] with L hOld hL hmid
  intro r n hrL hrU hn₁ hn₂
  obtain ⟨hPrime,_,hHigh⟩ := hOld r n hrL hrU hn₁ hn₂
  have hr₃ : (r:ℝ)≤(1/3:ℝ)*L := hrU.trans (mul_le_mul_of_nonneg_right hρ₃ (by positivity))
  obtain ⟨_,_,_,_,hlog⟩ := dyadic_window_scales hL hn₁ hn₂ hr₃
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from (show 0<(2:ℕ)^L by positivity).trans_le hn₁)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hn0))
  have hlogn : Real.log (n:ℝ) ≤ 2*(L:ℝ) := (Real.log_le_log hn0 (by linarith)).trans hlog
  have hTail : Real.log (n:ℝ)*(B*Real.exp (-κ*(r:ℝ))) < (1:ℝ)/64 := by
    have he : Real.exp (-κ*(r:ℝ)) ≤ Real.exp κ * Real.exp (-(κ*ρ)*(L:ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hrL hκ.le]
    calc
      _ ≤ 2*(L:ℝ)*(B*(Real.exp κ*Real.exp (-(κ*ρ)*(L:ℝ)))) := by
        exact mul_le_mul hlogn (mul_le_mul_of_nonneg_left he hB) (by positivity) (by positivity)
      _ = (2*B*Real.exp κ)*(L:ℝ)^1*Real.exp (-(κ*ρ)*(L:ℝ)) := by ring
      _ < _ := hmid
  refine ⟨?_,?_,hHigh⟩
  · refine lt_of_le_of_lt ?_ hPrime
    rw [one_mul,div_div_eq_mul_div,div_eq_mul_inv,← Real.exp_neg,show -(e*(r:ℝ)) = -e*(r:ℝ) by ring]
    calc
      _ = (C*A*Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*Real.exp (-e*(r:ℝ)))*1 := by ring
      _ ≤ (C*A*Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*Real.exp (-e*(r:ℝ)))*((r:ℝ)+1) := by
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
      _ = _ := by ring
  · simpa only [mul_assoc,mul_one_div] using
      mul_lt_mul_of_pos_left hTail (show (0:ℝ)<(2:ℝ)^(L-2*r) by positivity)

/-- The entire prime-extraction argument uses only the input collision exponent and the
probability of a bad middle word. It is independent of the source that proves these. -/
theorem carryBound_of_wordLaw {e v ρ η c : ℝ} (hP : DyadicPrimeCharInterval)
    (hLaw : SourceLaw E4.wt e v η) (he : 0≤e) (he' : e≤Real.log 2)
    (hρ : 0<ρ) (hρ₃ : ρ≤1/3) (hη : 0<η) (hη₂ : η<1/2) (hc : 0<c)
    (hEntropy : ρ*(2*Real.log 2-e)<Real.log 2/2)
    (hCost : 1/2+η+(v+η-2*(1/2+η))*ρ<c) : CarryBound c := by
  obtain ⟨C,hC,hprime⟩ := weighted_prime_mass_lower hP
  obtain ⟨A,B,κ,hA,hB,hκ,hLaw⟩ := hLaw
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hLaw
  let α : ℝ := 1/2+η
  let coef := v+η-2*α
  let b := α+coef*ρ
  have hbc : b<c := hCost
  have hα₁ : 1/2≤α := by dsimp [α]; linarith
  have hα₂ : α<1 := by dsimp [α]; linarith
  have hαh : Real.binEntropy α<Real.log 2 := Real.binEntropy_lt_log_two.2 (by dsimp [α]; linarith)
  have hErrors := markov_scaled_errors_le hρ hρ₃ he he' (sub_pos.mpr hEntropy) hη hαh hC hA hB hκ
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hErrors
  let J := max L₀ (max 8 ⌈(2+|coef|)/(c-b)+((R₀:ℝ)+2)/ρ⌉₊)
  have hOdd (n : ℕ) (hn : Odd n) (hnJ : 2^J≤n) :
      ∃ p ∈ Ioc (windowLo n) n, p.Prime ∧ (E4.wt (n-p):ℝ)+1 ≤ c*Real.logb 2 (n:ℝ) := by
    let L := Nat.log 2 n
    let r := ⌊ρ*(L:ℝ)⌋₊
    have hn₀ : 0<n := (show 0<(2^J:ℕ) by positivity).trans_le hnJ
    have hLn : J≤L := (Nat.le_log_iff_pow_le Nat.one_lt_two hn₀.ne').2 hnJ
    have hn₁ : 2^L≤n := pow_two_nat_log_le hn₀
    have hn₂ : n<2^(L+1) := nat_lt_next_log_pow n
    obtain ⟨hrL,hrU⟩ := floor_block_bounds hρ.le L
    have hrL' : ρ*(L:ℝ)-1 ≤ r := hrL
    have hrU' : (r:ℝ) ≤ ρ*(L:ℝ) := hrU
    have hr₃ : (r:ℝ)≤(1/3:ℝ)*L := hrU'.trans (mul_le_mul_of_nonneg_right hρ₃ (by positivity))
    have hL8 : 8≤L := (le_max_left 8 _).trans ((le_max_right _ _).trans hLn)
    obtain ⟨hL,hq,hspan,_,_⟩ := dyadic_window_scales hL8 hn₁ hn₂ hr₃
    have hLlarge : (2+|coef|)/(c-b)+((R₀:ℝ)+2)/ρ ≤ (L:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 8 _).trans ((le_max_right _ _).trans hLn))
    have hcb : 0<c-b := sub_pos.mpr hbc
    have hLcost : (2+|coef|)/(c-b) ≤ (L:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) hLlarge
    have hLρ : ((R₀:ℝ)+2)/ρ ≤ (L:ℝ) := le_trans (le_add_of_nonneg_left (by positivity)) hLlarge
    have hLρ' := (div_le_iff₀ hρ).1 hLρ
    have hr : 0<r := by exact_mod_cast (show 0<(r:ℝ) by linarith only [hrL',hLρ',Nat.cast_nonneg (α := ℝ) R₀])
    have hr₀ : R₀≤r := by exact_mod_cast (show (R₀:ℝ)≤r by linarith only [hrL',hLρ'])
    obtain ⟨μ,hEc,hTail⟩ := hR₀ r hr₀
    obtain ⟨hErr,hmid,hhigh⟩ := hL₀ L ((le_max_left _ _).trans hLn) r n hrL' hrU' hn₁ hn₂
    let S := (2:ℝ)^(L-2*r)
    have hS : 0<S := by dsimp [S]; positivity
    have hErr' : C*Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*collision μ<S/64 :=
      (mul_le_mul_of_nonneg_left hEc (by positivity)).trans_lt hErr
    have hv2 : 0<((modulus r).totient:ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < modulus r by positivity)
    have hQ : 0<(modulus r:ℝ) := by positivity
    have hφQ : ((modulus r).totient:ℝ) ≤ (modulus r:ℝ) := by exact_mod_cast Nat.totient_le (modulus r)
    have hmain : S/16 ≤ ((n-windowLo n:ℕ):ℝ)/(modulus r).totient := by
      have he : ((2:ℝ)^L/16)/(modulus r:ℝ) = S/16 := by
        have hq' : (modulus r:ℝ)=(2:ℝ)^(2*r) := by simp [modulus]
        have hh : 2*r+(L-2*r)=L := Nat.add_sub_of_le hL
        rw [hq',← hh,pow_add]
        change (((2:ℝ)^(2*r)*S)/16)/(2:ℝ)^(2*r)=S/16
        have hd : (2:ℝ)^(2*r)≠0 := by positivity
        field_simp [hd] <;> ring
      calc
        _ = ((2:ℝ)^L/16)/(modulus r:ℝ) := he.symm
        _ ≤ ((n-windowLo n:ℕ):ℝ)/(modulus r:ℝ) := div_le_div_of_nonneg_right hspan hQ.le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hv2 hφQ
    have hPr := hprime n r (windowLo n) n hn hr hq (by simp only [windowLo]; omega) μ
    let bad (t : ℕ) : ℝ := if (v+η)*(r:ℝ)<(E4.wt t:ℝ) then 1 else 0
    have hm' : S*Real.log (n:ℝ)*pairAvg μ bad < S/64 :=
      (mul_le_mul_of_nonneg_left hTail
        (mul_nonneg hS.le (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn₀)))).trans_lt hmid
    have hgap : S*Real.log (n:ℝ)*pairAvg μ bad +
        Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) <
        pairAvg μ (primeMass n r (windowLo n) n) := by
      change Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) < S/64 at hhigh
      linarith only [hm',hhigh,hmain,hErr',hPr,hS]
    obtain ⟨p,hp,hpp,hw⟩ := exists_light_prime_of_law hn₂ hL (Nat.succ_le_of_lt hn₀) μ hα₁ hα₂ hgap
    have hgen : (v+η)*(r:ℝ)+α*(L-2*r:ℕ) ≤ b*L+|coef| := by
      rw [Nat.cast_sub hL,Nat.cast_mul,Nat.cast_ofNat]
      have hrel : |((r:ℝ)-ρ*L)|≤1 := abs_le.mpr ⟨by linarith only [hrL'],by linarith only [hrU']⟩
      have hmul : coef*((r:ℝ)-ρ*L) ≤ |coef| := calc
        _ ≤ |coef*((r:ℝ)-ρ*L)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hrel (abs_nonneg coef)
      dsimp only [b,coef] at hmul ⊢
      nlinarith only [hmul]
    have hcL := (div_le_iff₀ hcb).1 hLcost
    refine ⟨p,hp,hpp,?_⟩
    exact (show (E4.wt (n-p):ℝ)+1 ≤ c*(L:ℝ) by nlinarith only [hw,hgen,hcL]).trans
      (mul_le_mul_of_nonneg_left (binary_length_lower hn₀) hc.le)
  refine ⟨2^J+32,fun n hn => ?_⟩
  by_cases ho : Odd n
  · obtain ⟨p,hp,hpp,hw⟩ := hOdd n ho (by omega)
    obtain ⟨hla,hpa⟩ := mem_Ioc.mp hp
    change 15*n/16<p at hla
    exact ⟨p,hpp,by omega,hpa,by linarith⟩
  · have hn₃₂ : 32≤n := (Nat.le_add_left 32 (2^J)).trans hn
    have hmod : ¬ n%2=1 := fun h => ho (Nat.odd_iff.mpr h)
    have hm : Odd (n-1) := Nat.odd_iff.mpr (by omega)
    obtain ⟨p,hp,hpp,hw⟩ := hOdd (n-1) hm (by omega)
    obtain ⟨hla,hpa⟩ := mem_Ioc.mp hp
    change 15*(n-1)/16<p at hla
    have htel : n-p=(n-1-p)+1 := by omega
    have hwt : (E4.wt (n-p):ℝ)≤(E4.wt (n-1-p):ℝ)+1 := by rw [htel]; exact_mod_cast wt_succ_le (n-1-p)
    have hn' : (0:ℝ)<(n-1:ℕ) := by exact_mod_cast (show 0<n-1 by omega)
    have hlog : Real.logb 2 ((n-1:ℕ):ℝ) ≤ Real.logb 2 (n:ℝ) := by
      unfold Real.logb
      exact div_le_div_of_nonneg_right (Real.log_le_log hn' (by exact_mod_cast Nat.sub_le n 1)) logTwo_pos.le
    have hleft : 15*(n-1) < p*16 := (Nat.div_lt_iff_lt_mul (by norm_num : 0<16)).1 hla
    exact ⟨p,hpp,by omega,by omega,(hwt.trans hw).trans (mul_le_mul_of_nonneg_left hlog hc.le)⟩

end E5.Carry.Markov
