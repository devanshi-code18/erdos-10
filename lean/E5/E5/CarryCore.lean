import E5.CarryWindow
import E5.CarryError

/-! # The carry-convolution bound from uniform dyadic character sums -/

namespace E5.Carry

open Finset Filter Real
open scoped Topology

/-- The eventual binary budget with a prime in `(7n/8,n]`. -/
def CarryBound (c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ 7*n < 8*p ∧ p ≤ n ∧
    (E4.wt (n-p):ℝ) ≤ c * Real.logb 2 (n:ℝ)

/-- A full-window prime at a budget given by a fixed sphere parameter and two tail margins. -/
theorem carryBound_of_primeChar {u ρ η c : ℝ} (hP : DyadicPrimeCharInterval)
    (hu : 0 < u) (hu₂ : u ≤ 1/2) (hρ : 0 < ρ) (hρ₃ : ρ ≤ 1/3) (hη : 0 < η) (hη₂ : η < 1/2)
    (hc : 0 < c)
    (hEntropy : ρ*(2-Real.binEntropy u/Real.log 2) < 1/2)
    (hCost : 1/2+η+(carryRate u+η-2*(1/2+η))*ρ < c) : CarryBound c := by
  obtain ⟨C,hC,hprime⟩ := pairPrimeMass_lower hP
  let α : ℝ := 1/2+η
  let E := Real.binEntropy u
  let v := carryRate u
  let coef := v+η-2*α
  let b := α+coef*ρ
  have hbc : b<c := hCost
  have hα₁ : 1/2≤α := by dsimp [α]; linarith
  have hα₂ : α<1 := by dsimp [α]; linarith
  have hαh : Real.binEntropy α<Real.log 2 := Real.binEntropy_lt_log_two.2 (by dsimp [α]; linarith)
  have hE0 : 0≤E := Real.binEntropy_nonneg hu.le (by linarith)
  have hE1 : E≤Real.log 2 := Real.binEntropy_le_log_two
  have hδ : 0<Real.log 2/2-ρ*(2*Real.log 2-E) := entropy_scale_pos hEntropy
  have hErrors := scaled_errors_le hρ hρ₃ hE0 hE1 hδ hη hαh hC hu
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hErrors
  let B := max L₀ (max 8 ⌈(2+|coef|)/(c-b)+2/ρ⌉₊)
  have hOdd (n : ℕ) (hn : Odd n) (hnB : 2^B≤n) :
      ∃ p ∈ Ioc (windowLo n) n, p.Prime ∧ (E4.wt (n-p):ℝ)+1 ≤ c*Real.logb 2 (n:ℝ) := by
    let L := Nat.log 2 n
    let r := ⌊ρ*(L:ℝ)⌋₊
    let K := ⌊u*(r:ℝ)⌋₊
    have hn₀ : 0<n := (show 0<(2^B:ℕ) by positivity).trans_le hnB
    have hLn : B≤L := (Nat.le_log_iff_pow_le Nat.one_lt_two hn₀.ne').2 hnB
    have hn₁ : 2^L≤n := pow_two_nat_log_le hn₀
    have hn₂ : n<2^(L+1) := nat_lt_next_log_pow n
    obtain ⟨hrL,hrU⟩ := floor_block_bounds hρ.le L
    have hrL' : ρ*(L:ℝ)-1 ≤ r := hrL
    have hrU' : (r:ℝ) ≤ ρ*(L:ℝ) := hrU
    have hr₃ : (r:ℝ)≤(1/3:ℝ)*L := hrU'.trans (mul_le_mul_of_nonneg_right hρ₃ (by positivity))
    have hL8 : 8≤L := (le_max_left 8 _).trans ((le_max_right _ _).trans hLn)
    obtain ⟨hL,hq,hspan,_,_⟩ := dyadic_window_scales hL8 hn₁ hn₂ hr₃
    have hLlarge : (2+|coef|)/(c-b)+2/ρ ≤ (L:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 8 _).trans ((le_max_right _ _).trans hLn))
    have hcb : 0<c-b := sub_pos.mpr hbc
    have hLcost : (2+|coef|)/(c-b) ≤ (L:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) hLlarge
    have hLρ : 2/ρ ≤ (L:ℝ) := le_trans (le_add_of_nonneg_left (by positivity)) hLlarge
    have hLρ' := (div_le_iff₀ hρ).1 hLρ
    have hr : 0<r := by exact_mod_cast (show 0<(r:ℝ) by linarith only [hrL',hLρ'])
    have hK : K≤r := (floor_facts r u hu (by linarith)).2.2
    obtain ⟨hErr,hmid,hhigh⟩ := hL₀ L ((le_max_left _ _).trans hLn) r n hrL' hrU' hn₁ hn₂
    let S := (2:ℝ)^(L-2*r)
    have hS : 0<S := by dsimp [S]; positivity
    have hM := sphereCard_lower r u hu hu₂
    have hmpos : 0<u*Real.exp (E*r)/(r+1:ℝ) := by positivity
    have hErr' : C*Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2/(sphere r K).card < S/64 := by
      apply lt_of_le_of_lt _ hErr
      apply div_le_div_of_nonneg_left (by positivity) hmpos
      simpa only [E,mul_comm (r:ℝ)] using hM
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
    have hPr := hprime n r K (windowLo n) n hn hr hK hq (by simp only [windowLo]; omega)
    have hm' : S*Real.log (n:ℝ)*pairAverage r K (middleBad u η r) < S/64 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pairAverage_middle_floor hu hu₂ hη r)
        (mul_nonneg hS.le (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn₀)))) hmid
    have hgap : S*Real.log (n:ℝ)*pairAverage r K (middleBad u η r) +
        Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) <
        pairAverage r K (primeMass n r (windowLo n) n) := by
      change Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) < S/64 at hhigh
      linarith only [hm',hhigh,hmain,hErr',hPr,hS]
    obtain ⟨p,hp,hpp,hw⟩ := exists_light_prime hn₂ hL (Nat.succ_le_of_lt hn₀) hK hα₁ hα₂ hgap
    have hgen : (carryRate u+η)*(r:ℝ)+α*(L-2*r:ℕ) ≤ b*L+|coef| := by
      rw [Nat.cast_sub hL,Nat.cast_mul,Nat.cast_ofNat]
      have hrel : |((r:ℝ)-ρ*L)|≤1 := abs_le.mpr ⟨by linarith only [hrL'],by linarith only [hrU']⟩
      have hmul : coef*((r:ℝ)-ρ*L) ≤ |coef| := calc
        _ ≤ |coef*((r:ℝ)-ρ*L)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hrel (abs_nonneg coef)
      dsimp only [b,coef,v] at hmul ⊢
      nlinarith only [hmul]
    have hcL := (div_le_iff₀ hcb).1 hLcost
    refine ⟨p,hp,hpp,?_⟩
    exact (show (E4.wt (n-p):ℝ)+1 ≤ c*(L:ℝ) by nlinarith only [hw,hgen,hcL]).trans
      (mul_le_mul_of_nonneg_left (binary_length_lower hn₀) hc.le)
  refine ⟨2^B+32,fun n hn => ?_⟩
  by_cases ho : Odd n
  · obtain ⟨p,hp,hpp,hw⟩ := hOdd n ho (by omega)
    obtain ⟨hla,hpa⟩ := mem_Ioc.mp hp
    change 15*n/16<p at hla
    exact ⟨p,hpp,by omega,hpa,by linarith⟩
  · have hn₃₂ : 32 ≤ n := (Nat.le_add_left 32 (2^B)).trans hn
    have hmod : ¬ n%2=1 := fun h => ho (Nat.odd_iff.mpr h)
    have hm : Odd (n-1) := Nat.odd_iff.mpr (by omega)
    obtain ⟨p,hp,hpp,hw⟩ := hOdd (n-1) hm (by omega)
    obtain ⟨hla,hpa⟩ := mem_Ioc.mp hp
    change 15*(n-1)/16<p at hla
    have htel : n-p=(n-1-p)+1 := by omega
    have hwt : (E4.wt (n-p):ℝ)≤(E4.wt (n-1-p):ℝ)+1 := by
      rw [htel]
      exact_mod_cast wt_succ_le (n-1-p)
    have hn' : (0:ℝ)<(n-1:ℕ) := by exact_mod_cast (show 0<n-1 by omega)
    have hlog : Real.logb 2 ((n-1:ℕ):ℝ) ≤ Real.logb 2 (n:ℝ) := by
      unfold Real.logb
      exact div_le_div_of_nonneg_right (Real.log_le_log hn' (by exact_mod_cast Nat.sub_le n 1)) logTwo_pos.le
    have hleft : 15*(n-1) < p*16 := (Nat.div_lt_iff_lt_mul (by norm_num : 0<16)).1 hla
    exact ⟨p,hpp,by omega,by omega,(hwt.trans hw).trans (mul_le_mul_of_nonneg_left hlog hc.le)⟩

end E5.Carry
