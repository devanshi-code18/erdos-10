import E5.CarryScales
import E5.Vendor.E4Entropy

/-! # Comparison of the three errors with the dyadic window main term -/

namespace E5.Carry

open Real Filter
open scoped Topology

private lemma exp_pow_nat (k : ℕ) : Real.exp ((k:ℝ)*Real.log 2) = (2:ℝ)^k := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

lemma length_eventually (B : ℕ) : ∀ᶠ n : ℕ in atTop, B ≤ Nat.log 2 n := by
  filter_upwards [eventually_ge_atTop (2^B:ℕ)] with n hn
  have hp : 0<(2^B:ℕ) := by positivity
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two (hp.trans_le hn).ne').2 hn

lemma dyadic_window_scales {L n r : ℕ} (hL : 8 ≤ L) (hn₁ : 2^L ≤ n) (hn₂ : n < 2^(L+1))
    (hr : (r:ℝ) ≤ (1/3:ℝ)*L) : 2*r ≤ L ∧ 2^(2*r) ≤ 15*n/16 ∧
      (2:ℝ)^L/16 ≤ (n-15*n/16:ℕ) ∧ Real.sqrt (n:ℝ) ≤ 2*Real.exp ((L:ℝ)*Real.log 2/2) ∧
      Real.log (2*(n:ℝ)) ≤ 2*(L:ℝ) := by
  have hrl : 2*r+1 ≤ L := by
    have hl' : (8:ℝ)≤L := by exact_mod_cast hL
    exact_mod_cast (show (2:ℝ)*r+1 ≤ L by linarith)
  have hpow := pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hrl
  have hpow' : 2^(2*r)*2 ≤ n := by rw [← pow_succ]; exact hpow.trans hn₁
  have hWin : 2^(2*r) ≤ 15*n/16 := by omega
  have nh : n ≤ (n-15*n/16)*16 := by omega
  have hreal : (2:ℝ)^L ≤ (n-15*n/16:ℕ)*(16:ℝ) := by exact_mod_cast hn₁.trans nh
  have hpow2 : (n:ℝ) ≤ (2:ℝ)^(L+1) := by exact_mod_cast hn₂.le
  have hs : Real.sqrt (n:ℝ) ≤ 2*Real.exp ((L:ℝ)*Real.log 2/2) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,hpow2.trans ?_⟩
    rw [mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
    rw [show (2:ℝ)*((L:ℝ)*Real.log 2/2)=(L:ℝ)*Real.log 2 by ring,exp_pow_nat,pow_succ]
    nlinarith only [show 0 ≤ (2:ℝ)^L by positivity]
  have hLlog : Nat.log 2 n = L := by
    have hn₀ : n≠0 := (show 0<(2^L:ℕ) by positivity).trans_le hn₁ |>.ne'
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hn₀).2 hn₂))
      ((Nat.le_log_iff_pow_le Nat.one_lt_two hn₀).2 hn₁)
  have hnlog := binary_length_upper n
  rw [hLlog] at hnlog
  have hL' : (8:ℝ)≤L := by exact_mod_cast hL
  exact ⟨by omega,hWin,(div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm] using hreal),hs,
    hnlog.trans (by linarith)⟩

/-- Finite form of the asymptotic comparison, with every normalized error bounded by a
polynomial times a falling exponential. -/
theorem scaled_errors_le {ρ e η α C c : ℝ} (hρ : 0<ρ) (hρ₃ : ρ≤1/3)
    (he : 0 ≤ e) (he' : e ≤ Real.log 2)
    (hδ : 0 < Real.log 2/2 - ρ*(2*Real.log 2-e))
    (hη : 0<η) (hα : Real.binEntropy α < Real.log 2) (hC : 0≤C) (hc : 0<c) :
    ∀ᶠ L : ℕ in atTop, ∀ r n : ℕ, ρ*(L:ℝ)-1 ≤ r → (r:ℝ) ≤ ρ*L →
      2^L ≤ n → n < 2^(L+1) →
      C * Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2 / (c*Real.exp (e*r)/(r+1:ℝ))
        < (2:ℝ)^(L-2*r)/64 ∧
      (2:ℝ)^(L-2*r)*Real.log (n:ℝ)*(4*(r+1:ℝ)^2*Real.exp (-2*η^2*r))
        < (2:ℝ)^(L-2*r)/64 ∧
      Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) < (2:ℝ)^(L-2*r)/64 := by
  let d := Real.log 2/2 - ρ*(2*Real.log 2-e)
  let etaScale := 2*η^2
  let k := Real.log 2-Real.binEntropy α
  have hl : 0<etaScale := by dsimp [etaScale]; positivity
  have hk : 0<k := sub_pos.mpr hα
  have hm : 0<etaScale*ρ := mul_pos hl hρ
  have hk' : 0<k*(1-2*ρ) := mul_pos hk (by linarith)
  filter_upwards [eventually_ge_atTop (8:ℕ),polynomial_exp_eventually hδ 3 (16*C/c) (by norm_num : (0:ℝ)<1/64),
    polynomial_exp_eventually hm 3 (32*Real.exp etaScale) (by norm_num : (0:ℝ)<1/64),
    polynomial_exp_eventually hk' 1 2 (by norm_num : (0:ℝ)<1/64)] with L hL hp₁ hp₂ hp₃
  intro r n hrL hrU hn₁ hn₂
  have hr₃ : (r:ℝ)≤(1/3:ℝ)*L := hrU.trans (mul_le_mul_of_nonneg_right hρ₃ (by positivity))
  obtain ⟨hH,_,_,hs,hlg⟩ := dyadic_window_scales hL hn₁ hn₂ hr₃
  let H : ℕ := L-2*r
  let B : ℝ := (2:ℝ)^H
  have hB : 0<B := by dsimp [B]; positivity
  have hL' : (8:ℝ)≤L := by exact_mod_cast hL
  have hR : (r+1:ℝ)≤2*(L:ℝ) := by linarith
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n from (Nat.pow_pos (by decide : 0<2)).trans_le hn₁)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by exact Nat.succ_le_of_lt (Nat.cast_pos.1 hnpos))
  have hlgn := Real.log_nonneg hn1
  have hlg0 : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hlg' : Real.log (n:ℝ) ≤ 2*(L:ℝ) := (Real.log_le_log hnpos (by linarith)).trans hlg
  have hH' : (H:ℝ)=(L:ℝ)-2*r := by dsimp [H]; rw [Nat.cast_sub hH,Nat.cast_mul,Nat.cast_ofNat]
  have hBexp : B=Real.exp ((H:ℝ)*Real.log 2) := (exp_pow_nat _).symm
  have hD : 0 ≤ 2*Real.log 2-e := by linarith [logTwo_pos]
  have hMexp : Real.exp ((L:ℝ)*Real.log 2/2) / (Real.exp (e*r)*B) ≤ Real.exp (-d*L) := by
    rw [hBexp,← Real.exp_add,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hrU hD
    rw [hH']
    dsimp [d]
    nlinarith only [hh]
  have hpoly : C * Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*(r+1:ℝ) ≤
      (16*C*(L:ℝ)^3)*Real.exp ((L:ℝ)*Real.log 2/2) := by
    have ht := pow_le_pow_left₀ hlg0 hlg 2
    calc
      _ ≤ C*(2*Real.exp ((L:ℝ)*Real.log 2/2))*(2*(L:ℝ))^2*(2*(L:ℝ)) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hC) ht (by positivity) (by positivity))
          hR (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · rw [show B/64=(1/64:ℝ)*B by ring]
    apply (div_lt_iff₀ hB).1
    calc
      _ = (C * Real.sqrt (n:ℝ)*(Real.log (2*(n:ℝ)))^2*(r+1:ℝ))/(c*(Real.exp (e*r)*B)) := by
        field_simp [hc.ne',hB.ne', (Real.exp_pos (e*r)).ne',show (r+1:ℝ)≠0 by positivity] <;> ring
      _ ≤ (16*C*(L:ℝ)^3)*Real.exp ((L:ℝ)*Real.log 2/2)/(c*(Real.exp (e*r)*B)) :=
        div_le_div_of_nonneg_right hpoly (by positivity)
      _ = (16*C/c*(L:ℝ)^3)*(Real.exp ((L:ℝ)*Real.log 2/2)/(Real.exp (e*r)*B)) := by ring
      _ ≤ (16*C/c*(L:ℝ)^3)*Real.exp (-d*L) := mul_le_mul_of_nonneg_left hMexp (by positivity)
      _ < _ := hp₁
  · rw [show B/64=(1/64:ℝ)*B by ring]
    apply (div_lt_iff₀ hB).1
    have he₂ : Real.exp (-etaScale*r) ≤ Real.exp etaScale*Real.exp (-(etaScale*ρ)*L) := by
      rw [← Real.exp_add];apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hrL hl.le
      nlinarith only [h]
    have hp₂' : Real.log (n:ℝ)*(4*(r+1:ℝ)^2) ≤ 32*(L:ℝ)^3 := by
      have h := pow_le_pow_left₀ (by positivity : 0≤(r:ℝ)+1) hR 2
      calc
        _ ≤ (2*(L:ℝ))*(4*(2*(L:ℝ))^2) := mul_le_mul hlg' (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity) (by positivity)
        _ = _ := by ring
    rw [show -2*η^2 = -etaScale by dsimp [etaScale]; ring]
    change B*Real.log (n:ℝ)*(4*(r+1:ℝ)^2*Real.exp (-etaScale*r))/B < 1/64
    calc
      _ = (Real.log (n:ℝ)*(4*(r+1:ℝ)^2))*Real.exp (-etaScale*r) := by field_simp [hB.ne'] <;> ring
      _ ≤ (32*(L:ℝ)^3)*(Real.exp etaScale*Real.exp (-(etaScale*ρ)*L)) := mul_le_mul hp₂' he₂ (by positivity) (by positivity)
      _ = (32*Real.exp etaScale)*(L:ℝ)^3*Real.exp (-(etaScale*ρ)*L) := by ring
      _ < _ := hp₂
  · rw [show B/64=(1/64:ℝ)*B by ring]
    apply (div_lt_iff₀ hB).1
    have hh : (1-2*ρ)*(L:ℝ) ≤ H := by rw [hH']; linarith
    have hexp : Real.exp (-k*(H:ℝ)) ≤ Real.exp (-(k*(1-2*ρ))*(L:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hh hk.le
      nlinarith only [h]
    change Real.exp ((H:ℝ)*Real.binEntropy α)*Real.log (n:ℝ)/B < 1/64
    calc
      _ = Real.exp (-k*(H:ℝ))*Real.log (n:ℝ) := by
        rw [hBexp, mul_comm (Real.exp ((H:ℝ)*Real.binEntropy α)) (Real.log (n:ℝ)), mul_div_assoc, ← Real.exp_sub, mul_comm (Real.log (n:ℝ))]
        congr 1
        dsimp [k]
        ring
      _ ≤ Real.exp (-(k*(1-2*ρ))*(L:ℝ))*(2*(L:ℝ)) := mul_le_mul hexp hlg' hlgn (by positivity)
      _ = (2:ℝ)*(L:ℝ)^1*Real.exp (-(k*(1-2*ρ))*(L:ℝ)) := by ring
      _ < _ := hp₃

end E5.Carry
