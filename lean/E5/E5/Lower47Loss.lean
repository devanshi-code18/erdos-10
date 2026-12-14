import E5.Lower47Modulus

/-! # The exceptional-prime and uncovered-shift losses are small -/

namespace E5.Lower.Cover47

open Finset Filter Real
open scoped Topology

private lemma logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma W_two_le_X (S : Cover47) (hX : 0 < S.X) (hL : 3 ≤ Real.log (S.X:ℝ))
    (hWl : Real.log (S.W:ℝ) ≤ Real.log (S.X:ℝ)/3) : (2:ℝ)*S.W ≤ S.X := by
  have hW : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hXp : (0:ℝ) < S.X := by exact_mod_cast hX
  apply (Real.log_le_log_iff (mul_pos (by norm_num) hW) hXp).1
  rw [Real.log_mul (by norm_num) hW.ne']
  linarith only [hL,hWl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma W_le_X_rpow (S : Cover47) (hX : 0 < S.X) (hWl : Real.log (S.W:ℝ) ≤ Real.log (S.X:ℝ)/3) :
    (S.W:ℝ) ≤ (S.X:ℝ)^(1/3:ℝ) := by
  have hW : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hXp : (0:ℝ) < S.X := by exact_mod_cast hX
  apply (Real.log_le_log_iff hW (Real.rpow_pos_of_pos hXp _)).1
  rw [Real.log_rpow hXp]
  linarith only [hWl]

/-- Uniform in the covering system as long as its modulus is at most `X^(1/3)`. -/
theorem exception_eventual : ∃ X₀ : ℕ, ∀ S : Cover47, X₀ ≤ S.X →
    (S.H:ℝ) ≤ Real.log (S.X:ℝ)/Real.log 2 → Real.log (S.W:ℝ) ≤ Real.log (S.X:ℝ)/3 →
    (S.W.primeFactors.card:ℝ)*((S.H:ℝ)+1)^2 ≤ (S.X:ℝ)/(8*S.W) := by
  let C : ℝ := (1+1/Real.log 2)^2/(3*Real.log 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hl := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<2/3)).bound
    (show 0<(1:ℝ)/(8*C) by positivity)
  have hSmall : ∀ᶠ X : ℝ in atTop, 0 < X ∧ 1 ≤ Real.log X ∧ C*(Real.log X)^3 ≤ X^(2/3:ℝ)/8 := by
    filter_upwards [hl,eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx0 hℓ
    have hℓ0 : 0 ≤ Real.log x := by linarith
    have hp : 0 ≤ x^(2/3:ℝ) := Real.rpow_nonneg hx0.le _
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hℓ0 _),Real.norm_of_nonneg hp] at hx
    rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast,one_div,mul_comm ((8*C)⁻¹),← div_eq_mul_inv] at hx
    have h := (le_div_iff₀ (show 0<8*C by positivity)).1 hx
    exact ⟨hx0,hℓ,by linarith only [h]⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp hSmall
  refine ⟨⌈T⌉₊,fun S hS hH hWl => ?_⟩
  obtain ⟨hx,hℓ,hs⟩ := hT S.X (Nat.ceil_le.mp hS)
  have hX : 0 < S.X := by exact_mod_cast hx
  have hw : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  let ℓ := Real.log (S.X:ℝ)
  have hℓ1 : 1 ≤ ℓ := hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hH0 : (0:ℝ) ≤ S.H := by positivity
  have hFn : (S.W.primeFactors.card:ℝ) ≤ ℓ/(3*Real.log 2) := by
    have h := div_le_div_of_nonneg_right hWl logTwo_pos.le
    exact (primeFactors_card_le_log S.W S.W_pos).trans (h.trans_eq (by ring))
  have hH1 : (S.H:ℝ)+1 ≤ (1+1/Real.log 2)*ℓ := by
    have h : ℓ/Real.log 2 ≤ (1/Real.log 2)*ℓ := le_of_eq (by ring)
    nlinarith only [hH,h,hℓ1]
  calc
    _ ≤ (ℓ/(3*Real.log 2))*((1+1/Real.log 2)*ℓ)^2 :=
      mul_le_mul hFn (pow_le_pow_left₀ (by positivity) hH1 _) (by positivity) (by positivity)
    _ = C*ℓ^3 := by unfold C; ring
    _ ≤ (S.X:ℝ)^(2/3:ℝ)/8 := hs
    _ ≤ (S.X:ℝ)/(8*S.W) := by
      have hd := S.W_le_X_rpow hX hWl
      have hpos : 0 < (S.X:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hx _
      calc
        _ = (S.X:ℝ)/(8*((S.X:ℝ)^(1/3:ℝ))) := by
          have he : (S.X:ℝ)^(2/3:ℝ) = (S.X:ℝ)/(S.X:ℝ)^(1/3:ℝ) := by
            rw [show (2/3:ℝ) = 1-1/3 by norm_num, Real.rpow_sub hx, Real.rpow_one]
          rw [he]
          ring
        _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity) (mul_le_mul_of_nonneg_left hd (by norm_num))

lemma btCost_le (S : Cover47) (hX : 0 < S.X) (hL : 0 < Real.log (S.X:ℝ))
    (hWl : Real.log (S.W:ℝ) ≤ Real.log (S.X:ℝ)/3) :
    S.btCost ≤ 3*(S.X:ℝ)/((Nat.totient S.W:ℝ)*Real.log (S.X:ℝ)) := by
  have hW : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hx : (0:ℝ) < S.X := by exact_mod_cast hX
  have hφ : (0:ℝ) < Nat.totient S.W := by exact_mod_cast Nat.totient_pos.mpr S.W_pos
  have hlog : (2:ℝ)/3*Real.log (S.X:ℝ) ≤ Real.log ((S.X:ℝ)/S.W) := by
    rw [Real.log_div hx.ne' hW.ne']
    linarith only [hWl]
  unfold btCost
  calc
    _ ≤ 2*(S.X:ℝ)/((Nat.totient S.W:ℝ)*((2:ℝ)/3*Real.log (S.X:ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hlog hφ.le)
    _ = _ := by ring

open Classical in
/-- With sufficiently many items per slice the covered residue class loses at most `X/(8W)`
to the uncovered shifts. The required choice of `A` is independent of `X`. -/
theorem exists_missed_small (S : Cover47) (A B : ℝ) (hA : 1 ≤ A) (hAR : 144*B ≤ A*Real.log 2)
    (hB : (S.W:ℝ)/Nat.totient S.W ≤ B) (hK : 1 ≤ S.K) (hH : 1 ≤ S.H)
    (hHl : (S.H:ℝ) ≤ Real.log (S.X:ℝ)/Real.log 2) (hX : 0 < S.X) (hL : 0 < Real.log (S.X:ℝ))
    (hWl : Real.log (S.W:ℝ) ≤ Real.log (S.X:ℝ)/3)
    (hMass : ∀ t : Fin (2*S.K+1), Real.log (A*S.K) ≤
      ∑ q ∈ (univ : Finset S.P).filter (fun q => S.tag q = t), 1/(S.d q:ℝ)) :
    ∃ r ∈ S.toResidues47.R, ((S.toResidues47.missedPairs r).card:ℝ)*S.btCost ≤ (S.X:ℝ)/(8*S.W) := by
  have hA0 : 0 < A := by linarith
  have hK1 : (1:ℝ) ≤ S.K := by exact_mod_cast hK
  have hH1 : (1:ℝ) ≤ S.H := by exact_mod_cast hH
  have hw : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hφ : (0:ℝ) < Nat.totient S.W := by exact_mod_cast Nat.totient_pos.mpr S.W_pos
  have hX0 : (0:ℝ) < S.X := by exact_mod_cast hX
  obtain ⟨r,hr,hm⟩ := S.toResidues47.exists_few_missed _ hMass
  have hm' : ((S.toResidues47.missedPairs r).card:ℝ) ≤ 6*(S.H:ℝ)/A := by
    refine hm.trans ?_
    change ((S.H:ℝ)+1)*(2*(S.K:ℝ)+1)*Real.exp (-Real.log (A*S.K)) ≤ _
    rw [Real.exp_neg,Real.exp_log (by positivity),← div_eq_mul_inv]
    calc
      _ ≤ (2*(S.H:ℝ))*(3*(S.K:ℝ))/(A*S.K) :=
        div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨r,hr,?_⟩
  have hCost := S.btCost_le hX hL hWl
  have hH' : 6*(S.H:ℝ)/A ≤ 6*(Real.log (S.X:ℝ)/Real.log 2)/A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHl (by norm_num)) hA0.le
  have hRatio : 18*((S.W:ℝ)/Nat.totient S.W)/(A*Real.log 2) ≤ 1/8 := by
    rw [div_le_iff₀ (mul_pos hA0 logTwo_pos),one_div]
    linarith only [hAR,mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 144 by norm_num)]
  have hWX : (S.W:ℝ) < S.X := (Real.log_lt_log_iff hw hX0).1 (hWl.trans_lt (by linarith))
  calc
    _ ≤ (6*(S.H:ℝ)/A)*(3*(S.X:ℝ)/((Nat.totient S.W:ℝ)*Real.log (S.X:ℝ))) :=
      mul_le_mul hm' hCost (S.btCost_nonneg hWX) (by positivity)
    _ ≤ (6*(Real.log (S.X:ℝ)/Real.log 2)/A)*(3*(S.X:ℝ)/((Nat.totient S.W:ℝ)*Real.log (S.X:ℝ))) :=
      mul_le_mul_of_nonneg_right hH' (by positivity)
    _ = (S.X:ℝ)/S.W * (18*((S.W:ℝ)/Nat.totient S.W)/(A*Real.log 2)) := by
      field_simp [hw.ne',hφ.ne',hA0.ne',hL.ne',logTwo_pos.ne']
      <;> ring
    _ ≤ (S.X:ℝ)/S.W*(1/8) := mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by ring

end E5.Lower.Cover47
