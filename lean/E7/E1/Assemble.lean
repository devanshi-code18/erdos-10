module
public import E1.Romanoff
@[expose] public section

open Filter Topology Finset
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Small-order estimate in G2, OC_DENSITY Lemma 2(i). This is an explicit
intermediate obligation, not a literature axiom. -/
def SmallOrderEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Y τ : ℕ, 8≤Y → τ≤Y →
    shortPrimeWeight Y τ ≤ C*(τ:ℝ)*(Real.log Y)^3/Y

/-- A common weaker envelope implied by Lemma 2(ii) (only up to `exp Y`)
and Lemma 2(iii) (above `exp Y`). This is an explicit intermediate obligation. -/
def GlobalOrderEnvelope : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Y τ : ℕ, 8≤Y → 2≤τ →
    Real.exp (shortPrimeWeight Y τ) ≤ C*(Real.log Y + Real.log τ)^3

private def geom (j : ℕ) : ℝ := ((j:ℝ)+1)^3*(1/2:ℝ)^j

private lemma geom_summable : Summable geom := by
  have hn : ‖(1/2:ℝ)‖<1 := by norm_num
  have h₃ := summable_pow_mul_geometric_of_norm_lt_one 3 hn
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 hn).mul_left (3:ℝ)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (3:ℝ)
  have h₀ := summable_geometric_of_norm_lt_one hn
  convert ((h₃.add h₂).add h₁).add h₀ using 1
  ext j
  simp [geom]
  ring

private lemma log8_gt_one : 1 < Real.log 8 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos _) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log2_le_one : Real.log 2 ≤ 1 := by
  have h : Real.log 2 ≤ 2-1 := Real.log_le_sub_one_of_pos (by norm_num)
  norm_num at h
  exact h

/-- The logarithmic dyadic tail bound; no analytic number theory is assumed. -/
theorem romanoff_bound_from_order_estimates (hSmall : SmallOrderEstimate) (hGlobal : GlobalOrderEnvelope) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y : ℕ, 8≤Y →
      Summable (RomanoffTerm Y) ∧ romanoff Y ≤ C*(Real.log Y)^7/Y := by
  obtain ⟨C₀,hC₀,hSmall⟩ := hSmall
  obtain ⟨C₁,hC₁,hGlobal⟩ := hGlobal
  let D : ℝ := 4
  let G := ∑' j, geom j
  have hD : 0 < D := by unfold D; positivity [log2_pos]
  have hG : 0 ≤ G := tsum_nonneg (fun j => by unfold geom; positivity)
  let C := ((Real.log 2)⁻¹*(2*C₀*Real.exp C₀)) + 2*C₁*D^3*G
  refine ⟨C,by dsimp [C]; positivity [log2_pos,hD,hG],?_⟩
  intro Y hY
  let L := Real.log Y
  have hy : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hL : 1 ≤ L := log8_gt_one.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  let X := (Y:ℝ)/L^4
  have hX : 0 < X := by dsimp [X]; positivity
  have hXY : X ≤ (Y:ℝ) := (div_le_iff₀ (by positivity : 0<L^4)).mpr (by
    have hpow : 1≤L^4 := one_le_pow₀ hL
    nlinarith only [mul_le_mul_of_nonneg_left hpow hy.le])
  have hex : ∃ j : ℕ, X < (2:ℝ)^(j+2) := by
    obtain ⟨n,hn⟩ := exists_nat_gt X
    refine ⟨n,hn.trans_le ?_⟩
    have hh : n ≤ 2^n := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let J := Nat.find hex
  have hJ : X < (2:ℝ)^(J+2) := Nat.find_spec hex
  have small (j : ℕ) (hj : j<J) : (2:ℝ)^(j+2) ≤ X := by
    by_contra! hj'
    exact (Nat.not_le_of_lt hj) (Nat.find_min' hex hj')
  have hjLog : (J:ℝ)*Real.log 2 ≤ L := by
    by_cases h0 : J=0
    · simp [h0]; linarith
    · have hP := (small (J-1) (by omega)).trans hXY
      rw [show J-1+2=J+1 by omega] at hP
      have hh := Real.log_le_log (by positivity) hP
      rw [Real.log_pow,Nat.cast_succ] at hh
      nlinarith only [hh,log2_pos]
  have hJhi : (J:ℝ) ≤ L/(Real.log 2) := (le_div_iff₀ log2_pos).mpr hjLog
  have hJinv : (1/2:ℝ)^(J+1) ≤ 2*L^4/(Y:ℝ) := by
    rw [one_div,inv_pow]
    have hh : X * (2:ℝ)⁻¹ < (2:ℝ)^(J+1) := by
      have hh := mul_lt_mul_of_pos_right hJ (show 0<(2:ℝ)⁻¹ by norm_num)
      rw [pow_succ] at hh
      norm_num at hh ⊢
      linarith only [hh]
    have h₀ : 0 < X/2 := by positivity
    have hh' := (inv_le_inv₀ (by positivity : 0<(2:ℝ)^(J+1)) h₀).mpr (by simpa [div_eq_mul_inv] using hh.le)
    have hx : (X/2)⁻¹ = 2*L^4/(Y:ℝ) := by dsimp [X]; field_simp
    simpa only [hx] using hh'
  let U := 2*C₀*Real.exp C₀ * L^3/(Y:ℝ)
  let V := C₁*D^3*L^3*(1/2:ℝ)^(J+1)
  let f (j : ℕ) := if j<J then U else V*geom (j-J)
  have hsmall (j : ℕ) (hj : j<J) :
      (Real.exp (shortPrimeWeight Y (2^(j+2)))-1)/(2:ℝ)^(j+1) ≤ U := by
    let τ : ℕ := 2^(j+2)
    have hτ : (τ:ℝ)≤X := by simpa [τ,Nat.cast_pow] using small j hj
    have hτY : τ≤Y := by exact_mod_cast hτ.trans hXY
    have ha := hSmall Y τ hY hτY
    have hx : C₀*(τ:ℝ)*L^3/(Y:ℝ) ≤ C₀ := by
      have hm := mul_le_mul_of_nonneg_left hτ hC₀
      have hn := mul_le_mul_of_nonneg_right hm (show 0 ≤ L^3 by positivity)
      apply (div_le_iff₀ hy).mpr
      have hpow : L^3≤L^4 := by rw [pow_succ]; nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤L^3 by positivity)]
      have hcov : C₀*X*L^4 = C₀*Y := by dsimp [X]; field_simp
      exact hn.trans ((mul_le_mul_of_nonneg_left hpow (by positivity : 0≤C₀*X)).trans_eq hcov)
    have he : Real.exp (shortPrimeWeight Y τ) ≤ Real.exp C₀ := Real.exp_le_exp.mpr (ha.trans hx)
    have h': Real.exp (shortPrimeWeight Y τ)-1 ≤ shortPrimeWeight Y τ * Real.exp C₀ := by
      have hh := Real.add_one_le_exp (-shortPrimeWeight Y τ)
      have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (shortPrimeWeight Y τ))
      have hh'' := mul_le_mul_of_nonneg_left he (shortPrimeWeight_nonneg Y τ)
      have heq : Real.exp (-shortPrimeWeight Y τ)*Real.exp (shortPrimeWeight Y τ)=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      nlinarith only [hh',hh'',heq]
    have h'' := h'.trans (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg C₀))
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(j+1))).mpr
    change Real.exp (shortPrimeWeight Y τ)-1 ≤ _
    have hre : (τ:ℝ) = 2*(2:ℝ)^(j+1) := by simp [τ,Nat.cast_pow,pow_succ']
    rw [hre] at h''
    convert h'' using 1
    dsimp [U,L]; ring
  have hlarge (j : ℕ) (hj : J≤j) :
      (Real.exp (shortPrimeWeight Y (2^(j+2)))-1)/(2:ℝ)^(j+1) ≤ V*geom (j-J) := by
    let r := j-J
    have hjr : j=J+r := by dsimp [r]; omega
    let τ : ℕ := 2^(j+2)
    have hτ : 2≤τ := by dsimp [τ]; exact Nat.le_self_pow (by omega) 2
    have hLog : L+Real.log τ ≤ D*L*((r:ℝ)+1) := by
      have h0 : Real.log τ = ((j:ℝ)+2)*Real.log 2 := by simp [τ,Nat.cast_pow,Real.log_pow]
      rw [h0,hjr,Nat.cast_add]
      have h₁ := mul_le_mul_of_nonneg_right log2_le_one (show (0:ℝ)≤(r:ℝ)+2 by positivity)
      have h₂ : (r:ℝ)+2 ≤ 2*L*((r:ℝ)+1) := by
        nlinarith only [mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤2*((r:ℝ)+1) by positivity),show (0:ℝ)≤r by positivity]
      have h₃ : 2*L ≤ L*((r:ℝ)+1)*2 := by nlinarith only [mul_nonneg (show (0:ℝ)≤r by positivity) (show 0≤L by linarith)]
      dsimp [D]
      nlinarith only [hjLog,h₁,h₂,h₃]
    have hLτ : 0 ≤ L+Real.log τ := by
      have ht : (1:ℝ)≤τ := by exact_mod_cast (show 1≤τ by omega)
      linarith only [hL,Real.log_nonneg ht]
    have hmono := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLτ hLog 3) hC₁
    calc
      _ ≤ C₁*(D*L*((r:ℝ)+1))^3/(2:ℝ)^(j+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (sub_le_self _ zero_le_one).trans ((hGlobal Y τ hY hτ).trans hmono)
      _ = V*geom (j-J) := by
        change _ = V*geom r
        have hh : j+1=(J+1)+r := by omega
        rw [hh,pow_add]
        simp only [V,geom,one_div,inv_pow]
        field_simp
  have htail : Summable (fun r : ℕ => V*geom r) := geom_summable.mul_left V
  have hf : Summable f := by
    apply (summable_nat_add_iff J).mp
    convert htail using 1
    ext j
    have h : ¬j+J<J := by omega
    simp [f,h]
  have hsum : ∑' j, f j = (J:ℝ)*U + V*G := by
    rw [← hf.sum_add_tsum_nat_add J]
    have h₁ : ∑ j∈Finset.range J, f j = (J:ℝ)*U := by
      calc
        _ = ∑ _j∈Finset.range J,U := Finset.sum_congr rfl (fun j hj => by simp [f,Finset.mem_range.mp hj])
        _ = _ := by simp
    have h₂ : ∑' j, f (j+J) = V*G := by
      simp_rw [f,show ∀ j : ℕ, ¬j+J<J from fun j => by omega,ite_false,Nat.add_sub_cancel]
      exact tsum_mul_left
    rw [h₁,h₂]
  have hlim := romanoff_le_of_shell_majorant f hf (fun j => by
    by_cases h : j<J
    · simpa [f,h] using hsmall j h
    · simpa [f,h] using hlarge j (by omega))
  refine ⟨hlim.1,hlim.2.trans ?_⟩
  rw [hsum]
  have hU : 0≤U := by dsimp [U]; positivity
  have hterm₁ := mul_le_mul_of_nonneg_right hJhi hU
  have hterm₂ := mul_le_mul_of_nonneg_left hJinv (show 0≤C₁*D^3*L^3*G by positivity)
  have hLp : L^4≤L^7 := pow_le_pow_right₀ hL (by decide)
  have hterm₃ := mul_le_mul_of_nonneg_left hLp (show 0≤(Real.log 2)⁻¹*(2*C₀*Real.exp C₀) by positivity [log2_pos])
  change (J:ℝ)*U + V*G ≤ C*L^7/Y
  have hV : V*G ≤ (C₁*D^3*L^3*G)*(2*L^4/(Y:ℝ)) := by
    convert hterm₂ using 1
    dsimp [V]; ring
  calc
    _ ≤ (L/Real.log 2)*U + (C₁*D^3*L^3*G)*(2*L^4/(Y:ℝ)) := add_le_add hterm₁ hV
    _ = ((Real.log 2)⁻¹*(2*C₀*Real.exp C₀)*L^4 + 2*C₁*D^3*G*L^7)/Y := by
      dsimp [U]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hy.le
      dsimp [C]
      linarith only [hterm₃]

end Erdos10.E1
