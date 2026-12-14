import E3.MSnatRefFinite
import E3.MSnatNonInd

/-! # Analytic scales around the finite two-gate estimate -/

namespace E3.MS.Ref

open Finset Real

/-- The uniform dimension-one condition needed by the fundamental lemma. -/
def RefDensity : Prop :=
  ∃ Kd : ℝ, 1 ≤ Kd ∧ ∀ (P : Finset ℕ) (z : ℝ), (∀ p ∈ P, p.Prime ∧ (p:ℝ) < z) →
    ∀ w : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p:ℝ)), (1-1/(p:ℝ))⁻¹) ≤
        (Real.log z / Real.log w) * (1+Kd/Real.log w)

/-- The scale relation in the low gate is unchanged if the fundamental lemma is applied at
`2 w`. This allows primes exactly on the low side of the inclusive `q ≤ w` cutoff. -/
structure RefNumericAt (a b η ω : ℝ) (H : ℕ) : Prop where
  hH : 0 < (H:ℝ)
  hlog : 0 < Real.log (H:ℝ)
  global_z : 2 ≤ (H:ℝ)^(b*η)
  global_D : ((H:ℝ)^(b*η))^(10:ℝ) ≤ (H:ℝ)^(a/2)
  low_z : 2 ≤ (H:ℝ)^ω
  low_log : 1 ≤ Real.log ((H:ℝ)^ω)
  low_D : (2*((H:ℝ)^ω))^(10:ℝ) ≤ (H:ℝ)^(η/8)
  low_s : η/(16*ω) ≤ Real.log ((H:ℝ)^(η/8)) / Real.log (2*((H:ℝ)^ω))

lemma refNumericAt_eventually (a b η ω : ℝ) (hb : 2 < b) (hη : 0 < η) (hω : 0 < ω)
    (hηa : η ≤ a/(40*b)) (hωη : ω ≤ η/160) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → RefNumericAt a b η ω H := by
  let T := max (1/ω) (Real.log 2/ω)
  refine ⟨Real.exp T, fun H hH => ?_⟩
  have hH0 : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hlog := Real.log_le_log (Real.exp_pos T) hH
  rw [Real.log_exp] at hlog
  have hT : 0 < T := (by positivity : 0 < 1/ω).trans_le (le_max_left _ _)
  have hL : 0 < Real.log (H:ℝ) := hT.trans_le hlog
  let x := (H:ℝ)^ω
  let X := (H:ℝ)^(b*η)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hH0 _
  have hxLog : Real.log x = ω * Real.log H := Real.log_rpow hH0 _
  have hx1 : 1 ≤ Real.log x := by
    rw [hxLog, mul_comm]
    exact (div_le_iff₀ hω).1 ((le_max_left _ _).trans hlog)
  have hl₂ : Real.log 2 ≤ Real.log x := by
    rw [hxLog, mul_comm]
    exact (div_le_iff₀ hω).1 ((le_max_right _ _).trans hlog)
  have hx2 : 2 ≤ x := (Real.log_le_log_iff (by norm_num) hx0).1 hl₂
  have hHz : 1 ≤ (H:ℝ) := (Real.log_nonneg_iff hH0).1 hL.le
  have hωb : ω ≤ b*η := by nlinarith [mul_le_mul_of_nonneg_right hb.le hη.le]
  have hX : 2 ≤ X := hx2.trans (Real.rpow_le_rpow_of_exponent_le hHz hωb)
  have hDX : X ^ (10:ℝ) ≤ (H:ℝ)^(a/2) := by
    unfold X
    rw [← Real.rpow_mul hH0.le]
    apply Real.rpow_le_rpow_of_exponent_le hHz
    have ha := (le_div_iff₀ (by linarith : 0 < 40*b)).1 hηa
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) hη.le]
  have hlogLow : Real.log (2*x) ≤ 2*ω*Real.log H := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith only [hl₂,hxLog]
  have hlogLow0 : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have hDs : Real.log ((H:ℝ)^(η/8)) = (η/8)*Real.log H := Real.log_rpow hH0 _
  have hD_low : (2*x)^(10:ℝ) ≤ (H:ℝ)^(η/8) := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hH0 _)).1
    rw [Real.log_rpow (by positivity), hDs]
    have hbound := mul_le_mul_of_nonneg_left hlogLow (by norm_num : (0:ℝ) ≤ 10)
    have hω' : (20:ℝ)*ω ≤ η/8 := by linarith
    nlinarith only [hbound,mul_le_mul_of_nonneg_right hω' hL.le]
  have hs : η/(16*ω) ≤ Real.log ((H:ℝ)^(η/8)) / Real.log (2*x) := by
    have he : η/(16*ω) = Real.log ((H:ℝ)^(η/8)) / (2*ω*Real.log H) := by
      rw [hDs]
      field_simp [hω.ne',hL.ne']
      <;> ring
    rw [he]
    apply div_le_div_of_nonneg_left _ hlogLow0 hlogLow
    rw [hDs]
    positivity
  exact ⟨hH0,hL,hX,hDX,hx2,hx1,hD_low,hs⟩

lemma mid_lt_X {c b η : ℝ} {H q : ℕ} (hb : 0 < b) (hH : 0 < (H:ℝ)) (hq : IsMid c η b H q) :
    (q:ℝ) < (H:ℝ)^(b*η) := by
  have h := hq.2.2.2.2.trans <| Real.rpow_lt_rpow (by positivity) hq.2.2.2.1 hb
  rwa [← Real.rpow_mul hH.le, mul_comm η b] at h

lemma Vprod_cut (w : ℝ) (P : Finset ℕ) : Vprod P = Vprod (lowPart w P)*Vprod (highPart w P) := by
  classical
  unfold Vprod lowPart highPart
  rw [Finset.prod_filter_mul_prod_filter_not]

lemma Vprod_primes_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 < Vprod P := by
  unfold Vprod
  refine prod_pos fun q hq => sub_pos.mpr ?_
  have h : (2:ℝ) ≤ q := by exact_mod_cast (hP q hq).two_le
  exact (div_lt_one (by linarith)).2 (by linarith)

lemma highFactor_le (P : Finset ℕ) (w z Kd : ℝ) (hw : 2 ≤ w) (hwz : w < z)
    (hwLog : 1 ≤ Real.log w) (hK : 1 ≤ Kd) (hP : ∀ p ∈ P, p.Prime)
    (hDens : (∏ p ∈ (highPart w P).filter (fun p : ℕ => w ≤ (p:ℝ)), (1-1/(p:ℝ))⁻¹)
      ≤ (Real.log z/Real.log w)*(1+Kd/Real.log w)) :
    (∏ q ∈ highPart w P, (1+refHit q)) ≤ Vprod (highPart w P)*((Real.log z/Real.log w)*(1+Kd))^2 := by
  classical
  let U := highPart w P
  have hU : ∀ q ∈ U, q.Prime := fun q hq => hP q (mem_highPart.mp hq).1
  have hv := Vprod_primes_pos U hU
  have hD : (Vprod U)⁻¹ ≤ (Real.log z/Real.log w)*(1+Kd/Real.log w) := by
    unfold Vprod
    rw [← Finset.prod_inv_distrib]
    have he : U.filter (fun p : ℕ => w ≤ (p:ℝ)) = U :=
      Finset.filter_true_of_mem fun q hq => (mem_highPart.mp hq).2.le
    rwa [he] at hDens
  let ratio := (Real.log z/Real.log w)*(1+Kd)
  have hratio : (Vprod U)⁻¹ ≤ ratio := by
    apply hD.trans
    have h := div_le_self (by linarith : 0 ≤ Kd) hwLog
    have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlogz (by linarith))
  have hp : (∏ q ∈ U, (1+refHit q)) ≤ (Vprod U)⁻¹ := by
    unfold Vprod
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod₀ (fun q _ => by linarith [(refHit_01 q).1])
    intro q hq
    have hrel : 0 < 1-refHit q := by
      have hh : (2:ℝ) ≤ q := by exact_mod_cast (hU q hq).two_le
      unfold refHit
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
    change 1+refHit q ≤ (1-refHit q)⁻¹
    rw [← one_div,le_div_iff₀ hrel]
    nlinarith only [sq_nonneg (refHit q)]
  calc
    _ ≤ (Vprod U)⁻¹ := hp
    _ = Vprod U*((Vprod U)⁻¹)^2 := by field_simp [hv.ne']
    _ ≤ Vprod U*ratio^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) hv.le

end E3.MS.Ref
