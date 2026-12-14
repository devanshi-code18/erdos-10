import E6.SignedPNT
import E6.SignedMinor
import E6.SignedTupleSingularAverage

/-! # Comparing the single full digit length with the shortened length -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond
open scoped Classical Topology
noncomputable section

lemma bitLength_le_LL (X : ℝ) : bitLength X ≤ LL X :=
  Nat.floor_le_floor (sub_le_self _ (Real.sqrt_nonneg _))

lemma tendsto_LL_witness : Tendsto LL atTop atTop := by
  exact tendsto_atTop_mono' _ (Eventually.of_forall bitLength_le_LL) tendsto_bitLength_atTop

lemma tendsto_LL_real : Tendsto (fun X => (LL X:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_LL_witness

lemma bitLength_div_LL : Tendsto (fun X : ℝ => (bitLength X:ℝ)/(LL X:ℝ)) atTop (nhds 1) := by
  have h := (tendsto_order.1 bitLength_ratio).1
  have h₇ : ∀ᶠ X : ℝ in atTop, 0 < Real.logb 2 X := (eventually_logb_ge 1).mono (fun X hx=>by
    have hh : (1:ℝ)≤Real.logb 2 X := by simpa using hx.1
    linarith)
  apply tendsto_order.2
  constructor
  · intro d hd
    filter_upwards [h d hd,eventually_bitLength_pos,h₇] with X hX hL hlog
    have hLL : (0:ℝ)<LL X := by exact_mod_cast (hL.trans_le (bitLength_le_LL X))
    have hf : (LL X:ℝ)≤Real.logb 2 X := Nat.floor_le hlog.le
    exact hX.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLL hf)
  · intro d hd
    filter_upwards [eventually_bitLength_pos] with X hL
    have hLL : (0:ℝ)<LL X := by exact_mod_cast (hL.trans_le (bitLength_le_LL X))
    apply lt_of_le_of_lt _ hd
    exact (div_le_iff₀ hLL).2 (by simpa using (show (bitLength X:ℝ)≤(LL X:ℝ) by exact_mod_cast bitLength_le_LL X))

lemma tendsto_logb_div_LL : Tendsto (fun X : ℝ => Real.logb 2 X / (LL X:ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun X : ℝ => (LL X:ℝ) / Real.logb 2 X) atTop (nhds 1) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      have h := (tendsto_order.1 bitLength_ratio).1 b hb
      filter_upwards [h,eventually_logb_ge 1] with X h hX
      exact h.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast bitLength_le_LL X) (by linarith))
    · intro b hb
      filter_upwards [eventually_logb_ge 1] with X hX
      have hlog : 0<Real.logb 2 X := by
        have hh : (1:ℝ)≤Real.logb 2 X := by simpa using hX.1
        linarith
      exact lt_of_le_of_lt ((div_le_iff₀ hlog).2 (by simpa [LL] using Nat.floor_le hlog.le)) hb
  simpa only [inv_div,inv_one] using h1.inv₀ (by norm_num)

lemma tendsto_full_log_div_length : Tendsto (fun X : ℝ => Real.log X / (LL X:ℝ)) atTop (nhds (Real.log 2)) := by
  have h := (tendsto_const_nhds (x := Real.log 2)).mul tendsto_logb_div_LL
  simp only [mul_one] at h
  apply h.congr
  intro X
  rw [Real.logb]
  by_cases hn : (LL X:ℝ)=0
  · simp [hn]
  · field_simp [hn,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

lemma full_length_pos : ∀ᶠ X : ℝ in atTop, 0<LL X :=
  eventually_bitLength_pos.mono (fun _ h => h.trans_le (bitLength_le_LL _))

lemma norm_dyadic_sub_of_le {M N : ℕ} (hM : 0<M) (hMN : M≤N) (α : ℝ) :
    ‖dyadic N α-dyadic M α‖≤2*((N-M:ℕ):ℝ)/(N:ℝ) := by
  let f (j : ℕ) : ℂ := phase ((2^(j+1):ℕ)*α)
  let A := ∑ j∈range M,f j
  let D := ∑ j∈range (N-M),f (M+j)
  have hD : ‖D‖≤((N-M:ℕ):ℝ) := by
    unfold D
    refine (norm_sum_le _ _).trans ?_
    simp [f,phase_eq_ex',norm_ex]
  have hA : ‖A‖≤(M:ℝ) := by
    unfold A
    refine (norm_sum_le _ _).trans ?_
    simp [f,phase_eq_ex',norm_ex]
  have hN : (0:ℝ)<N := by exact_mod_cast hM.trans_le hMN
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hNC : (N:ℂ)≠0 := by exact_mod_cast (hM.trans_le hMN).ne'
  have hMC : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
  have hsum : (∑ j∈range N,f j)=A+D := by
    conv_lhs => rw [← Nat.add_sub_of_le hMN, Finset.sum_range_add]
  unfold dyadic
  change ‖(∑ j∈range N,f j)/(N:ℂ)-A/(M:ℂ)‖≤_
  rw [hsum]
  have hh : (A+D)/(N:ℂ)-A/(M:ℂ)=D/(N:ℂ)-(A/(M:ℂ))*(((N-M:ℕ):ℂ)/(N:ℂ)) := by
    rw [Nat.cast_sub hMN]
    field_simp [hNC,hMC] <;> ring
  rw [hh]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,norm_div,Complex.norm_natCast]
  have hA1 : ‖A‖/(M:ℝ)≤1 := (div_le_iff₀ hm).2 (by simpa using hA)
  have hD1 := div_le_div_of_nonneg_right hD hN.le
  have hF := mul_le_mul_of_nonneg_right hA1 (show 0≤((N-M:ℕ):ℝ)/(N:ℝ) by positivity)
  linarith only [hD1,hF,show 2*((N-M:ℕ):ℝ)/(N:ℝ)=2*(((N-M:ℕ):ℝ)/(N:ℝ)) by ring]

lemma shortened_radius_slack : ∀ η>0, ∀ᶠ X : ℝ in atTop, ∀ α : ℝ,
    ‖dyadic (bitLength X) α-dyadic (LL X) α‖≤η := by
  intro η he
  have hh := (tendsto_order.1 bitLength_div_LL).1 (1-η/2) (by linarith)
  filter_upwards [hh,eventually_bitLength_pos] with X hh hL
  intro α
  have hN : (0:ℝ)<LL X := by exact_mod_cast hL.trans_le (bitLength_le_LL X)
  have h := norm_dyadic_sub_of_le hL (bitLength_le_LL X) α
  rw [norm_sub_rev] at h
  refine h.trans ?_
  calc
    _ = 2*(1-(bitLength X:ℝ)/(LL X:ℝ)) := by
      rw [Nat.cast_sub (bitLength_le_LL X)]
      field_simp [hN.ne'] <;> ring
    _ ≤ η := by linarith only [hh]

end
end Erdos10.Explicit.Signed
