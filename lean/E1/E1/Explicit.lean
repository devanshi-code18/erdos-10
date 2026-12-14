module
public import E1.DivisorMoment
@[expose] public section

open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Explicit envelope for `exp(A₁(2^{j+1}))-1`, with the small values treated
separately. Indices `b` represent `j=b+1`, to avoid a zero term. -/
def explicitEnvelopeQ (b : ℕ) : ℚ :=
  if b=0 then 3 else if b=1 then 4 else (119/25:ℚ)*(b+1)+16

def explicitEnvelope (b : ℕ) : ℝ := (explicitEnvelopeQ b:ℝ)

def forestSeriesQ (k b : ℕ) : ℚ :=
  explicitEnvelopeQ b / 2^(b+1) * (1 - (1:ℚ)/2^(b+3))^(2*(k-1))

def fourierSeries (k b : ℕ) : ℝ :=
  explicitEnvelope b / 2^(b+1) * (1 - (1:ℝ)/2^(b+3))^(2*(k-1))

private lemma env_nonneg (b : ℕ) : 0≤explicitEnvelope b := by
  unfold explicitEnvelope explicitEnvelopeQ
  split_ifs <;> positivity

private lemma env_le (b : ℕ) : explicitEnvelope b ≤ (119/25:ℝ)*((b:ℝ)+1)+16 := by
  unfold explicitEnvelope explicitEnvelopeQ
  split_ifs with h h' <;> subst_vars <;> norm_num

private lemma kernel_nonneg (b : ℕ) : 0≤1-(1:ℝ)/2^(b+3) := by
  apply sub_nonneg.mpr
  apply (div_le_one (show 0<(2:ℝ)^(b+3) by positivity)).mpr
  exact one_le_pow₀ (by norm_num)

private lemma kernel_le_one (b : ℕ) : 1-(1:ℝ)/2^(b+3)≤1 := sub_le_self _ (by positivity)

lemma series_nonneg (k b : ℕ) : 0≤fourierSeries k b := by
  unfold fourierSeries
  exact mul_nonneg (div_nonneg (env_nonneg b) (by positivity)) (pow_nonneg (kernel_nonneg b) _)

private lemma inv_pow_half (n : ℕ) : ((2:ℝ)^n)⁻¹ = (1/2:ℝ)^n := by rw [← inv_pow,one_div]

private lemma summable_envelope : Summable (fun b : ℕ => ((119/25:ℝ)*((b:ℝ)+1)+16)/(2:ℝ)^(b+1)) := by
  have hn : ‖(1/2:ℝ)‖<1 := by norm_num
  have hl := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (119/50:ℝ)
  have hc := (summable_geometric_of_norm_lt_one hn).mul_left (519/50:ℝ)
  convert hl.add hc using 1
  ext b
  rw [div_eq_mul_inv,inv_pow_half,pow_succ]
  rw [pow_one]
  ring

lemma series_summable (k : ℕ) : Summable (fourierSeries k) := by
  refine Summable.of_nonneg_of_le (series_nonneg k) (fun b => ?_) summable_envelope
  unfold fourierSeries
  have hpow := pow_le_one₀ (kernel_nonneg b) (kernel_le_one b) (n:=2*(k-1))
  exact (mul_le_of_le_one_right (div_nonneg (env_nonneg b) (by positivity)) hpow).trans
    (div_le_div_of_nonneg_right (env_le b) (by positivity))

private lemma series_antitone : Antitone (fun k : ℕ => ∑' b,fourierSeries k b) := by
  intro k k' hk
  refine Summable.tsum_le_tsum (fun b => ?_) (series_summable k') (series_summable k)
  unfold fourierSeries
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (env_nonneg b) (by positivity))
  exact pow_le_pow_of_le_one (kernel_nonneg b) (kernel_le_one b) (by omega)

private lemma log_two_ge : (2/3:ℝ)≤Real.log 2 := by
  have h := Real.exp_one_lt_d9
  have h₂ : Real.exp (2:ℝ) < 8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have ha : Real.exp 1 < (14/5:ℝ) := h.trans (by norm_num)
    have hb := mul_lt_mul_of_pos_right ha (Real.exp_pos 1)
    nlinarith only [hb,mul_lt_mul_of_pos_left ha (show 0<(14/5:ℝ) by norm_num)]
  have hh := Real.log_lt_log (Real.exp_pos _) h₂
  rw [Real.log_exp,show (8:ℝ)=2^3 by norm_num,Real.log_pow] at hh
  norm_num at hh
  linarith

private lemma log_floor_ge {k : ℕ} (hk : 0<k) : (2/3:ℝ)*(Nat.log 2 k:ℝ) ≤ Real.log (k:ℝ) := by
  have hh := Real.log_le_log (show 0<(2:ℝ)^(Nat.log 2 k) by positivity)
    (show (2:ℝ)^(Nat.log 2 k)≤(k:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hk.ne')
  rw [Real.log_pow] at hh
  exact (mul_comm (2/3:ℝ) _ ▸ mul_le_mul_of_nonneg_left log_two_ge (by positivity : 0≤(Nat.log 2 k:ℝ))).trans hh

private lemma geometric_first : (∑' n : ℕ, (n:ℝ)*(1/2:ℝ)^n) = 2 := by
  have h := tsum_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2:ℝ)‖<1)
  norm_num [Finset.sum_range_succ,Nat.stirlingSecond] at h ⊢
  exact h

private lemma geometric_zero : (∑' n : ℕ, (1/2:ℝ)^n) = 2 := by
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]
  norm_num

private lemma envelope_tail (J : ℕ) :
    (∑' b : ℕ, ((119/25:ℝ)*(((b+J:ℕ):ℝ)+1)+16)/(2:ℝ)^(b+J+1)) =
      (1/2:ℝ)^(J+1)*( (119/25:ℝ)*(2*(J:ℝ)+4)+32) := by
  have hn : ‖(1/2:ℝ)‖<1 := by norm_num
  have hl : Summable (fun b : ℕ => (b:ℝ)*(1/2:ℝ)^b) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hc := summable_geometric_of_norm_lt_one hn
  have h (b : ℕ) : ((119/25:ℝ)*(((b+J:ℕ):ℝ)+1)+16)/(2:ℝ)^(b+J+1) =
      (1/2:ℝ)^(J+1)*((119/25:ℝ)*((b:ℝ)*(1/2:ℝ)^b) +
        ((119/25:ℝ)*((J:ℝ)+1)+16)*(1/2:ℝ)^b) := by
    rw [div_eq_mul_inv,inv_pow_half,show b+J+1=b+(J+1) by omega,pow_add,Nat.cast_add]
    ring
  simp_rw [h,tsum_mul_left]
  rw [Summable.tsum_add (hl.mul_left _) (hc.mul_left _),tsum_mul_left,tsum_mul_left,geometric_first,geometric_zero]
  ring

private lemma rational_cast_series (k b : ℕ) : (forestSeriesQ k b:ℝ) = fourierSeries k b := by
  simp [forestSeriesQ,fourierSeries,explicitEnvelope]

private def prefixCert (k : ℕ) : ℚ := (∑ b∈range 12,forestSeriesQ k b) + (1/2:ℚ)^13*((119/25:ℚ)*28+32)

private lemma series_le_cert (k : ℕ) : (∑' b,fourierSeries k b) ≤ (prefixCert k:ℝ) := by
  have h := (series_summable k).sum_add_tsum_nat_add 12
  rw [← h]
  unfold prefixCert
  push_cast
  simp_rw [rational_cast_series]
  apply add_le_add_right
  have hz := envelope_tail 12
  norm_num at hz ⊢
  rw [← hz]
  refine Summable.tsum_le_tsum (fun b => ?_) ((summable_nat_add_iff 12).mpr (series_summable k))
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using (summable_nat_add_iff 12).mpr summable_envelope)
  unfold fourierSeries
  exact (mul_le_of_le_one_right (div_nonneg (env_nonneg _) (by positivity))
    (pow_le_one₀ (kernel_nonneg _) (kernel_le_one _) (n:=2*(k-1)))).trans
    (div_le_div_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_ofNat] using env_le (b+12)) (by positivity))

private lemma finite_certificates : prefixCert 10≤(114/15:ℚ) ∧ prefixCert 16≤(152/23:ℚ) ∧
    prefixCert 24≤(152/31:ℚ) ∧ prefixCert 32≤(190/47:ℚ) ∧ prefixCert 48≤(190/63:ℚ) := by
  decide +kernel

private lemma fourierSeries_small_k {k : ℕ} (hk : 10≤k) (hk' : k<64) :
    (∑' b,fourierSeries k b) ≤ 57*Real.log k/(k:ℝ) := by
  have hk0 : 0<k := by omega
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk0
  have hLog := log_floor_ge hk0
  obtain ⟨h10,h16,h24,h32,h48⟩ := finite_certificates
  have hCase (a b m : ℕ) (ha : a≤k) (hb : k≤b) (hm : 2^m≤k)
      (hC : prefixCert a≤(38:ℚ)*m/b) :
      (∑' b,fourierSeries k b) ≤ 57*Real.log k/(k:ℝ) := by
    have hCast : (prefixCert a:ℝ) ≤ (38:ℝ)*m/b := by
      have h := (Rat.cast_le (K := ℝ)).mpr hC
      simpa using h
    have hm₀ := (Nat.le_log_iff_pow_le (by decide : 1<2) hk0.ne').mpr hm
    have hm' : (m:ℝ)≤Nat.log 2 k := by exact_mod_cast hm₀
    have hb' : (k:ℝ)≤b := by exact_mod_cast hb
    have h38 : (38:ℝ)*m ≤ 57*Real.log k := by linarith only [hLog,hm']
    exact (series_antitone ha).trans ((series_le_cert a).trans (hCast.trans
      ((div_le_div_of_nonneg_left (by positivity) hkR hb').trans (div_le_div_of_nonneg_right h38 hkR.le))))
  by_cases h1 : k≤15
  · apply hCase 10 15 3 hk h1 (by omega); exact_mod_cast h10
  by_cases h2 : k≤23
  · apply hCase 16 23 4 (by omega) h2 (by omega); exact_mod_cast h16
  by_cases h3 : k≤31
  · apply hCase 24 31 4 (by omega) h3 (by omega); exact_mod_cast h24
  by_cases h4 : k≤47
  · apply hCase 32 47 5 (by omega) h4 (by omega); exact_mod_cast h32
  · apply hCase 48 63 5 (by omega) (by omega) (by omega); exact_mod_cast h48

private def shape (k b : ℕ) : ℝ := Real.exp (-((k:ℝ)-1)/(2:ℝ)^(b+2))
private def invDyad (b : ℕ) : ℝ := 1/(2:ℝ)^(b+1)

private lemma shape_le_one (k b : ℕ) (hk : 1≤k) : shape k b≤1 := by
  have h : (1:ℝ)≤k := by exact_mod_cast hk
  have h₀ : -((k:ℝ)-1)/(2:ℝ)^(b+2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simpa only [shape,Real.exp_zero] using Real.exp_le_exp.mpr h₀

private lemma tilt_to_shape (k b : ℕ) (hk : 1≤k) :
    (1-(1:ℝ)/2^(b+3))^(2*(k-1)) ≤ shape k b := by
  let y : ℝ := 1/2^(b+3)
  have h : 1-y≤Real.exp (-y) := by simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-y)
  change (1-y)^(2*(k-1))≤_
  refine (pow_le_pow_left₀ (kernel_nonneg b) h _).trans_eq ?_
  rw [←Real.exp_nat_mul,shape,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_two]
  congr 1
  dsimp [y]
  rw [show b+3=(b+2)+1 by omega,pow_succ]
  field_simp

private lemma base_summable (k : ℕ) (hk : 1≤k) : Summable (fun b => invDyad b*shape k b) := by
  have hGeom : Summable invDyad := by
    have h := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left (1/2:ℝ)
    convert h using 1
    funext b
    rw [invDyad,one_div,inv_pow_half,pow_succ']
  apply Summable.of_nonneg_of_le (fun b => mul_nonneg (by unfold invDyad; positivity) (Real.exp_pos _).le) _ hGeom
  intro b
  exact mul_le_of_le_one_right (by unfold invDyad; positivity) (shape_le_one k b hk)

private lemma shape_succ (k b : ℕ) :
    shape k (b+1) = shape k b*Real.exp (((k:ℝ)-1)/(2:ℝ)^(b+3)) := by
  unfold shape
  rw [←Real.exp_add]
  congr 1
  have hh : b+1+2=(b+2)+1 := by omega
  have hh' : b+3=(b+2)+1 := by omega
  rw [hh,hh',pow_succ]
  field_simp
  ring

private lemma base_sum_le {k : ℕ} (hk : 2≤k) : (∑' b,invDyad b*shape k b) ≤ 4/((k:ℝ)-1) := by
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hpos : 0< (k:ℝ)-1 := by linarith
  have hStep (b : ℕ) : invDyad b*shape k b ≤ (4/((k:ℝ)-1))*(shape k (b+1)-shape k b) := by
    rw [shape_succ]
    have h := Real.add_one_le_exp (((k:ℝ)-1)/(2:ℝ)^(b+3))
    have h' : shape k b*(((k:ℝ)-1)/(2:ℝ)^(b+3)) ≤ shape k b * Real.exp (((k:ℝ)-1)/(2:ℝ)^(b+3))-shape k b := by
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ shape k b from (Real.exp_pos _).le)
      linarith only [hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by positivity))
    apply le_of_eq
    unfold invDyad
    rw [show b+3=(b+1)+2 by omega,pow_add]
    field_simp
    ring
  apply (base_summable k (by omega : 1≤k)).tsum_le_of_sum_le
  intro s
  let T := s.sup id + 1
  have hSub : s ⊆ Finset.range T := fun b hb => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hb))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => mul_nonneg (by unfold invDyad; positivity) (Real.exp_pos _).le)).trans ?_
  refine (Finset.sum_le_sum (fun b _ => hStep b)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_range_sub (f:=shape k)]
  apply mul_le_of_le_one_right (by positivity)
  linarith only [shape_le_one k T (by omega),show 0 ≤ shape k 0 from Real.exp_nonneg _]

private def excess (A b : ℕ) : ℝ := ((b+1-A:ℕ):ℝ)*invDyad b

private lemma excess_summable_sum (A : ℕ) (_hA : 1≤A) : Summable (excess A) ∧ (∑' b,excess A b)=2*(1/2:ℝ)^A := by
  have hn : ‖(1/2:ℝ)‖<1 := by norm_num
  have hl : Summable (fun b : ℕ => (b:ℝ)*(1/2:ℝ)^b) := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hc := summable_geometric_of_norm_lt_one hn
  have hShift (b : ℕ) : excess A (b+A) = (1/2:ℝ)^(A+1) * ((b:ℝ)*(1/2:ℝ)^b+(1/2:ℝ)^b) := by
    unfold excess invDyad
    rw [show b+A+1-A=b+1 by omega,Nat.cast_succ,mul_one_div,div_eq_mul_inv,inv_pow_half,
      show b+A+1=b+(A+1) by omega,pow_add]
    ring
  have hs : Summable (excess A) := (summable_nat_add_iff A).mp
    (((hl.add hc).mul_left ((1/2:ℝ)^(A+1))).congr (fun b => (hShift b).symm))
  refine ⟨hs,?_⟩
  rw [←hs.sum_add_tsum_nat_add A]
  have hZero : (∑ b∈Finset.range A,excess A b)=0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have hh := Finset.mem_range.mp hb
    have h : b+1-A=0 := by omega
    simp [excess,h]
  rw [hZero,zero_add]
  simp_rw [hShift,tsum_mul_left]
  rw [Summable.tsum_add hl hc,geometric_first,geometric_zero,pow_succ]
  ring

private lemma fourierSeries_large_k {k : ℕ} (hk : 64≤k) :
    (∑' b,fourierSeries k b) ≤ 57*Real.log k/(k:ℝ) := by
  let A := Nat.log 2 (k-1)+2
  let c := (119/25:ℝ)
  let D := c*(A:ℝ)+16
  let X := (k:ℝ)-1
  have hk' : (64:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<k := by omega
  have hx : 0<X := by dsimp [X]; linarith
  have hE := excess_summable_sum A (by dsimp [A]; omega)
  have hB := base_summable k (by omega : 1≤k)
  have hUpper (b : ℕ) : fourierSeries k b ≤ D*(invDyad b*shape k b)+c*excess A b := by
    have hEnv : explicitEnvelope b ≤ D+c*((b+1-A:ℕ):ℝ) := by
      refine (env_le b).trans ?_
      have hb : (b:ℝ)+1 ≤ (A:ℝ)+((b+1-A:ℕ):ℝ) := by
        exact_mod_cast (show b+1≤A+(b+1-A) by omega)
      dsimp [D,c]
      linarith only [hb]
    have h : fourierSeries k b ≤ explicitEnvelope b * (invDyad b*shape k b) := by
      unfold fourierSeries invDyad
      rw [←mul_assoc,show explicitEnvelope b*(1/(2:ℝ)^(b+1))=explicitEnvelope b/(2:ℝ)^(b+1) by ring]
      have hn : 0≤explicitEnvelope b/(2:ℝ)^(b+1) := div_nonneg (env_nonneg b) (by positivity)
      exact mul_le_mul_of_nonneg_left (tilt_to_shape k b (by omega)) hn
    have hNon : 0 ≤ invDyad b*shape k b := mul_nonneg (by unfold invDyad; positivity) (Real.exp_nonneg _)
    refine h.trans ((mul_le_mul_of_nonneg_right hEnv hNon).trans ?_)
    simp only [add_mul]
    apply add_le_add_right
    unfold excess
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_of_le_one_right (by unfold invDyad; positivity) (shape_le_one k b (by omega))
  have hSum := Summable.tsum_le_tsum hUpper (series_summable k) ((hB.mul_left D).add (hE.1.mul_left c))
  rw [Summable.tsum_add (hB.mul_left D) (hE.1.mul_left c),tsum_mul_left,tsum_mul_left,hE.2] at hSum
  have hA : (A:ℝ) ≤ (3/2:ℝ)*Real.log k+2 := by
    have h := log_floor_ge (show 0<k-1 by omega)
    have hK1 : (0:ℝ)<((k-1:ℕ):ℝ) := by exact_mod_cast (show 0<k-1 by omega)
    have h' : Real.log ((k-1:ℕ):ℝ)≤Real.log k := Real.log_le_log hK1 (by exact_mod_cast Nat.sub_le k 1)
    dsimp [A]
    push_cast
    linarith only [h,h']
  have hTail : 2*(1/2:ℝ)^A≤1/X := by
    rw [←inv_pow_half]
    have h : (k-1:ℕ) < 2^(Nat.log 2 (k-1)).succ := Nat.lt_pow_succ_log_self (by decide) _
    have h' : 2*X ≤ (2:ℝ)^A := by
      dsimp [A,X]
      rw [show Nat.log 2 (k-1)+2=(Nat.log 2 (k-1)).succ+1 by omega,pow_succ]
      have hh : ((k-1:ℕ):ℝ)≤(2:ℝ)^(Nat.log 2 (k-1)).succ := by exact_mod_cast h.le
      rw [Nat.cast_sub (show 1≤k by omega)] at hh
      norm_num at hh
      linarith only [hh]
    rw [←one_div, mul_one_div]
    exact (div_le_div_iff₀ (by positivity) hx).mpr (by linarith only [h'])
  have hD : 0≤D := by dsimp [D,c]; positivity
  have hCoeff : D ≤ c*((3/2:ℝ)*Real.log k+2)+16 := by
    dsimp [D,c]
    linarith only [hA]
  have hLog : 4≤Real.log k := by
    have h := log_floor_ge hk0
    have hh := (Nat.le_log_iff_pow_le (by decide : 1<2) hk0.ne').mpr (show 2^6≤k by exact hk)
    have hh' : (6:ℝ)≤Nat.log 2 k := by exact_mod_cast hh
    linarith only [h,hh']
  have hRatio : (63/64:ℝ)*(k:ℝ) ≤ X := by dsimp [X]; linarith only [hk']
  have hJ : (114/4:ℝ)*Real.log k + (2671/25:ℝ) ≤ (57*Real.log k)*(63/64:ℝ) := by
    linarith only [hLog]
  have hs1 := mul_le_mul_of_nonneg_left (base_sum_le (show 2≤k by omega)) hD
  have hs2 := mul_le_mul_of_nonneg_left hTail (show 0≤c by dsimp [c]; norm_num)
  have hs3 := mul_le_mul_of_nonneg_right hCoeff (show 0≤4/X by positivity)
  refine hSum.trans ((add_le_add hs1 hs2).trans ((add_le_add_left hs3 _).trans ?_))
  have hNum : (c*((3/2:ℝ)*Real.log k+2)+16)*(4/X)+c*(1/X) =
      ((714/25:ℝ)*Real.log k+(2671/25:ℝ))/X := by dsimp [c]; ring
  rw [hNum]
  have hNumLe : (714/25:ℝ)*Real.log k+(2671/25:ℝ) ≤ (57*Real.log k)*(63/64:ℝ) := by
    linarith only [hLog]
  refine (div_le_div_of_nonneg_right hNumLe hx.le).trans ?_
  apply (div_le_div_iff₀ hx (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hRatio (show 0≤57*Real.log k by linarith)
  linarith only [h]

/-- Certified all-k series bound with the stronger Fourier gap. This is the
numeric series step of Theorem E, independent of the prime factor envelope. -/
theorem fourier_series_le_57 {k : ℕ} (hk : 10≤k) : (∑' b,fourierSeries k b)≤57*Real.log k/(k:ℝ) := by
  by_cases h : k<64
  · exact fourierSeries_small_k hk h
  · exact fourierSeries_large_k (by omega)

end Erdos10.E1
