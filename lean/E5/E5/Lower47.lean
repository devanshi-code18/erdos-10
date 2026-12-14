import E5.Lower47Loss
import E5.Lower47Scales
import E5.Lower47Recip

/-!
# Theorem 4.7: the constant `32/9`

The construction counts odd integers that are not a prime plus exactly two powers of two.
In fact, the class used in the proof has no representation with *at most* two powers. Its
successors supply the even integers with no representation using at most three powers.
-/

namespace E5.Lower

open Finset

/-- Odd members of the exact two-power exception set. -/
noncomputable def oddExceptions47 (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => Odd n ∧ ¬ ∃ p a b : ℕ, p.Prime ∧ n = p + (2^a+2^b))

/-- Even members that require at least four powers, in the at-most convention. -/
noncomputable def evenExceptions47 (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => Even n ∧ ¬ Rep 3 n)

noncomputable def scale47 (x : ℝ) : ℝ :=
  (Real.log (Real.log (Real.log x))/Real.log (Real.log x))*Real.log x

lemma Cover47.survivors_le_odd (S : Cover47) (r : S.P → ℕ) :
    (S.survivors r).card ≤ (oddExceptions47 S.X).card := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨hcls,hno⟩ := Finset.mem_filter.mp hn
  have h31 := S.cls_31 r hcls
  have hx := ((S.cls_mem r).mp hcls).1
  unfold oddExceptions47
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx.le),⟨n/2,by omega⟩,?_⟩
  rintro ⟨p,a,b,hp,he⟩
  exact hno ⟨p,hp,[a,b],by simp,by simpa using he⟩

lemma Cover47.survivors_le_even (S : Cover47) (r : S.P → ℕ) :
    (S.survivors r).card ≤ (evenExceptions47 S.X).card := by
  classical
  refine card_le_card_of_injOn (·+1) ?_ (fun _ _ _ _ e => Nat.add_right_cancel e)
  intro n hn
  obtain ⟨hcls,hno⟩ := Finset.mem_filter.mp hn
  have h31 := S.cls_31 r hcls
  have hx := ((S.cls_mem r).mp hcls).1
  unfold evenExceptions47
  have hEven : Even (n+1) := ⟨(n+1)/2,by omega⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx),hEven,successor_not_rep n h31 hno⟩

lemma Supply47.items_recip_le (S : Supply47) : ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℕ,
    ∑ p ∈ S.items M, 1/(p:ℝ) ≤ B := by
  classical
  obtain ⟨B,hB,hR⟩ := S.recip_sum_le
  refine ⟨B,hB,fun M => ?_⟩
  unfold Supply47.items
  rw [sum_union (S.items_disjoint M)]
  unfold Supply47.firstItems Supply47.secondItems
  rw [sum_image (S.first_inj M),sum_image (S.second_inj M)]
  refine (add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))).trans (hR M)
  · exact filter_subset _ _
  · exact filter_subset_filter _ (filter_subset _ _)

private lemma lower47_using_supply (hBT : Erdos10.BrunTitchmarsh) (S : Supply47) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1/4:ℝ)*X*Real.exp (-(32/9+η)*scale47 X) ≤ ((oddExceptions47 X).card:ℝ) ∧
      (1/4:ℝ)*X*Real.exp (-(32/9+η)*scale47 X) ≤ ((evenExceptions47 X).card:ℝ) := by
  obtain ⟨B,hB,hR⟩ := S.items_recip_le
  obtain ⟨C,hC,hMass⟩ := S.item_mass_lower
  let R := Real.exp (2*(3/2+B))
  let A := max 1 (144*R/Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hAR : 144*R ≤ A*Real.log 2 := (div_le_iff₀ hlog2).1 (le_max_right _ _)
  obtain ⟨Xs,hs⟩ := lower47_scales hη hA hC
  obtain ⟨Xe,he⟩ := Cover47.exception_eventual
  refine ⟨max Xs (max Xe ⌈Real.exp 3⌉₊),fun X hX => ?_⟩
  have hXs : Xs ≤ X := (le_max_left _ _).trans hX
  have hXe : Xe ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : Real.exp 3 ≤ (X:ℝ) := Nat.ceil_le.mp (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hXp : 0 < (X:ℝ) := (Real.exp_pos _).trans_le hX3
  have hXp' : 0 < X := by exact_mod_cast hXp
  have hlogX : 3 ≤ Real.log (X:ℝ) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX3
  obtain ⟨_,hHlog,K,M,hK,hH,hM,hD,hsize,hsmall⟩ := hs X hXs
  obtain ⟨m,hm,hfloor,hrange⟩ := exists_dyadic_scale hK hH
  let L := Real.log (A*(K:ℝ))
  have hK1 : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hA hK1)
  have hD' : ((2*K+1:ℕ):ℝ)*(L+1) ≤ ∑ q ∈ S.items M, 1/(order47 q:ℝ) := by
    push_cast
    exact hD.trans (hMass M hM)
  obtain ⟨U,hUX,hUK,hUH,hUm,hUP,hUMass⟩ := S.pack47 X K M m L hL hm hrange hD'
  have hUK' : 1 ≤ U.K := by simpa [hUK] using hK
  have hUH' : 1 ≤ U.H := by rw [hUH]; omega
  have hHX : (U.H:ℝ) ≤ Real.log (U.X:ℝ)/Real.log 2 := by simpa only [hUH,hUX] using hHlog
  have hfloor' : U.K*2^U.m ≤ U.H := by simpa only [hUK,hUm,hUH] using hfloor
  have hW₀ := U.W0_log_le hUK' hfloor' hHX
  have hW₁ : Real.log (U.W₁:ℝ) ≤ (M:ℝ)^2 := S.items_log_prod_le M U.P hUP
  have hWt : Real.log (U.W:ℝ) ≤ Real.log 32+Real.log (X:ℝ)/K+(M:ℝ)^2 := by
    rw [U.W_log_split]
    rw [hUX,hUK] at hW₀
    linarith only [hW₀,hW₁]
  have hWu : Real.log (U.W:ℝ) ≤ (32/9+η)*scale47 X :=
    hWt.trans (by simpa only [scale47, mul_assoc] using hsize)
  have hWs : Real.log (U.W:ℝ) ≤ Real.log (U.X:ℝ)/3 := by simpa only [hUX] using hWt.trans hsmall
  have hratio : (U.W:ℝ)/Nat.totient U.W ≤ R := U.modulus_ratio_of_items B
    ((sum_le_sum_of_subset_of_nonneg hUP (fun _ _ _ => by positivity)).trans (hR M))
  have hUp : 0 < U.X := hUX.symm ▸ hXp'
  have hlogU : 3 ≤ Real.log (U.X:ℝ) := by simpa only [hUX] using hlogX
  have hE := he U (hUX.symm ▸ hXe) hHX hWs
  obtain ⟨r,hr,hrM⟩ := U.exists_missed_small A R hA hAR hratio hUK' hUH' hHX hUp (by linarith) hWs
    (by simpa only [hUK] using hUMass)
  have hN := U.count_survivors hBT r hr (U.W_two_le_X hUp hlogU hWs) hE hrM
  have hw : 0 < (U.W:ℝ) := by exact_mod_cast U.W_pos
  have hwe : (U.W:ℝ) ≤ Real.exp ((32/9+η)*scale47 X) := by
    rw [← Real.exp_log hw]
    exact Real.exp_le_exp.mpr hWu
  have hbound : (1/4:ℝ)*X*Real.exp (-(32/9+η)*scale47 X) ≤ (U.X:ℝ)/(4*U.W) := by
    rw [neg_mul,Real.exp_neg,hUX]
    calc
      _ = ((X:ℝ)/4)*(1/Real.exp ((32/9+η)*scale47 X)) := by ring
      _ ≤ ((X:ℝ)/4)*(1/(U.W:ℝ)) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hw hwe) (by positivity)
      _ = _ := by ring
  refine ⟨hbound.trans (hN.trans ?_),hbound.trans (hN.trans ?_)⟩
  · exact_mod_cast (by simpa only [hUX] using U.survivors_le_odd r : (U.survivors r).card ≤ (oddExceptions47 X).card)
  · exact_mod_cast (by simpa only [hUX] using U.survivors_le_even r : (U.survivors r).card ≤ (evenExceptions47 X).card)

/-- Monotonicity of `log X * logloglog X / loglog X` once `loglog X ≥ 1`. -/
lemma scale47_mono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) (h₀ : 1 ≤ Real.log (Real.log x)) :
    scale47 x ≤ scale47 y := by
  let u := Real.log x
  let v := Real.log y
  have huv : u ≤ v := Real.log_le_log (zero_lt_one.trans hx) h
  have hu : 0 < u := Real.log_pos hx
  have hv : 0 < v := hu.trans_le huv
  have hgu := Real.log_le_log hu huv
  have hlu : 0 < Real.log u := zero_lt_one.trans_le h₀
  have hlv : 0 < Real.log v := hlu.trans_le hgu
  have hxv : 1 ≤ v / u := (one_le_div hu).2 huv
  have hj := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at hj
  have haux : Real.log v ≤ (v/u)*Real.log u := by
    nlinarith only [hj,mul_nonneg (show 0≤v/u-1 by linarith) (show 0≤Real.log u-1 by linarith)]
  have hfrac : u/Real.log u ≤ v/Real.log v := by
    apply (div_le_div_iff₀ hlu hlv).2
    have hh := mul_le_mul_of_nonneg_left haux hu.le
    field_simp [hu.ne'] at hh
    nlinarith
  have hloglog := Real.log_le_log hlu hgu
  have hnon : 0 ≤ Real.log (Real.log u) := Real.log_nonneg h₀
  calc
    scale47 x = Real.log (Real.log u)*(u/Real.log u) := by unfold scale47 u; ring
    _ ≤ Real.log (Real.log v)*(v/Real.log v) := mul_le_mul hloglog hfrac (by positivity) (hnon.trans hloglog)
    _ = scale47 y := by unfold scale47 v; ring

end E5.Lower

namespace E5

open Lower

/-- The lower bounds of Theorem 4.7, with real cutoff and integer counts. -/
def Theorem47 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    c*x*Real.exp (-(32/9+η)*scale47 x) ≤ ((oddExceptions47 ⌊x⌋₊).card:ℝ) ∧
    c*x*Real.exp (-(32/9+η)*scale47 x) ≤ ((evenExceptions47 ⌊x⌋₊).card:ℝ)

/-- Theorem 4.7 (the `32/9` bound). The named inputs are Stewart's theorem, the two
inputs already used for Lemma 4.6, and Brun–Titchmarsh. -/
theorem thm_4_7 (hStewart : StewartCyclotomic) (hHong : HongIneq) (hSchinzel : Schinzel)
    (hBT : Erdos10.BrunTitchmarsh) : Theorem47 := by
  intro η hη
  obtain ⟨S⟩ := supply47_of_inputs hStewart hHong hSchinzel
  obtain ⟨X₀,hX₀⟩ := lower47_using_supply hBT S hη
  let N := max X₀ ⌈Real.exp (Real.exp 1)⌉₊
  refine ⟨1/8,by norm_num,max 2 (N:ℝ),fun x hx => ?_⟩
  let X := ⌊x⌋₊
  have hx2 : (2:ℝ) ≤ x := (le_max_left _ _).trans hx
  have hN : N ≤ X := Nat.le_floor ((le_max_right _ _).trans hx)
  have hXbase : X₀ ≤ X := (le_max_left _ _).trans hN
  have he : Real.exp (Real.exp 1) ≤ (X:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hN)
  have hle : (X:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hX1 : (1:ℝ) < X := by
    have h : 1 < Real.exp (Real.exp 1) := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (Real.exp_pos _)
    exact h.trans_le he
  have hflo : x/2 ≤ (X:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hlog : Real.exp 1 ≤ Real.log (X:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  have hloglog : 1 ≤ Real.log (Real.log (X:ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog
  have hscale := scale47_mono hX1 hle hloglog
  have hxy : (1/8:ℝ)*x*Real.exp (-(32/9+η)*scale47 x) ≤
      (1/4:ℝ)*X*Real.exp (-(32/9+η)*scale47 X) := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hscale (by linarith : -(32/9+η) ≤ 0))
    exact mul_le_mul (by linarith only [hflo]) he (Real.exp_pos _).le (by positivity)
  exact ⟨hxy.trans (hX₀ X hXbase).1,hxy.trans (hX₀ X hXbase).2⟩

end E5
