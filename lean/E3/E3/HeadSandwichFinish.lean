import E3.HeadSandwichMain
import E3.HeadDimOneBox
import E3.HeadSandwichScales

/-!
# Box form of the head sandwich and dimension-one head estimates

The main theorem keeps the shared `MS.HeadBox` statement unchanged. The analytic inputs are
finite moment and mixed-tail estimates, the DNF fooling bound, the prime-field subgroup sum
bound, and Brun–Titchmarsh for the touching cost.
-/

namespace E3.HeadSandwich

open Finset

/-- Thresholds for the coefficient, modulus, and additive error scales. -/
def HeadScales : Prop :=
  ∀ (K r Z₀ : ℕ) (c a A₁ θ C_B : ℝ), 0 < c → c < 1/3 → 0 < a → a < 1/2 → 1 ≤ A₁ → 0 < θ → 0 < C_B →
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
      let Z := ⌊MS.Z1 c H⌋₊
      Z₀ ≤ Z ∧ HeadScalesAt K H r Z c a A₁ θ (Real.exp (C_B * Real.log Z^3)) ∧
      2 ≤ Real.log H ∧ 1 / MS.Z1 c H ≤ Real.log H^(-8:ℝ)

lemma headBox_of_scales (hScales : HeadScales) (hSandwich : QuantHeadSandwich)
    (hBGK : BGKPrime) (hTW : TouchWeight) (hMixed : MS.MixedTail)
    (hMoments : MS.CompleteMoments) : MS.HeadBox := by
  intro c a b η ω hc hc₁ ha ha₁ hb hη hη₁ hω hω₁ r
  have hb0 : 0 < b := by linarith
  have hη2 : η < 1 := by
    have h := (lt_div_iff₀ (show 0 < 4*b by positivity)).1 hη₁
    by_contra! he
    nlinarith [mul_nonneg (show 0 ≤ η-1 by linarith) (show 0 ≤ b by linarith)]
  obtain ⟨K_F, hF⟩ := fibreHit_upper_gamma hBGK (show 0 < 1/(2*b:ℝ) by positivity)
  obtain ⟨K_M, hM⟩ := hMoments c a b hc hc₁ ha ha₁ hb
  obtain ⟨K_T, hT⟩ := hMixed c a b η ω hc hc₁ ha ha₁ hb hη hη₁ hω hω₁ r ((r:ℝ)+3)
  obtain ⟨C_T, hCT, H_T, hTouch⟩ := MS.touchedHead_weight_le hTW (c' := c) (b := b) (η := η)
    (by linarith) (by linarith) hη.le
  refine ⟨max K_F (max K_M K_T), ?_⟩
  intro K hK hKe
  obtain ⟨C_F, hCF, hFib⟩ := hF K ((le_max_left _ _).trans hK)
  obtain ⟨C_M, hCM, hMom⟩ := hM K ((le_max_left K_M K_T).trans ((le_max_right _ _).trans hK)) hKe
  obtain ⟨H_M,hMom⟩ := hMom η hη hη2
  obtain ⟨θ,hθ,hMix⟩ := hT K ((le_max_right K_M K_T).trans ((le_max_right _ _).trans hK)) hKe
  obtain ⟨C_B,hCB,Z₀,hSand⟩ := hSandwich K
  refine ⟨8 * Real.exp (C_F / Real.log 2) + C_M*C_T, by positivity, fun A₁ hA₁ => ?_⟩
  obtain ⟨H_mix,hMix⟩ := hMix A₁ hA₁
  obtain ⟨H_sc,hScale⟩ := hScales K r Z₀ c a A₁ θ C_B hc hc₁ ha ha₁ hA₁ hθ (by linarith)
  refine ⟨max H_mix (max H_sc (max H_M H_T)), fun H hH P₀ Q t tJ hP hQ => ?_⟩
  have hHm := ((le_max_left H_M H_T).trans ((le_max_right H_sc _).trans (le_max_right H_mix _))).trans hH
  have hHt := ((le_max_right H_M H_T).trans ((le_max_right H_sc _).trans (le_max_right H_mix _))).trans hH
  have hHs := ((le_max_left H_sc _).trans (le_max_right H_mix _)).trans hH
  obtain ⟨hZ,hSc,_,_⟩ := hScale H hHs
  refine headBox_at ha₁ hb hA₁ hCB hCF hCM hCT hFib hSc (hSand _ hZ) P₀ Q t tJ hP
    (fun p hp => Nat.le_floor (hP p hp).2.2) hQ ?_ ?_ ?_
  · intro S hs hl p hp
    exact (hMom H hHm P₀ Q t hP hQ).2.1 S hs hl.1 p hp
  · intro S hs
    exact hTouch H hHt P₀ S hP (fun q hq => hQ q (hs hq))
  · intro S hs hl J hJ hJ' Mv bv hMv hn
    exact (hMix H ((le_max_left _ _).trans hH) Q S J t tJ Mv bv hQ hs hl hJ hJ' hMv).1 hn

/-- Explicit box approximation obtained by transporting the two members of the head bracket. -/
lemma head_only_error {K H E Z : ℕ} {C κ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hE : κ*(H:ℝ) ≤ E)
    (P : Finset ℕ) (t : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hZ : 0 < Z) {D : ℕ} (hD : (D:ℝ) ≤ Real.exp (C * Real.log Z^3))
    (F : HeadBracket K (lcmOrd P) P t D (Real.exp (C * Real.log Z^3)) (4/Z)) :
    |boxMean K E (avoidI P t) - headProb K P t| ≤
      4/(Z:ℝ) + (2*(K:ℝ)/κ)*(Real.exp (C * Real.log Z^3))^2/H := by
  let M := lcmOrd P
  let B := Real.exp (C * Real.log Z^3)
  let τ := (2*(K:ℝ)/κ)*B^2/H
  have hM : 0 < M := lcmOrd_pos P hP
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hκH : 0 < κ*(H:ℝ) := mul_pos hκ hH0
  have hE0 : (0:ℝ) < E := hκH.trans_le hE
  have hE' : 0 < E := by exact_mod_cast hE0
  have hn : B * (2*(K:ℝ)*((D*1:ℕ):ℝ)/E) ≤ τ := by
    have hK0 : (0:ℝ) ≤ K := by positivity
    have hB : 0 ≤ B := by positivity
    have hm : B*(D:ℝ) ≤ B^2 := by nlinarith only [mul_le_mul_of_nonneg_left hD hB]
    have hm' : (2:ℝ)*K*(B*(D:ℝ)) ≤ 2*K*B^2 := mul_le_mul_of_nonneg_left hm (by positivity)
    calc
      _ = 2*(K:ℝ)*(B*(D:ℝ))/E := by simp only [mul_one]; ring
      _ ≤ 2*(K:ℝ)*B^2/E := div_le_div_of_nonneg_right hm' hE0.le
      _ ≤ 2*(K:ℝ)*B^2/(κ*(H:ℝ)) := div_le_div_of_nonneg_left (by positivity) hκH hE
      _ = τ := by unfold τ; ring
  have h1 : Periodic (fun _ : Fin K => (1:ℕ)) (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have hf (W : CellPolynomial K) (hW : ∀ i j, W.modulus i j ≤ D ∧ W.modulus i j ∣ M)
      (hMass : W.mass ≤ B) : |boxMean K E W.eval - MS.cplxMean K M W.eval| ≤ τ := by
    have h := W.box_complete hE' hM (fun i j => (hW i j).1) (fun i j => (hW i j).2)
      Nat.one_pos (one_dvd M) h1 (fun _ => by norm_num)
    have h' : |boxMean K E W.eval - MS.cplxMean K M W.eval|
        ≤ W.mass * (2*(K:ℝ)*((D*1:ℕ):ℝ)/E) := by simpa only [mul_one] using h
    exact h'.trans ((mul_le_mul_of_nonneg_right hMass (by positivity)).trans hn)
  rw [← cplxMean_avoidI_eq_headProb]
  have hzB : boxMean K E (fun _ => (0:ℝ)) ≤ 0 := by simp [boxMean]
  have hzU : MS.cplxMean K M (fun _ => (0:ℝ)) ≤ 0 := by simp [MS.cplxMean]
  have h := bracket_transfer (K := K) (E := E) (M := M) (avoidI P t) (avoidI P t)
    F.lower.eval F.upper.eval (fun _ => 0) (4/Z) τ 0 (fun _ => le_rfl) (fun _ => sub_self _ |>.le)
    F.sandwich F.complete_gap (hf F.lower F.lower_mod F.lower_mass) (hf F.upper F.upper_mod F.upper_mass) hzB hzU
  simpa only [add_zero, τ, B] using h

open Filter Real in
lemma power_dominates_head_log : ∃ T : ℝ, ∀ x : ℝ, T ≤ x → x ^ (-(3/8):ℝ) ≤ Real.log x ^ (-8:ℝ) := by
  have hl := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 3/8)).bound (by norm_num : (0:ℝ) < 1)
  have h : ∀ᶠ x : ℝ in atTop, x ^ (-(3/8):ℝ) ≤ Real.log x ^ (-8:ℝ) := by
    filter_upwards [hl, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)] with x h hx hxp
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one hx) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _), one_mul] at h
    rw [Real.rpow_neg hxp.le, Real.rpow_neg (le_trans zero_le_one hx)]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hxp _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)).2 h
  exact eventually_atTop.mp h

/-- Additive box transfer with any fixed positive lower ratio between box and ambient scale. -/
def BoxHeadTransferComparable (K : ℕ) (c κ : ℝ) : Prop :=
  ∃ H₀ : ℕ, ∀ H E : ℕ, H₀ ≤ H → κ*(H:ℝ) ≤ E → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ boxHeadCutoff c H) →
    |boxMean K E (avoidI P t) - headProb K P t| ≤ 1 / Real.log (H:ℝ)^3

lemma boxHeadTransfer_comparable_of_scales (hScales : HeadScales) (hSand : QuantHeadSandwich) (K : ℕ) {c κ : ℝ}
    (hc : 0 < c) (hc' : c < 1/3) (hκ : 0 < κ) : BoxHeadTransferComparable K c κ := by
  obtain ⟨C,hC,Z₀,hS⟩ := hSand K
  let L := ⌈(K:ℝ)/κ⌉₊
  obtain ⟨T₁,h₁⟩ := hScales L 0 Z₀ c (1/4) 1 1 C hc hc' (by norm_num) (by norm_num) le_rfl
    zero_lt_one (by linarith)
  obtain ⟨T₂,h₂⟩ := power_dominates_head_log
  refine ⟨⌈max T₁ T₂⌉₊, fun H E hH hE P t hP => ?_⟩
  have hT : max T₁ T₂ ≤ (H:ℝ) := Nat.ceil_le.mp hH
  obtain ⟨hZ,hSc,hlog,hInv⟩ := h₁ H ((le_max_left _ _).trans hT)
  let Z := ⌊MS.Z1 c H⌋₊
  let B := Real.exp (C*Real.log Z^3)
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z :=
    ⟨(hP p hp).1,(hP p hp).2.1,Nat.le_floor (hP p hp).2.2⟩
  obtain ⟨D,hD,⟨F⟩⟩ := hS Z hZ P t hP'
  have hZ0 : 0 < Z := by
    by_contra! ho
    have e : Z = 0 := Nat.eq_zero_of_le_zero ho
    have h := hSc.hlogZ
    change 1 ≤ Real.log Z at h
    rw [e, Nat.cast_zero, Real.log_zero] at h
    norm_num at h
  have he := head_only_error (K := K) hSc.hH hκ hE P t (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hZ0 hD F
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from hSc.hH)
  have hHp : (0:ℝ) < H := by linarith
  have hr : 1 ≤ (H:ℝ)^(1/4:ℝ) := Real.one_le_rpow hH1 (by norm_num)
  have hτ : (2*(K:ℝ)/κ)*B^2/H ≤ (H:ℝ)^(-(3/8):ℝ) := by
    have ha : MS.addErr (1/4) H = (H:ℝ)^(-(3/8):ℝ) := by unfold MS.addErr; congr 1 <;> norm_num
    rw [← ha]
    refine le_trans ?_ hSc.small_transport
    apply div_le_div_of_nonneg_right _ hHp.le
    have hK0 : 0 ≤ (K:ℝ)/κ := div_nonneg (by positivity) hκ.le
    have hK : (K:ℝ)/κ ≤ L := Nat.le_ceil _
    have hb : 2 * (K:ℝ)/κ ≤ 20*((L:ℝ)+1) := by
      rw [mul_div_assoc]
      linarith only [hK,hK0]
    calc
      _ ≤ 20*((L:ℝ)+1) * B^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hr
  have hζ : 4/(Z:ℝ) ≤ 8 * Real.log H^(-8:ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hSc.invZ (by norm_num : (0:ℝ) ≤ 4)).trans
      (show 4*(2/MS.Z1 c H) ≤ 8*Real.log H^(-8:ℝ) by
        rw [show (4:ℝ)*(2/MS.Z1 c H) = 8*(1/MS.Z1 c H) by ring]
        exact mul_le_mul_of_nonneg_left hInv (by norm_num))
    simpa only [mul_one_div] using h
  have hL : 0 < Real.log H := by linarith
  have hlast : 9 * Real.log H^(-8:ℝ) ≤ 1/(Real.log H)^3 := by
    rw [Real.rpow_neg hL.le, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have hm : (9:ℝ) ≤ (Real.log H)^5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hlog 5
      norm_num at h
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hL _) (pow_pos hL _)]
    rw [one_mul, show (Real.log H)^8 = (Real.log H)^5 * (Real.log H)^3 by ring]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  exact he.trans ((add_le_add hζ (hτ.trans (h₂ H ((le_max_right _ _).trans hT)))).trans
    (by convert hlast using 1 <;> ring))

lemma boxHeadTransfer_of_scales (hScales : HeadScales) (hSand : QuantHeadSandwich) (K : ℕ) {c : ℝ}
    (hc : 0 < c) (hc' : c < 1/3) : BoxHeadTransfer K c := by
  obtain ⟨H₀,h⟩ := boxHeadTransfer_comparable_of_scales hScales hSand K hc hc'
    (show 0 < (1/2:ℝ) by norm_num)
  exact ⟨H₀, fun H E hH hE _ => h H E hH (by linarith)⟩

theorem headScales_proved : HeadScales := by
  intro K r Z₀ c a A₁ θ C hc hc' ha ha' hA₁ hθ hC
  obtain ⟨N,hN⟩ := MS.headSandwichScales (C := C) (c' := c) (a := a) (θ := θ) (A₁ := A₁)
    K r Z₀ hC.le hc hc' ha' hθ (by linarith)
  refine ⟨max (N:ℝ) (Real.exp 2), fun H hH => ?_⟩
  have hNN : N ≤ H := by exact_mod_cast (le_max_left (N:ℝ) (Real.exp 2)).trans hH
  have hL := Real.log_le_log (Real.exp_pos 2) ((le_max_right (N:ℝ) (Real.exp 2)).trans hH)
  rw [Real.log_exp] at hL
  obtain ⟨hH1,hZ0,hZinv,hInvL,hLZ,_,hB,hTr,hMix⟩ := hN H hNN
  have hfloor : Real.log (H:ℝ) ≤ MS.Z1 c H := by
    have hℓ : 0 < Real.log (H:ℝ) := by linarith
    have hℓ1 : 1 ≤ Real.log (H:ℝ) := by linarith
    have hpower : Real.log (H:ℝ) ≤ Real.log (H:ℝ)^8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hℓ1 (show (1:ℕ) ≤ 8 by decide)
    have h := hInvL
    rw [Real.rpow_neg hℓ.le, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div] at h
    exact hpower.trans ((inv_le_inv₀ (Real.exp_pos _) (pow_pos hℓ 8)).1 h)
  have hH0 : 0 < H := hH1
  have hHR : (0:ℝ) ≤ H := by positivity
  refine ⟨hZ0, ⟨hH0, by linarith, hLZ, hZinv, hfloor, hB, hTr H (by linarith), ?_⟩, hL, hInvL⟩
  simpa only [MS.sandwichB, MS.sandwichZ, Nat.cast_add, Nat.cast_ofNat] using hMix

end E3.HeadSandwich

namespace E3.MS

/-- Head insertion and both box transfers of Theorem 10.31, using the unchanged shared
`HeadBox` interface. The Fourier and congruence inputs are propositions, not axioms. -/
theorem headBox_of_inputs (hBazzi : HeadSandwich.BazziRazborov) (hBGK : BGKPrime)
    (hBT : Erdos10.BrunTitchmarsh) (hMixed : MixedTail) (hMoments : CompleteMoments) : HeadBox :=
  HeadSandwich.headBox_of_scales HeadSandwich.headScales_proved
    (HeadSandwich.quantHeadSandwich_of_bazzi hBazzi) hBGK (touchWeight_of_shared hBT) hMixed hMoments

end E3.MS

namespace E3

/-- The box part of Theorem 10.20, uniformly for orders up to the head cutoff and for
integer exponent-box lengths between `H / 2` and `H`. -/
theorem headDimOneBox_of_bazzi (hBazzi : HeadSandwich.BazziRazborov) (hHead : HeadDimOne) : HeadDimOneBox :=
  headDimOneBox_of_transfer hHead (fun K _ _ hc hc' => HeadSandwich.boxHeadTransfer_of_scales
    HeadSandwich.headScales_proved (HeadSandwich.quantHeadSandwich_of_bazzi hBazzi) K hc hc')

/-- Dimension one for every fixed positive lower ratio between `E` and `H`. No upper
bound on `E` is needed; the threshold is uniform in the head and the targets. -/
def HeadDimOneBoxComparable : Prop :=
  ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ δ : ℝ, δ < 1/3 → ∀ κ : ℝ, 0 < κ → ∃ H₀ : ℕ,
      ∀ H E : ℕ, H₀ ≤ H → κ*(H:ℝ) ≤ E → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p:ℝ) ≤ boxHeadCutoff δ H) →
        c*Vprod P ≤ boxMean K E (avoidI P t) ∧ boxMean K E (avoidI P t) ≤ C*Vprod P

/-- The full box part of Theorem 10.20 for `E ≍ H` (in fact, for every `E ≥ κH`). -/
theorem headDimOneBoxComparable_of_bazzi (hBazzi : HeadSandwich.BazziRazborov) (hHead : HeadDimOne) :
    HeadDimOneBoxComparable := by
  obtain ⟨K₁,hK₁⟩ := hHead
  refine ⟨K₁, fun K hK hKe => ?_⟩
  obtain ⟨c,C,hc,hC,hhead⟩ := hK₁ K hK hKe
  refine ⟨c/2,2*C,by positivity,by positivity,fun δ hδ κ hκ => ?_⟩
  let δ' := max δ (1/6:ℝ)
  have hδ' : 0 < δ' := (by norm_num : (0:ℝ)<1/6).trans_le (le_max_right _ _)
  have hδ'₁ : δ' < 1/3 := max_lt hδ (by norm_num)
  obtain ⟨H₁,h₁⟩ := boxHead_error_le hδ' (by linarith : δ' ≤ 1)
    (show 0 < min (c/2) C from lt_min (by positivity) hC)
  obtain ⟨H₂,h₂⟩ := HeadSandwich.boxHeadTransfer_comparable_of_scales HeadSandwich.headScales_proved
    (HeadSandwich.quantHeadSandwich_of_bazzi hBazzi) K hδ' hδ'₁ hκ
  refine ⟨max (max H₁ H₂) ⌈Real.exp 1⌉₊,fun H E hH hE P t hP => ?_⟩
  have hH₁ := ((le_max_left H₁ H₂).trans (le_max_left _ _)).trans hH
  have hH₂ := ((le_max_right H₁ H₂).trans (le_max_left _ _)).trans hH
  have hE₁ : Real.exp 1 ≤ (H:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hH)
  have hl : 1 ≤ Real.log (H:ℝ) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hE₁
  have hcut : boxHeadCutoff δ H ≤ boxHeadCutoff δ' H :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _))
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ (ord2 p:ℝ) ≤ boxHeadCutoff δ' H :=
    ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.trans hcut⟩
  obtain ⟨hz,he⟩ := h₁ H hH₁
  have hV : 0 ≤ Vprod P := Vprod_nonneg P (fun p hp => (hP p hp).1.pos)
  have hL := (he P hP').trans (mul_le_mul_of_nonneg_right (min_le_left (c/2) C) hV)
  have hU := (he P hP').trans (mul_le_mul_of_nonneg_right (min_le_right (c/2) C) hV)
  obtain ⟨hlo,hhi⟩ := hhead (boxHeadCutoff δ' H) hz P t hP'
  obtain ⟨hblo,hbhi⟩ := abs_le.mp (h₂ H E hH₂ hE P t hP')
  exact ⟨by linarith only [hlo,hblo,hL],by linarith only [hhi,hbhi,hU]⟩

end E3
