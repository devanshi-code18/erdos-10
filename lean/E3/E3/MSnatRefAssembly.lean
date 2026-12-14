import E3.MSnatRefNumeric
import E3.MSnatRefScales

/-! # Reference expectation of the graph-pruned two-gate sieve -/

namespace E3.MS.Ref

open Finset Real

/-- Eventual Euler-product absorption for the two absolute graph losses. -/
def GraphAbsorption : Prop :=
  ∀ c b η : ℝ, 0 < b → 0 < η →
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c η b H q) →
      2 * Real.log H^(-12:ℝ) ≤ (η^3/4)*Vprod Q

/-- Parameter choices for the one-gate fundamental-lemma errors. -/
def RefParameters : Prop :=
  ∀ a b Kd : ℝ, 0 < a → a < 1/2 → 2 < b → 1 ≤ Kd →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ η₀ ≤ a/(40*b) ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        Real.exp (10-a/(2*b*η))*(1+Kd/Real.log 2)^10 ≤ η^3/4 ∧
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < η/32 ∧ ω₀ ≤ η/160 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
          (1+Kd)^2*(b*η/ω)^2*Real.exp (10-η/(16*ω))*(1+Kd/Real.log 2)^10 ≤ η^3/4

open Classical in
lemma ref_good_euler_le {H : ℕ} (Q : Finset ℕ) {δ : ℝ}
    (h : ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1:ℝ)/q ≤ δ) :
    Vprod (PT.Qg H Q) ≤ Vprod Q + δ := by
  have hF := Erdos10.MSnat.F_filter_sub refHit_01 Q (fun q => ¬ IsGood H q)
  have he : Q.filter (fun q => ¬ ¬ IsGood H q) = PT.Qg H Q := by
    ext q; simp [PT.Qg]
  have h' := hF.2
  rw [he] at h'
  simp only [F_refHit,refHit] at h'
  linarith only [h,h']

/-- The full reference error at fixed parameters, prior to the asymptotic parameter choice. -/
lemma twoGate_asymp_at (hFL : BetaSieveFL) (a b η ω Kd : ℝ) (H : ℕ) (P : Finset ℕ) (par : ℕ)
    (hb : 2 < b) (hη : 0 < η) (hω : 0 < ω) (hωη : ω ≤ η/160) (hKd : 1 ≤ Kd) (hpar : par < 2)
    (hn : RefNumericAt a b η ω H) (hP : ∀ q ∈ P, q.Prime ∧ (q:ℝ) < (H:ℝ)^(b*η))
    (hdens : ∀ (R : Finset ℕ) (z : ℝ), (∀ p ∈ R, p.Prime ∧ (p:ℝ) < z) →
      ∀ w : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ R.filter (fun p : ℕ => w ≤ (p:ℝ)), (1-1/(p:ℝ))⁻¹) ≤ (Real.log z/Real.log w)*(1+Kd/Real.log w))
    (h₁ : Real.exp (10-a/(2*b*η))*(1+Kd/Real.log 2)^10 ≤ η^3/4)
    (h₂ : (1+Kd)^2*(b*η/ω)^2*Real.exp (10-η/(16*ω))*(1+Kd/Real.log 2)^10 ≤ η^3/4) :
    |refSum 10 ((H:ℝ)^(a/2)) ((H:ℝ)^(η/8)) ((H:ℝ)^ω) par P - Vprod P| ≤ (η^3/2)*Vprod P := by
  let X := (H:ℝ)^(b*η)
  let w := (H:ℝ)^ω
  let D₀ := (H:ℝ)^(a/2)
  let Ds := (H:ℝ)^(η/8)
  let Pₗ := lowPart w P
  let Pₕ := highPart w P
  let g := Real.exp (10-a/(2*b*η))*(1+Kd/Real.log 2)^10
  let e := Real.exp (10-η/(16*ω))*(1+Kd/Real.log 2)^10
  let A := ((b*η/ω)*(1+Kd))^2
  have hK0 : 0 ≤ Kd := by linarith
  have hα : 0 < b*η := mul_pos (by linarith) hη
  have hLX : Real.log X = (b*η)*Real.log H := Real.log_rpow hn.hH _
  have hLw : Real.log w = ω*Real.log H := Real.log_rpow hn.hH _
  have hLd : Real.log D₀ = (a/2)*Real.log H := Real.log_rpow hn.hH _
  have hs : Real.log D₀/Real.log X = a/(2*b*η) := by
    rw [hLd,hLX]
    field_simp [hα.ne',hn.hlog.ne']
    <;> ring
  have hratio : Real.log X/Real.log w = b*η/ω := by
    rw [hLX,hLw]
    field_simp [hω.ne',hn.hlog.ne']
  have hwX : w < X := by
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn.hH _) (Real.rpow_pos_of_pos hn.hH _)).1
    rw [hLX,hLw]
    have h : ω < b*η := by nlinarith [mul_le_mul_of_nonneg_right hb.le hη.le]
    exact mul_lt_mul_of_pos_right h hn.hlog
  have hU := oneGate_boundary_FL hFL P X D₀ Kd hP hn.global_z hn.global_D hKd
    (sub_of_uniform Kd hdens P X hP) par P.card hpar le_rfl
  rw [hs] at hU
  have hlowP : ∀ q ∈ Pₗ, q.Prime ∧ (q:ℝ) < 2*w := by
    intro q hq
    obtain ⟨hq',hqw⟩ := mem_lowPart.mp hq
    exact ⟨(hP q hq').1,lt_of_le_of_lt hqw (by linarith [hn.low_z])⟩
  have hlow (p : ℕ) (hp : p < 2) (n : ℕ) (hn' : Pₗ.card ≤ n) :
      boundary refHit (oneGate Ds p) n [] Pₗ ≤ e*Vprod Pₗ := by
    have h := oneGate_boundary_FL hFL Pₗ (2*w) Ds Kd hlowP (by linarith [hn.low_z]) hn.low_D hKd
      (sub_of_uniform Kd hdens Pₗ (2*w) hlowP) p n hp hn'
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
      (Vprod_ref_nonneg Pₗ))
    linarith only [hn.low_s]
  have hQP : ∀ q ∈ P, 0 < q := fun q hq => (hP q hq).1.pos
  have hbnd := twoGate_finite_bound D₀ Ds w par hpar P hQP (g*Vprod P) (e*Vprod Pₗ)
    (mul_nonneg (by positivity) (Vprod_ref_nonneg _)) hU hlow
  have hhigh := highFactor_le P w X Kd hn.low_z hwX hn.low_log hKd (fun q hq => (hP q hq).1)
    (hdens Pₕ X (fun p hp => hP p (mem_highPart.mp hp).1) w hn.low_z hwX)
  rw [hratio] at hhigh
  have he₀ : 0 ≤ e*Vprod Pₗ := mul_nonneg (by positivity) (Vprod_ref_nonneg _)
  have h₂' : A*e ≤ η^3/4 := by
    convert h₂ using 1
    dsimp [A,e]
    ring
  have hf : g + A*e ≤ η^3/2 := by change g ≤ η^3/4 at h₁; linarith only [h₁,h₂']
  refine hbnd.trans ?_
  calc
    _ ≤ g*Vprod P + Vprod Pₕ*A*(e*Vprod Pₗ) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hhigh he₀)
    _ = (g+A*e)*Vprod P := by
      have hv : Vprod P = Vprod Pₗ * Vprod Pₕ := Vprod_cut w P
      rw [hv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (Vprod_ref_nonneg _)

/-- Reference expectation from the finite sieve and the uniform elementary bounds. -/
theorem refExpect_of_estimates (hFL : BetaSieveFL) (hDens : RefDensity)
    (hParams : RefParameters) (hAbsorb : GraphAbsorption) (hGraph : GraphBadMass) : RefExpect := by
  classical
  intro c a b hc hcc ha haa hb
  obtain ⟨Kd,hKd,hD⟩ := hDens
  obtain ⟨η₀,hη₀,hη₁,hηa,hη⟩ := hParams a b Kd ha haa hb hKd
  refine ⟨η₀,hη₀,fun η hηp hηle => ?_⟩
  obtain ⟨h₁,ω₀,hω₀,hωη',hωa,hω⟩ := hη η hηp hηle
  refine ⟨ω₀,hω₀,hωη',fun ω hωp hωle => ?_⟩
  have hηlt : η < 1 := hηle.trans_lt hη₁
  obtain ⟨Hg,hg⟩ := hGraph c b η hc hcc hb hηp hηlt
  obtain ⟨Ha,hab⟩ := hAbsorb c b η (by linarith) hηp
  obtain ⟨Hn,hn⟩ := refNumericAt_eventually a b η ω hb hηp hωp (hηle.trans hηa) (hωle.trans hωa)
  refine ⟨max Hn (max Hg Ha),fun H hH Q hQ par hpar => ?_⟩
  have hnn := hn H ((le_max_left _ _).trans hH)
  have hgg := ((le_max_left Hg Ha).trans (le_max_right Hn _)).trans hH
  have haa' := ((le_max_right Hg Ha).trans (le_max_right Hn _)).trans hH
  obtain ⟨hG,hBad⟩ := hg H hgg Q hQ
  let P := PT.Qg H Q
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ (q:ℝ) < (H:ℝ)^(b*η) := by
    have hm := hQ q (Finset.mem_filter.mp hq).1
    exact ⟨hm.1,mid_lt_X (by linarith) hnn.hH hm⟩
  have hw := twoGate_asymp_at hFL a b η ω Kd H P par hb hηp hωp (hωle.trans hωa) hKd hpar hnn hP hD h₁
    (hω ω hωp hωle)
  let e := Real.log H^(-12:ℝ)
  let d := η^3/2
  have he0 : 0 ≤ e := by unfold e; positivity
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd1 : d ≤ 1 := by
    have h := pow_le_pow_left₀ hηp.le hηlt.le 3
    norm_num at h
    unfold d
    linarith only [h]
  have hggap := graph_drop (a := a) (η := η) (ω := ω) (H := H) (par := par) Q e e (d*Vprod P) hG hBad hw
  change |independentRefSum a η ω H Q par - Vprod Q| ≤ (η^3)*Vprod Q
  refine hggap.trans ?_
  have hv : Vprod P ≤ Vprod Q + e := ref_good_euler_le Q hBad
  have he := hab H haa' Q hQ
  calc
    _ ≤ e + d*(Vprod Q + e) + e := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hd0)) le_rfl
    _ = d*Vprod Q + (2*e + d*e) := by ring
    _ ≤ d*Vprod Q + 3*e := by
      have h := mul_le_mul_of_nonneg_right hd1 he0
      linarith only [h]
    _ ≤ _ := by
      have hv0 := Vprod_ref_nonneg Q
      have hm := mul_nonneg (by positivity : 0 ≤ η^3) hv0
      change 2*e ≤ (η^3/4)*Vprod Q at he
      unfold d
      nlinarith only [he,hm]

theorem refParameters_proved : RefParameters := by
  intro a b Kd ha haa hb hKd
  let K := ⌈1+Kd/Real.log 2⌉₊
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ 1+Kd/Real.log 2 := by positivity
  have hKK : 1+Kd/Real.log 2 ≤ (K:ℝ) := Nat.le_ceil _
  have hpow : (1+Kd/Real.log 2)^10 ≤ (K:ℝ)^10 := pow_le_pow_left₀ hK0 hKK _
  obtain ⟨η₀,hη₀,hηa,hη1,hη⟩ := ref_high_gate_params K ha (by linarith : 0 < b)
  refine ⟨η₀,hη₀,hη1,hηa.le,fun η hη0 hηle => ?_⟩
  refine ⟨(mul_le_mul_of_nonneg_left hpow (by positivity)).trans (hη η hη0 hηle),?_⟩
  obtain ⟨ω₀,hω₀,hωη,hωa,hω⟩ := ref_low_gate_params K ((1+Kd)^2) b hη0
  refine ⟨ω₀,hω₀,hωη,hωa,fun ω hω0 hωle => ?_⟩
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (hω ω hω0 hωle)

theorem graphAbsorption_proved : GraphAbsorption := fun c _ _ hb hη => ref_log_error_large c hb hη

end E3.MS.Ref

namespace E3.MS

/-- The finite two-gate reduction, specialized to the proved graph and scale bounds. -/
theorem refExpect_of_density (hFL : BetaSieveFL) (hDens : Ref.RefDensity) : RefExpect :=
  Ref.refExpect_of_estimates hFL hDens Ref.refParameters_proved Ref.graphAbsorption_proved NI.graphBadMass_body

end E3.MS
