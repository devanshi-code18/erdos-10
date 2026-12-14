import DyadicGRH.Perron
import E4RH.Contour

/-! # Residues of a twisted Perron integrand on the positive-real-part rectangle -/

namespace DyadicGRH

open Real Complex Finset Filter Topology

noncomputable section

/-- The residue limit of the negative logarithmic derivative, with arbitrary meromorphic source. -/
lemma tendsto_sub_mul_neg_logDeriv {f : ℂ → ℂ} {p : ℂ} {m : ℤ}
    (hf : MeromorphicAt f p) (hm : meromorphicOrderAt f p = m) :
    Tendsto (fun z ↦ (z-p)*(-deriv f z/f z)) (𝓝[≠] p) (𝓝 (-(m:ℂ))) := by
  obtain ⟨g,hga,hg0,hg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hm
  have hd := deriv_zpow_mul_eventuallyEq g hga hg
  have hgn : ∀ᶠ z in 𝓝[≠] p, g z ≠ 0 :=
    (hga.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  have heq : (fun z ↦ (z-p)*(-deriv f z/f z)) =ᶠ[𝓝[≠] p]
      fun z ↦ (-((m:ℂ)*g z+(z-p)*deriv g z))/g z := by
    filter_upwards [hg,hd,self_mem_nhdsWithin,hgn] with z hz hdz hz_ne hgz
    have hzp : z-p≠0 := sub_ne_zero.mpr hz_ne
    rw [hz,hdz]
    simp only [Pi.mul_apply,smul_eq_mul,zpow_sub_one₀ hzp]
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have tg : Tendsto g (𝓝[≠] p) (𝓝 (g p)) := hga.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tg' : Tendsto (deriv g) (𝓝[≠] p) (𝓝 (deriv g p)) :=
    hga.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tz : Tendsto (fun z : ℂ ↦ z-p) (𝓝[≠] p) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have h : Tendsto (fun z : ℂ ↦ z-p) (𝓝 p) (𝓝 (p-p)) := Continuous.tendsto (by fun_prop) p
      simpa using h)
  have hn : Tendsto (fun z ↦ (m:ℂ)*g z+(z-p)*deriv g z) (𝓝[≠] p) (𝓝 ((m:ℂ)*g p)) := by
    simpa using (tendsto_const_nhds.mul tg).add (tz.mul tg')
  have h := hn.neg.div tg hg0
  rwa [show -((m:ℂ)*g p)/g p = -(m:ℂ) by field_simp] at h

lemma L_analytic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    AnalyticAt ℂ χ.LFunction s := (χ.differentiable_LFunction hχ).analyticAt s

lemma L_order_finite (hright : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) : analyticOrderAt χ.LFunction s ≠ ⊤ := by
  intro hs
  have ha : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun z _ => L_analytic hχ z
  have hz : χ.LFunction =ᶠ[𝓝 s] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp hs
  have he : χ.LFunction 2 = 0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s) hz (Set.mem_univ 2)
  exact hright q χ 2 (by norm_num) (Or.inl hχ) he

lemma L_order_eq_mult (hright : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    meromorphicOrderAt χ.LFunction s = ((zeroMult χ s : ℤ) : WithTop ℤ) := by
  have hf := L_order_finite hright hχ s
  rw [(L_analytic hχ s).meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hf,ENat.map_natCast]
  rfl

lemma neg_dLogL_meromorphic {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    MeromorphicAt (fun z ↦ -(dLogL χ z)) s := by
  have ha := (L_analytic hχ s).meromorphicAt
  exact (ha.deriv.div ha).neg

lemma neg_dLogL_order_le (hright : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    ((-1:ℤ):WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ -(dLogL χ z)) s := by
  let φ : ℂ → ℂ := fun z ↦ -(dLogL χ z)
  have hL := (L_analytic hχ s).meromorphicAt
  have hφ := neg_dLogL_meromorphic hχ s
  have hnt : meromorphicOrderAt χ.LFunction s ≠ ⊤ := by
    rw [L_order_eq_mult hright hχ]
    exact WithTop.coe_ne_top
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hL).1 hnt
  have heq : (φ * χ.LFunction) =ᶠ[𝓝[≠] s] fun z ↦ -deriv χ.LFunction z := by
    filter_upwards [hne] with z hz
    simp only [φ,dLogL,Pi.mul_apply]
    field_simp
  have hkey : meromorphicOrderAt φ s + meromorphicOrderAt χ.LFunction s =
      meromorphicOrderAt (deriv χ.LFunction) s := by
    rw [← meromorphicOrderAt_mul hφ hL,meromorphicOrderAt_congr heq,
      show (fun z ↦ -deriv χ.LFunction z) = -(deriv χ.LFunction) from rfl,← meromorphicOrderAt_neg]
  have hbound := meromorphicOrderAt_le_deriv_add_one hL hnt
  rw [← hkey] at hbound
  have h2 : (0:WithTop ℤ) ≤ meromorphicOrderAt φ s+1 :=
    (WithTop.add_le_add_iff_right hnt).1 (by rw [zero_add,add_right_comm]; exact hbound)
  refine (WithTop.add_le_add_iff_right WithTop.one_ne_top).1 ?_
  rw [show ((-1:ℤ):WithTop ℤ)+1=0 by rw [← WithTop.coe_one,← WithTop.coe_add]; norm_num]
  exact h2

lemma integrand_residue (hright : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 0) :
    residue (integrand χ x) s = -(zeroMult χ s : ℂ)*E4RH.pk x s := by
  apply residue_eq_of_tendsto
  have hpk : AnalyticAt ℂ (E4RH.pk x) s := E4RH.wgt_analyticAt x hx s hs
  have ht : Tendsto (E4RH.pk x) (𝓝[≠] s) (𝓝 (E4RH.pk x s)) :=
    hpk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hres := tendsto_sub_mul_neg_logDeriv (L_analytic hχ s).meromorphicAt (L_order_eq_mult hright hχ s)
  simpa only [Int.cast_natCast] using ((hres.mul ht).congr (fun z => by
    unfold integrand dLogL
    rw [neg_div,mul_assoc]))

lemma dLogL_analytic_nonzero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : χ.LFunction s ≠ 0) : AnalyticAt ℂ (dLogL χ) s :=
  ((L_analytic hχ s).deriv.div (L_analytic hχ s) hs)

/-- The exact residue sum for a nonprincipal character. No main term occurs. -/
theorem rect_twist (hgrh : DirichletLZerosOnLine) (hright : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {x T : ℝ}
    (hx : 0 < x) (hT : 2 ≤ T) (S : Finset ℂ) (hS : (↑S : Set ℂ)=lineZeros χ (-T) T)
    (hgap : ∀ z ∈ lineZeros χ (-T) T, z.im ≠ T ∧ z.im ≠ -T) :
    RectangleIntegral' (integrand χ x) (E4RH.rz T) (E4RH.rw' T) =
      - ∑ s ∈ S, E4RH.pk x s*(zeroMult χ s:ℂ) := by
  classical
  let R := Rectangle (E4RH.rz T) (E4RH.rw' T)
  have hR := E4RH.mem_rect T (by linarith)
  have hs0 : ∀ s ∈ R, s ≠ 0 := by
    intro s hs he
    rw [he] at hs
    have h := ((hR 0).1 hs).1
    norm_num at h
  have hcritical (s : ℂ) (hs : s ∈ R) (hz : χ.LFunction s = 0) : s ∈ lineZeros χ (-T) T := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hR s).1 hs
    have h₀ : 0<s.re := by linarith
    have h₁' : s.re<1 := by
      by_contra! h
      exact hright q χ s (by linarith) (Or.inl hχ) hz
    exact ⟨hgrh q χ s h₀ h₁' hz,h₃,h₄,hz⟩
  have hsub : lineZeros χ (-T) T ⊆ R := by
    intro s hs
    obtain ⟨h₁,h₂,h₃,_⟩ := hs
    exact (hR s).2 ⟨by rw [h₁]; norm_num,by rw [h₁]; norm_num,h₂,h₃⟩
  have hpk (s : ℂ) (hs : s ∈ R) : AnalyticAt ℂ (E4RH.pk x) s :=
    E4RH.wgt_analyticAt x hx s (hs0 s hs)
  have hmero : MeromorphicOn (integrand χ x) R := by
    intro s hs
    exact (neg_dLogL_meromorphic hχ s).mul (hpk s hs).meromorphicAt
  have hsimple : HasSimplePolesOn (integrand χ x) R := by
    intro s hs
    change ((-1:ℤ):WithTop ℤ) ≤ meromorphicOrderAt ((fun z => -(dLogL χ z)) * E4RH.pk x) s
    rw [meromorphicOrderAt_mul (neg_dLogL_meromorphic hχ s) (hpk s hs).meromorphicAt]
    simpa only [add_zero] using add_le_add (neg_dLogL_order_le hright hχ s) (hpk s hs).meromorphicOrderAt_nonneg
  have hnonneg (s : ℂ) (hs : s ∈ R) (hne : χ.LFunction s ≠ 0) :
      0 ≤ meromorphicOrderAt (integrand χ x) s :=
    (((dLogL_analytic_nonzero hχ hne).neg).mul (hpk s hs)).meromorphicOrderAt_nonneg
  have hnoborder : Disjoint (RectangleBorder (E4RH.rz T) (E4RH.rw' T))
      {s | meromorphicOrderAt (integrand χ x) s < 0} := by
    rw [Set.disjoint_left]
    intro s hs hpole
    have hsR : s ∈ R := rectangleBorder_subset_rectangle _ _ hs
    have hL : χ.LFunction s ≠ 0 := by
      intro hz
      have hz' := hcritical s hsR hz
      have hre : s.re=1/2 := hz'.1
      obtain ⟨ht,ht'⟩ := hgap s hz'
      simp only [RectangleBorder,E4RH.rz,E4RH.rw',Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff]
        at hs
      rcases hs with ((⟨_,him⟩ | ⟨hr,_⟩) | ⟨_,him⟩) | ⟨hr,_⟩
      · exact ht' him
      · linarith
      · exact ht him
      · linarith
    exact (not_lt_of_ge (hnonneg s hsR hL)) hpole
  have hset : R ∩ {s | meromorphicOrderAt (integrand χ x) s < 0} =
      lineZeros χ (-T) T ∩ {s | meromorphicOrderAt (integrand χ x) s < 0} := by
    ext s
    constructor
    · rintro ⟨hs,hp⟩
      by_cases h : χ.LFunction s=0
      · exact ⟨hcritical s hs h,hp⟩
      · exact ((not_lt_of_ge (hnonneg s hs h)) hp).elim
    · rintro ⟨hs,hp⟩
      exact ⟨hsub hs,hp⟩
  have hf : (R ∩ {s | meromorphicOrderAt (integrand χ x) s < 0}).Finite := by
    rw [hset,← hS]
    exact S.finite_toSet.subset Set.inter_subset_left
  have hrect := RectangleIntegral'_eq_sumResiduesIn
    (by simp [E4RH.rz,E4RH.rw']; norm_num) (by simp [E4RH.rz,E4RH.rw']; linarith) hmero hnoborder hf hsimple
  have hnotpole : ∀ s ∈ lineZeros χ (-T) T,
      s ∉ {s | meromorphicOrderAt (integrand χ x) s < 0} → residue (integrand χ x) s = 0 := by
    intro s hs hn
    exact residue_eq_zero_of_not_pole_of_meromorphicAt (hmero s (hsub hs)) (not_lt.mp hn)
  rw [hrect,sumResiduesIn_inter_eq_of_set_eq hset hnotpole]
  rw [← hS,sumResiduesIn,Finset.tsum_subtype',← Finset.sum_neg_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ∈ lineZeros χ (-T) T := by rw [← hS]; exact hs
  rw [integrand_residue hright hχ hx (hs0 s (hsub hs'))]
  ring

end
end DyadicGRH
