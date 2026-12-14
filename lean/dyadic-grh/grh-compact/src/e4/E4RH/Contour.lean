import E4RH.Gap
import E4RH.Perron
import PrimeNumberTheoremAnd.IEANTN.KadiriEq12Helpers

/-!
# The contour shift: residues of `-ζ'/ζ(s) x^s/s` on `[1/10, 2] × [-T, T]`

`rect_explicit`: under RH, for `T` not an ordinate,
`(1/2πi) ∮ -ζ'/ζ(s) x^s/s ds = x - Σ_{0<β<1, |γ|≤T} m_ρ x^ρ/ρ`.
-/

namespace E4RH

open Real Complex Finset Filter Topology

noncomputable section

/-- the weight `x^s/s` -/
def wgt (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / s

/-- the integrand `-ζ'/ζ(s) x^s/s` -/
def FF (x : ℝ) (s : ℂ) : ℂ := (-deriv riemannZeta s / riemannZeta s) * wgt x s

lemma wgt_analyticAt (x : ℝ) (hx : 0 < x) (s : ℂ) (hs : s ≠ 0) : AnalyticAt ℂ (wgt x) s := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold wgt
  have h1 : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | True}) _ (by simp)
    intro w _
    exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hx0)).differentiableWithinAt
  exact h1.div analyticAt_id hs

lemma residue_FF (x : ℝ) (hx : 0 < x) {p : ℂ} {m : ℤ} (hp : p ≠ 0)
    (hm : meromorphicOrderAt riemannZeta p = m) : residue (FF x) p = -(m : ℂ) * wgt x p := by
  apply residue_eq_of_tendsto
  have ht : Tendsto (wgt x) (𝓝[≠] p) (𝓝 (wgt x p)) :=
    (wgt_analyticAt x hx p hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ((tendsto_sub_mul_neg_zeta_logDeriv hm).mul ht).congr (fun z => ?_)
  simp only [FF]; ring

/-- the rectangle `[1/10, 2] × [-T, T]` -/
def rz (T : ℝ) : ℂ := ⟨1 / 10, -T⟩
def rw' (T : ℝ) : ℂ := ⟨2, T⟩

lemma mem_rect (T : ℝ) (hT : 0 ≤ T) (s : ℂ) :
    s ∈ Rectangle (rz T) (rw' T) ↔ 1 / 10 ≤ s.re ∧ s.re ≤ 2 ∧ -T ≤ s.im ∧ s.im ≤ T := by
  simp only [Rectangle, rz, rw', Complex.mem_reProdIm, Set.uIcc_of_le (show (1 / 10 : ℝ) ≤ 2 by norm_num),
    Set.uIcc_of_le (show -T ≤ T by linarith), Set.mem_Icc]
  tauto

/-- **the rectangle residue theorem for `-ζ'/ζ(s) x^s/s`** -/
theorem rect_explicit (hRH : RiemannHypothesis) (x T : ℝ) (hx : 0 < x) (hT : 2 ≤ T)
    (hgap : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T) :
    RectangleIntegral' (FF x) (rz T) (rw' T) =
      x - ∑ ρ ∈ Z (-T) T, wgt x ρ * (riemannZeta.order ρ : ℂ) := by
  have hT0 : 0 ≤ T := by linarith
  set R := Rectangle (rz T) (rw' T)
  have hR := mem_rect T hT0
  have hne0 : ∀ s ∈ R, s ≠ 0 := by
    intro s hs h; rw [h] at hs; have := ((hR 0).1 hs).1; norm_num at this
  -- RH: a zero of `ζ` in the critical strip is on the line
  have hcrit : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
    intro s hs h0 h1
    apply hRH s hs
    · rintro ⟨n, hn⟩
      have : s.re = -2 * (n + 1) := by rw [hn]; simp
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · intro h; rw [h] at h1; simp at h1
  have hmero : MeromorphicOn (FF x) R := by
    intro s hs
    exact ((meromorphicAt_riemannZeta s).deriv.neg.div (meromorphicAt_riemannZeta s)).mul
      (wgt_analyticAt x hx s (hne0 s hs)).meromorphicAt
  have hsimple : HasSimplePolesOn (FF x) R := by
    intro s hs
    have h1 := neg_one_le_meromorphicOrderAt_neg_zeta_logDeriv s
    have h2 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (wgt x) s :=
      (wgt_analyticAt x hx s (hne0 s hs)).meromorphicOrderAt_nonneg
    rw [show FF x = (fun w ↦ -deriv riemannZeta w / riemannZeta w) * wgt x from rfl,
      meromorphicOrderAt_mul (f := fun w ↦ -deriv riemannZeta w / riemannZeta w) (g := wgt x)
        ((meromorphicAt_riemannZeta s).deriv.neg.div
        (meromorphicAt_riemannZeta s)) (wgt_analyticAt x hx s (hne0 s hs)).meromorphicAt]
    calc ((-1 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + 0 := by rw [add_zero]
      _ ≤ _ := add_le_add h1 h2
  -- analytic away from `1` and the zeros
  have hnonneg : ∀ s ∈ R, riemannZeta s ≠ 0 → s ≠ 1 → 0 ≤ meromorphicOrderAt (FF x) s := by
    intro s hs hζ hs1
    have hζ_an : AnalyticAt ℂ riemannZeta s := analyticAt_riemannZeta hs1
    have hlog_an : AnalyticAt ℂ (fun w ↦ -deriv riemannZeta w / riemannZeta w) s :=
      (hζ_an.deriv.neg).div hζ_an hζ
    exact (hlog_an.mul (wgt_analyticAt x hx s (hne0 s hs))).meromorphicOrderAt_nonneg
  have hborder : ∀ s ∈ RectangleBorder (rz T) (rw' T), riemannZeta s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    have hsR := (hR s).1 (rectangleBorder_subset_rectangle _ _ hs)
    simp only [RectangleBorder, rz, rw', Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff]
      at hs
    constructor
    · intro hζ
      have hre1 : s.re < 1 := by
        by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
      have hre0 : 0 < s.re := by linarith [hsR.1]
      have hhalf := hcrit s hζ hre0 hre1
      rcases hs with ((⟨_, him⟩ | ⟨hre, _⟩) | ⟨_, him⟩) | ⟨hre, _⟩
      · exact (hgap s hζ hre0 hre1).2 him
      · rw [hre] at hhalf; norm_num at hhalf
      · exact (hgap s hζ hre0 hre1).1 him
      · rw [hre] at hhalf; norm_num at hhalf
    · intro h1
      rw [h1] at hs
      rcases hs with ((⟨_, him⟩ | ⟨hre, _⟩) | ⟨_, him⟩) | ⟨hre, _⟩
      · simp at him; linarith
      · simp at hre <;> norm_num at hre
      · simp at him; linarith
      · simp at hre
  have hnoborder : Disjoint (RectangleBorder (rz T) (rw' T)) {s | meromorphicOrderAt (FF x) s < 0} := by
    rw [Set.disjoint_left]
    intro s hs hpole
    obtain ⟨hζ, hs1⟩ := hborder s hs
    exact absurd hpole (not_lt.2 (hnonneg s (rectangleBorder_subset_rectangle _ _ hs) hζ hs1))
  -- the pole set
  set Z' := riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Ioo (-T) T)
  have hZ'eq : Z' = riemannZeta.zeroes_rect (Set.Ioo 0 1) (Set.Icc (-T) T) := by
    ext ρ
    simp only [Z', riemannZeta.zeroes_rect, riemannZeta.zeroes, Set.mem_ofPred_eq, Set.mem_Ioo,
      Set.mem_Icc]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, ⟨h2.le, h3.le⟩, h4⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      obtain ⟨g1, g2⟩ := hgap ρ h4 h1.1 h1.2
      exact ⟨h1, ⟨lt_of_le_of_ne h2 (Ne.symm g2), lt_of_le_of_ne h3 g1⟩, h4⟩
  have hfin : Z'.Finite := by rw [hZ'eq]; exact zeroes_rect_finite (-T) T
  have h1R : (1 : ℂ) ∈ R := (hR 1).2 ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
  have hZsub : Z' ⊆ R := by
    intro ρ hρ
    simp only [Z', riemannZeta.zeroes_rect, riemannZeta.zeroes, Set.mem_ofPred_eq, Set.mem_Ioo] at hρ
    have := hcrit ρ hρ.2.2 hρ.1.1 hρ.1.2
    exact (hR ρ).2 ⟨by rw [this]; norm_num, by rw [this]; norm_num, hρ.2.1.1.le, hρ.2.1.2.le⟩
  have h1notZ : (1 : ℂ) ∉ Z' := by
    intro h; simp only [Z', riemannZeta.zeroes_rect, Set.mem_ofPred_eq, Set.mem_Ioo] at h
    simp at h
  have hset : R ∩ {s | meromorphicOrderAt (FF x) s < 0} =
      insert (1 : ℂ) Z' ∩ {s | meromorphicOrderAt (FF x) s < 0} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hs, hpole⟩
      refine ⟨?_, hpole⟩
      by_cases hs1 : s = 1
      · left; exact hs1
      · right
        by_cases hζ : riemannZeta s = 0
        · have hsR := (hR s).1 hs
          have hre1 : s.re < 1 := by
            by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
          have hre0 : 0 < s.re := by linarith [hsR.1]
          obtain ⟨g1, g2⟩ := hgap s hζ hre0 hre1
          simp only [Z', riemannZeta.zeroes_rect, riemannZeta.zeroes, Set.mem_ofPred_eq, Set.mem_Ioo]
          exact ⟨⟨hre0, hre1⟩, ⟨lt_of_le_of_ne hsR.2.2.1 (Ne.symm g2),
            lt_of_le_of_ne hsR.2.2.2 g1⟩, hζ⟩
        · exact absurd hpole (not_lt.2 (hnonneg s hs hζ hs1))
    · rintro ⟨hs, hpole⟩
      refine ⟨?_, hpole⟩
      rcases hs with h | h
      · rw [h]; exact h1R
      · exact hZsub h
  have hpolesfin : (R ∩ {s | meromorphicOrderAt (FF x) s < 0}).Finite := by
    rw [hset]; exact (hfin.insert 1).subset Set.inter_subset_left
  have hrect := RectangleIntegral'_eq_sumResiduesIn
    (by simp [rz, rw']; norm_num) (by simp [rz, rw']; linarith) hmero hnoborder hpolesfin hsimple
  rw [hrect]
  -- the residues
  have hres1 : residue (FF x) 1 = x := by
    rw [residue_FF x hx one_ne_zero meromorphicOrderAt_riemannZeta_one]
    simp [wgt]
  have hresZ : ∀ ρ ∈ Z', residue (FF x) ρ = -(riemannZeta.order ρ : ℂ) * wgt x ρ := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := hne0 ρ (hZsub hρ)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAt_riemannZeta_ne_top ρ)
    have : riemannZeta.order ρ = n := by
      unfold riemannZeta.order; rw [← hn]; rfl
    rw [residue_FF x hx hρ0 hn.symm, this]
  have h1notZF : (1 : ℂ) ∉ hfin.toFinset := by rw [hfin.mem_toFinset]; exact h1notZ
  rw [sumResiduesIn_inter_eq_of_set_eq hset ?_]
  · rw [show insert (1 : ℂ) Z' = ((insert (1 : ℂ) hfin.toFinset : Finset ℂ) : Set ℂ) by
          rw [Finset.coe_insert, hfin.coe_toFinset], sumResiduesIn, Finset.tsum_subtype',
      Finset.sum_insert h1notZF, hres1]
    have hZF : hfin.toFinset = Z (-T) T := by
      ext ρ; rw [Set.Finite.mem_toFinset, hZ'eq]; simp [Z]
    rw [hZF]
    have hsum : ∑ z ∈ Z (-T) T, residue (FF x) z
        = ∑ z ∈ Z (-T) T, -(wgt x z * (riemannZeta.order z : ℂ)) :=
      Finset.sum_congr rfl fun z hz => by
        have : z ∈ Z' := by rw [← hfin.mem_toFinset, hZF]; exact hz
        rw [hresZ z this]; ring
    rw [hsum, Finset.sum_neg_distrib]
    ring
  · intro s hs hs_not
    have hsbox : s ∈ R := by
      rcases Set.mem_insert_iff.mp hs with h1 | hZ
      · rw [h1]; exact h1R
      · exact hZsub hZ
    have hord : 0 ≤ meromorphicOrderAt (FF x) s := not_lt.mp (by simpa using hs_not)
    exact residue_eq_zero_of_not_pole_of_meromorphicAt (hmero s hsbox) hord

end

end E4RH
