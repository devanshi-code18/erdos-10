import E4.Optim

/-!
# Selberg's mean value theorem (named input) and the count of poor windows

`SelbergMeanValue` is the input used in the proof of Theorem 6.6 (`thm:growing-rh`):
under the Riemann hypothesis,
`∫_X^{2X} (ψ(x+h) - ψ(x) - h)² dx ≪ h X log² X`, uniformly for `1 ≤ h ≤ X`
(Selberg 1943; uniform form Saffari–Vaughan 1977). It is a hypothesis here, not proved.

`card_le_of_selberg`: a finite family of pairwise disjoint intervals `[a_i, a_i + h]` inside
`[X, 2X]`, on which `ψ(x+h) - ψ(x) ≤ h/2`, has at most `4 C X log² X / h²` members.
-/

namespace E4

open Real MeasureTheory Set Chebyshev

/-- **Selberg's mean value theorem** for primes in short intervals, in the uniform form used in
the paper: there are constants `C`, `X₀` such that for all `X ≥ X₀` and `1 ≤ h ≤ X`,
`∫_X^{2X} (ψ(x+h) - ψ(x) - h)² dx ≤ C h X (log X)²`.
Source: A. Selberg, *On the normal density of primes in small intervals, and the difference
between consecutive primes*, Arch. Math. Naturvid. 47 (1943), 87–105 (under RH); uniform in
`1 ≤ h ≤ X`: B. Saffari and R. C. Vaughan, *On the fractional parts of x/n and related
sequences II*, Ann. Inst. Fourier 27 (1977), 1–30. Here `ψ` is Mathlib's `Chebyshev.psi`. -/
def SelbergMeanValue : Prop :=
  ∃ C X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → 1 ≤ h → h ≤ X →
    ∫ x in X..2 * X, (ψ (x + h) - ψ x - h) ^ 2 ≤ C * h * X * log X ^ 2

/-- the same with `(log X)^k`, `k` fixed (`SelbergMeanValue` is the case `k = 2`) -/
def SelbergMeanValueK (k : ℕ) : Prop :=
  ∃ C X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → 1 ≤ h → h ≤ X →
    ∫ x in X..2 * X, (ψ (x + h) - ψ x - h) ^ 2 ≤ C * h * X * log X ^ k

lemma SelbergMeanValue.toK (h : SelbergMeanValue) : SelbergMeanValueK 2 := h

/-- the mean value bound for `X^th ≤ h ≤ X` only, with `(log X)^k` -/
def SelbergMeanValueR (k : ℕ) (th : ℝ) : Prop :=
  ∃ C X₀ : ℝ, ∀ X h : ℝ, X₀ ≤ X → X ^ th ≤ h → 1 ≤ h → h ≤ X →
    ∫ x in X..2 * X, (ψ (x + h) - ψ x - h) ^ 2 ≤ C * h * X * log X ^ k

lemma SelbergMeanValueK.toR {k : ℕ} (h : SelbergMeanValueK k) (th : ℝ) : SelbergMeanValueR k th := by
  obtain ⟨C, X₀, hC⟩ := h
  exact ⟨C, X₀, fun X h hX _ h1 h2 => hC X h hX h1 h2⟩

lemma psi_measurable : Measurable ψ := psi_mono.measurable

lemma integrableOn_sq_psi (h : ℝ) (hh : 0 ≤ h) (a b : ℝ) (hab : 0 ≤ a) :
    IntegrableOn (fun x => (ψ (x + h) - ψ x - h) ^ 2) (Icc a b) := by
  refine IntegrableOn.of_bound (C := (ψ (b + h) + h) ^ 2) (by simp) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact ((psi_measurable.comp (measurable_add_const h)).sub psi_measurable).sub_const _ |>.pow_const _
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have h1 : ψ x ≤ ψ (x + h) := psi_mono (by linarith)
    have h2 : ψ (x + h) ≤ ψ (b + h) := psi_mono (by linarith [hx.2])
    have h3 : 0 ≤ ψ x := psi_nonneg x
    rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith

/-- the integral over a family of disjoint poor windows -/
theorem card_le_of_selberg (C X h : ℝ) (k : ℕ) (hX : 0 ≤ X) (hh : 0 < h)
    (hsel : ∫ x in X..2 * X, (ψ (x + h) - ψ x - h) ^ 2 ≤ C * h * X * log X ^ k)
    {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (hsub : ∀ i ∈ S, Icc (a i) (a i + h) ⊆ Icc X (2 * X))
    (hdisj : Set.Pairwise (↑S) (Function.onFun Disjoint fun i => Icc (a i) (a i + h)))
    (hsmall : ∀ i ∈ S, ∀ x ∈ Icc (a i) (a i + h), ψ (x + h) - ψ x ≤ h / 2) :
    (S.card : ℝ) * h * (h / 2) ^ 2 ≤ C * h * X * log X ^ k := by
  set f : ℝ → ℝ := fun x => (ψ (x + h) - ψ x - h) ^ 2 with hf
  have hint : ∫ x in X..2 * X, f x = ∫ x in Icc X (2 * X), f x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hIoc : ∀ i ∈ S, 0 ≤ a i := by
    intro i hi; have := hsub i hi ⟨le_rfl, by linarith⟩; exact hX.trans this.1
  -- lower bound on each window
  have hwin : ∀ i ∈ S, h * (h / 2) ^ 2 ≤ ∫ x in Icc (a i) (a i + h), f x := by
    intro i hi
    have hc : ∫ _ in Icc (a i) (a i + h), (h / 2) ^ 2 = h * (h / 2) ^ 2 := by
      rw [setIntegral_const, volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    rw [← hc]
    apply setIntegral_mono_on (integrableOn_const (by simp)) (integrableOn_sq_psi h hh.le _ _ (hIoc i hi))
      measurableSet_Icc
    intro x hx
    have := hsmall i hi x hx
    show (h / 2) ^ 2 ≤ (ψ (x + h) - ψ x - h) ^ 2
    nlinarith
  have hU : ∫ x in ⋃ i ∈ S, Icc (a i) (a i + h), f x = ∑ i ∈ S, ∫ x in Icc (a i) (a i + h), f x :=
    integral_biUnion_finset S (fun i _ => measurableSet_Icc) hdisj
      (fun i hi => integrableOn_sq_psi h hh.le _ _ (hIoc i hi))
  have hmono : ∫ x in ⋃ i ∈ S, Icc (a i) (a i + h), f x ≤ ∫ x in Icc X (2 * X), f x := by
    apply setIntegral_mono_set (integrableOn_sq_psi h hh.le _ _ hX)
    · exact Filter.Eventually.of_forall (fun x => by show (0:ℝ) ≤ (ψ (x + h) - ψ x - h) ^ 2; positivity)
    · exact Filter.Eventually.of_forall (fun x hx => by
        simp only [Set.mem_iUnion] at hx
        obtain ⟨i, hi, hx⟩ := hx
        exact hsub i hi hx)
  have hsum : (S.card : ℝ) * (h * (h / 2) ^ 2) ≤ ∑ i ∈ S, ∫ x in Icc (a i) (a i + h), f x := by
    have := Finset.sum_le_sum hwin
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  calc (S.card : ℝ) * h * (h / 2) ^ 2 = (S.card : ℝ) * (h * (h / 2) ^ 2) := by ring
    _ ≤ _ := hsum
    _ = _ := hU.symm
    _ ≤ _ := hmono
    _ = _ := hint.symm
    _ ≤ _ := hsel

end E4
