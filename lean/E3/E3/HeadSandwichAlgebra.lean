import E3.HeadSandwichCells

/-! # Error accounting for the head insertion -/

namespace E3.HeadSandwich

lemma cplxMean_mono {K M : ℕ} {f g : (Fin K → ℕ) → ℝ} (h : ∀ x, f x ≤ g x) :
    MS.cplxMean K M f ≤ MS.cplxMean K M g := by
  rw [← boxMean_eq_cplxMean, ← boxMean_eq_cplxMean]
  exact boxMean_mono h

lemma cplxMean_sub {K M : ℕ} (f g : (Fin K → ℕ) → ℝ) :
    MS.cplxMean K M (fun x => f x - g x) = MS.cplxMean K M f - MS.cplxMean K M g := by
  simp_rw [← boxMean_eq_cplxMean, boxMean_sub]

/-- Transfer for a bracketed function, allowing a discrepancy between the original head and the
head with deleted tests. All error terms refer to the same laws as the claimed conclusion. -/
theorem bracket_transfer {K E M : ℕ} (F F₀ Pm Pp T : (Fin K → ℕ) → ℝ) (δ τ σ : ℝ)
    (hF : ∀ x, F x ≤ F₀ x) (hT : ∀ x, F₀ x - F x ≤ T x)
    (hbr : ∀ x, Pm x ≤ F₀ x ∧ F₀ x ≤ Pp x)
    (hGap : MS.cplxMean K M (fun x => Pp x - Pm x) ≤ δ)
    (hm : |boxMean K E Pm - MS.cplxMean K M Pm| ≤ τ)
    (hp : |boxMean K E Pp - MS.cplxMean K M Pp| ≤ τ)
    (hBT : boxMean K E T ≤ σ) (hUT : MS.cplxMean K M T ≤ σ) :
    |boxMean K E F - MS.cplxMean K M F| ≤ δ + τ + σ := by
  have hB₁ := boxMean_mono (E := E) (fun x => (hbr x).1)
  have hB₂ := boxMean_mono (E := E) (fun x => (hbr x).2)
  have hU₁ := cplxMean_mono (M := M) (fun x => (hbr x).1)
  have hU₂ := cplxMean_mono (M := M) (fun x => (hbr x).2)
  have hBD := boxMean_mono (E := E) hT
  have hUD := cplxMean_mono (M := M) hT
  have hBF := boxMean_mono (E := E) hF
  have hUF := cplxMean_mono (M := M) hF
  rw [boxMean_sub] at hBD
  rw [cplxMean_sub] at hGap hUD
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  apply abs_le.mpr
  constructor <;> linarith

/-- Mixed expectation for a bracketed function in the box. The loss from touched tests is
measured both before and after the tail conditions. -/
theorem bracket_mixed {K E : ℕ} (F F₀ Pm Pp T v : (Fin K → ℕ) → ℝ)
    (d δ σ σ' ε : ℝ) (hd : 0 < d) (hv : ∀ x, 0 ≤ v x)
    (hF : ∀ x, F x ≤ F₀ x) (hT : ∀ x, F₀ x - F x ≤ T x)
    (hbr : ∀ x, Pm x ≤ F₀ x ∧ F₀ x ≤ Pp x)
    (hGap : boxMean K E (fun x => Pp x - Pm x) ≤ δ)
    (hm : |boxMean K E (fun x => Pm x * v x) - boxMean K E Pm / d| ≤ ε)
    (hp : |boxMean K E (fun x => Pp x * v x) - boxMean K E Pp / d| ≤ ε)
    (hBT : boxMean K E T ≤ σ) (hMT : boxMean K E (fun x => T x * v x) ≤ σ' / d) :
    |boxMean K E (fun x => F x * v x) - boxMean K E F / d| ≤ (δ + max σ σ') / d + ε := by
  have hB₁ := boxMean_mono (E := E) (fun x => (hbr x).1)
  have hB₂ := boxMean_mono (E := E) (fun x => (hbr x).2)
  have hM₁ := boxMean_mono (E := E) (fun x => mul_le_mul_of_nonneg_right (hbr x).1 (hv x))
  have hM₂ := boxMean_mono (E := E) (fun x => mul_le_mul_of_nonneg_right (hbr x).2 (hv x))
  have hBF := boxMean_mono (E := E) hF
  have hBD := boxMean_mono (E := E) hT
  have hMF := boxMean_mono (E := E) (fun x => mul_le_mul_of_nonneg_right (hF x) (hv x))
  have hMD := boxMean_mono (E := E) (fun x => mul_le_mul_of_nonneg_right (hT x) (hv x))
  rw [boxMean_sub] at hGap hBD
  simp only [sub_mul, boxMean_sub] at hMD
  have hU : boxMean K E Pp - boxMean K E F ≤ δ + σ := by linarith
  have hD : boxMean K E F - boxMean K E Pm ≤ δ := by linarith
  have hU' := div_le_div_of_nonneg_right hU hd.le
  have hD' := div_le_div_of_nonneg_right hD hd.le
  rw [sub_div, add_div] at hU'
  rw [sub_div] at hD'
  have hσ := div_le_div_of_nonneg_right (le_max_left σ σ') hd.le
  have hσ' := div_le_div_of_nonneg_right (le_max_right σ σ') hd.le
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  rw [add_div]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end E3.HeadSandwich
