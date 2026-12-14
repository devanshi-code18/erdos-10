import E3.StripleInterface

/-!
# Theorem S‴ (`thm:barriers-Striple`): statement with `E = H − 3 − ⌈log₂K⌉`, from the core form

`thmStriple_of_core : StripleCore → ∀ c' ∈ (0,1/3), TheoremStriple c'`.
-/

namespace E3

namespace S3

open Finset Real

/-- Paper v26, Theorem S‴: middle primes have orders in `(Z₁, H^η)` dividing one `P_mid ≤ H^{1-ε}`;
at least `c E^K/log H` survivors in `[0,E)^K`, `c = c(η,K) > 0`. -/
def TheoremStriple (c' : ℝ) : Prop :=
  ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 →
  ∃ K : ℕ, Even K ∧ ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 1 ≤ A → ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P : Finset ℕ) (r : ℕ → ℕ) (Pmid : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) → 1 ≤ Pmid → (Pmid : ℝ) ≤ (H : ℝ) ^ (1 - ε) →
      (∀ q ∈ P, (ord2 q : ℝ) ≤ Real.exp (Real.log H ^ c') ∨ (H : ℝ) ^ η ≤ ord2 q ∨
        (Real.exp (Real.log H ^ c') < ord2 q ∧ (ord2 q : ℝ) < (H : ℝ) ^ η ∧ ord2 q ∣ Pmid)) →
      c * (boxLenE H K : ℝ) ^ K / Real.log H ≤ boxSurvivors K (boxLenE H K) P r

/-- `(2E)^{1-ε} ≤ E^{1-ε/2}` once `E^{ε/2} ≥ 2`. -/
lemma two_mul_rpow_le (E ε : ℝ) (hE : 1 ≤ E) (hε : 0 < ε) (hε1 : ε < 1) (h2 : 2 ≤ E ^ (ε / 2)) :
    (2 * E) ^ (1 - ε) ≤ E ^ (1 - ε / 2) := by
  have hEpos : 0 < E := by linarith
  rw [Real.mul_rpow (by norm_num) hEpos.le]
  have h1 : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h3 : E ^ (1 - ε / 2) = E ^ (ε / 2) * E ^ (1 - ε) := by rw [← Real.rpow_add hEpos]; ring_nf
  rw [h3]
  have h4 : 0 ≤ E ^ (1 - ε) := by positivity
  calc (2 : ℝ) ^ (1 - ε) * E ^ (1 - ε) ≤ 2 * E ^ (1 - ε) := mul_le_mul_of_nonneg_right h1 h4
    _ ≤ E ^ (ε / 2) * E ^ (1 - ε) := mul_le_mul_of_nonneg_right h2 h4

theorem thmStriple_of_core (hcore : StripleCore) (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) :
    TheoremStriple c' := by
  intro η ε hη hη1 hε hε1
  set δ : ℝ := (c' + 1 / 3) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ3 : δ < 1 / 3 := by rw [hδdef]; linarith
  have hcδ : c' < δ := by rw [hδdef]; linarith
  obtain ⟨K, hKe, c, hc, hA⟩ := hcore δ η (ε / 2) hδ hδ3 hη hη1 (by linarith) (by linarith)
  refine ⟨K, hKe, c, hc, fun A hA1 => ?_⟩
  obtain ⟨N₀, hN⟩ := hA (2 * A) (by linarith)
  obtain ⟨Hs, hS⟩ := sprime_scales c' δ hc' hcδ K
  set T2 : ℝ := Real.exp (2 * Real.log 2 / ε) with hT2
  refine ⟨max (max Hs (2 * N₀ + 2)) (max 4 (2 * T2 + 2)), fun H hH P r Pmid hP hprod hPm1 hPmH hcls => ?_⟩
  have hHs : Hs ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHN : 2 * N₀ + 2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH4 : (4 : ℝ) ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hHT : 2 * T2 + 2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
  obtain ⟨hE2, hlogE, hZE⟩ := hS H hHs
  set E := boxLenE H K with hEdef
  have hEH : (E : ℝ) ≤ H := by
    rw [hEdef]; unfold boxLenE; exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hEN : N₀ ≤ (E : ℝ) := by linarith
  have hE1 : (1 : ℝ) ≤ E := by linarith
  have hEpos : (0 : ℝ) < E := by linarith
  have hHpos : (0 : ℝ) < H := by linarith
  have hprodE : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (2 * A * (E : ℝ)) := by
    refine le_trans hprod (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith
  -- P_mid ≤ E^{1-ε/2}
  have hET : T2 ≤ E := by linarith
  have hE2ε : 2 ≤ (E : ℝ) ^ (ε / 2) := by
    have h1 : 2 * Real.log 2 / ε ≤ Real.log E := by
      rw [← Real.exp_le_exp, Real.exp_log hEpos]; exact hET
    rw [div_le_iff₀ hε] at h1
    have h2 : Real.log 2 ≤ ε / 2 * Real.log E := by
      have e : ε / 2 * Real.log E = (Real.log E * ε) / 2 := by ring
      rw [e]; linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε / 2 * Real.log E) := Real.exp_le_exp.2 h2
      _ = (E : ℝ) ^ (ε / 2) := (rpow_eq_exp_log hEpos _).symm
  have hPmE : (Pmid : ℝ) ≤ (E : ℝ) ^ (1 - ε / 2) := by
    refine le_trans hPmH (le_trans ?_ (two_mul_rpow_le E ε hE1 hε hε1 hE2ε))
    exact Real.rpow_le_rpow hHpos.le (by linarith) (by linarith)
  have hηE : (E : ℝ) ^ η ≤ (H : ℝ) ^ η := Real.rpow_le_rpow hEpos.le hEH hη.le
  have hZ1 : Real.exp (Real.log H ^ c') ≤ MS.Z1 δ E := by unfold MS.Z1; exact hZE
  have hcore' := hN E hEN P r Pmid hP hprodE hPm1 hPmE (fun q hq => by
    rcases hcls q hq with h | h | h
    · exact Or.inl (le_trans h hZ1)
    · exact Or.inr (Or.inl (le_trans hηE h))
    · rcases le_or_gt (ord2 q : ℝ) (MS.Z1 δ E) with h1 | h1
      · exact Or.inl h1
      rcases le_or_gt ((E : ℝ) ^ η) (ord2 q) with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2, h.2.2⟩))
  refine le_trans ?_ hcore'
  have hlogE0 : 0 < Real.log E := by
    have : (2 : ℝ) ≤ E := by linarith
    exact Real.log_pos (by linarith)
  have hlogEH : Real.log E ≤ Real.log H := Real.log_le_log hEpos hEH
  exact div_le_div_of_nonneg_left (by positivity) hlogE0 hlogEH

end S3

end E3
