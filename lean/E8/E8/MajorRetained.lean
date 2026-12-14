import E8.CharacterMajor
import E8.DiscardedZeros
import E8.ZeroMass

/-!
# Major arcs with precisely the retained global zero occurrences

The local sums over characters of level `q` are reindexed by the actual
conductor, primitive character, zero location, and multiplicity index. The
remaining low-real-part band is estimated using the unit-height count and
absorbed in the existing pointwise error.
-/

namespace E8.MajorRetained

open Finset DirichletCharacter
open scoped ContDiff
open E8.CharacterMajor
open E8.Archimedes (Cutoff I Fρ)
open E8.ConductorEnergy (principalCoeff)

set_option autoImplicit false

noncomputable section

/-- A local occurrence records the character at level `q`, not its primitive source. -/
private abbrev LocalOccurrence (q : ℕ) := Σ _χ : DirichletCharacter ℂ q, Σ _ρ : ℂ, ℕ

private def occurrenceOf {q : ℕ} [NeZero q] (x : LocalOccurrence q) : DirichletZeroOccurrence :=
  ⟨conductorPos x.1, x.1.primitiveCharacter, x.2.1, x.2.2⟩

private def decode (q : ℕ) (z : DirichletZeroOccurrence) : LocalOccurrence q :=
  ⟨if h : (z.1 : ℕ) ∣ q then changeLevel h z.2.1 else 1, z.2.2.1, z.2.2.2⟩

private theorem decode_occurrenceOf {q : ℕ} [NeZero q] (x : LocalOccurrence q) :
    decode q (occurrenceOf x) = x := by
  rcases x with ⟨χ, ρ, k⟩
  change (⟨if h : χ.conductor ∣ q then changeLevel h χ.primitiveCharacter else 1, ρ, k⟩ :
    LocalOccurrence q) = ⟨χ, ρ, k⟩
  rw [dite_eq_left χ.conductor_dvd_level, changeLevel_primitiveCharacter]

private theorem occurrence_congr_level {r s : ℕ+} (h : (r : ℕ) = (s : ℕ))
    {χ : DirichletCharacter ℂ (r : ℕ)} {ψ : DirichletCharacter ℂ (s : ℕ)}
    (hc : changeLevel (dvd_of_eq h) χ = ψ) (ρ : ℂ) (k : ℕ) :
    (⟨r, χ, ρ, k⟩ : DirichletZeroOccurrence) = ⟨s, ψ, ρ, k⟩ := by
  have he : r = s := Subtype.ext h
  subst s
  simp only [changeLevel_self] at hc
  subst ψ
  rfl

/-- Lifting a primitive character to `q` and reading back its conductor and
primitive source recovers the exact same occurrence, including the index. -/
private theorem occurrenceOf_decode {q : ℕ} [NeZero q] (z : DirichletZeroOccurrence)
    (hd : (z.1 : ℕ) ∣ q) (hprim : z.2.1.IsPrimitive) : occurrenceOf (decode q z) = z := by
  rcases z with ⟨r, ψ, ρ, k⟩
  unfold decode
  rw [dite_eq_left hd]
  let χ := changeLevel hd ψ
  have hc : χ.conductor = (r : ℕ) := (conductor_changeLevel ψ hd).trans hprim
  have hχ : changeLevel (dvd_of_eq hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) hd
    calc
      changeLevel hd (changeLevel (dvd_of_eq hc) χ.primitiveCharacter) =
          changeLevel (dvd_trans (dvd_of_eq hc) hd) χ.primitiveCharacter :=
        (changeLevel_trans χ.primitiveCharacter (dvd_of_eq hc) hd).symm
      _ = χ := χ.changeLevel_primitiveCharacter
  exact occurrence_congr_level (r := conductorPos χ) (s := r) hc hχ ρ k

private def localCodes {q : ℕ} [NeZero q] {T : ℝ} (Z : ZeroFamily q T) : Finset (LocalOccurrence q) :=
  (univ : Finset (DirichletCharacter ℂ q)).sigma fun χ =>
    ((Z χ).toFinset.filter (fun ρ => (4 / 5 : ℝ) < ρ.re)).sigma fun ρ =>
      range (dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ)

private theorem occurrence_mem_iff {q : ℕ} [NeZero q] {P T : ℝ} (hqP : (q : ℝ) ≤ P)
    (Z : ZeroFamily q T) (x : LocalOccurrence q) :
    occurrenceOf x ∈ retainedZeroOccurrences P T ↔ x ∈ localCodes Z := by
  rcases x with ⟨χ, ρ, k⟩
  have hcq : (χ.conductor : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  constructor
  · rintro ⟨_, _, hZero, hRe, hT, hMult⟩
    exact mem_sigma.mpr ⟨mem_univ _, mem_sigma.mpr ⟨
      mem_filter.mpr ⟨(Z χ).mem_toFinset.mpr ⟨hZero, hT⟩, hRe⟩, mem_range.mpr hMult⟩⟩
  · intro hx
    obtain ⟨_, h⟩ := mem_sigma.mp hx
    obtain ⟨hρ, hk⟩ := mem_sigma.mp h
    obtain ⟨hρZ, hRe⟩ := mem_filter.mp hρ
    obtain ⟨hZero, hT⟩ := (Z χ).mem_toFinset.mp hρZ
    exact ⟨hcq.trans hqP, χ.primitiveCharacter_isPrimitive, hZero, hRe, hT, mem_range.mp hk⟩

/-- The local retained term with multiplicity attached to the location. -/
def localRetained {q : ℕ} [NeZero q] {T : ℝ} (Z : ZeroFamily q T)
    (χ : DirichletCharacter ℂ q) (w : Cutoff) (Y β : ℝ) : ℂ :=
  ∑ ρ ∈ (Z χ).toFinset with (4 / 5 : ℝ) < ρ.re,
    (dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ : ℂ) * archWindowF w.w Y β ρ

/-- The local discarded term (including real part exactly `4/5`). -/
def localDiscarded {q : ℕ} [NeZero q] {T : ℝ} (Z : ZeroFamily q T)
    (χ : DirichletCharacter ℂ q) (w : Cutoff) (Y β : ℝ) : ℂ :=
  ∑ ρ ∈ (Z χ).toFinset with ρ.re ≤ (4 / 5 : ℝ),
    (dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ : ℂ) * archWindowF w.w Y β ρ

theorem allZeroKernel_eq_retained_add_discarded {q : ℕ} [NeZero q] {T : ℝ} (Z : ZeroFamily q T)
    (χ : DirichletCharacter ℂ q) (w : Cutoff) (Y β : ℝ) :
    allZeroKernel χ w Y β (Z χ) = localRetained Z χ w Y β + localDiscarded Z χ w Y β :=
  archWindow_split_zero_sum (r := conductorPos χ) χ.primitiveCharacter w.w Y β (Z χ).toFinset

/-- One retained occurrence has weight one, not the multiplicity of its zero. -/
def occurrenceTerm (w : Cutoff) (Y β : ℝ) (q a : ℕ) (z : DirichletZeroOccurrence) : ℂ :=
  E8.Gauss.zeroCoeff z.2.1 q a * Fρ w Y z.2.2.1 β

/-- The actual retained sum over the global family from I4. -/
def retainedPart (S : Finset DirichletZeroOccurrence) (w : Cutoff) (Y β : ℝ) (q a : ℕ) : ℂ :=
  ∑ z ∈ S, occurrenceTerm w Y β q a z

/-- Exact conversion from local height-truncated zeros to the global retained
occurrences. Terms with conductor not dividing `q` vanish by definition. -/
theorem retained_sum_reindex {q : ℕ} [NeZero q] {P T : ℝ} (hqP : (q : ℝ) ≤ P)
    (Z : ZeroFamily q T) (hfin : (retainedZeroOccurrences P T).Finite)
    (w : Cutoff) (Y β : ℝ) (a : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * localRetained Z χ w Y β) =
      retainedPart hfin.toFinset w Y β q a := by
  classical
  let S := hfin.toFinset.filter (fun z => (z.1 : ℕ) ∣ q)
  have hglobal : retainedPart hfin.toFinset w Y β q a = ∑ z ∈ S, occurrenceTerm w Y β q a z := by
    unfold retainedPart
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro z hz hnot
    have hnd : ¬ (z.1 : ℕ) ∣ q := fun hd => hnot (mem_filter.mpr ⟨hz, hd⟩)
    simp [occurrenceTerm, E8.Gauss.zeroCoeff, hnd]
  have hreindex : (∑ x ∈ localCodes Z, occurrenceTerm w Y β q a (occurrenceOf x)) =
      ∑ z ∈ S, occurrenceTerm w Y β q a z := by
    refine sum_bij (fun x _ => occurrenceOf x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_filter.mpr ⟨hfin.mem_toFinset.mpr ((occurrence_mem_iff hqP Z x).2 hx),
        x.1.conductor_dvd_level⟩
    · intro x _ y _ hxy
      simpa only [decode_occurrenceOf] using congrArg (decode q) hxy
    · intro z hz
      obtain ⟨hz, hd⟩ := mem_filter.mp hz
      have hglob := hfin.mem_toFinset.mp hz
      have he : occurrenceOf (decode q z) = z := occurrenceOf_decode z hd hglob.2.1
      exact ⟨decode q z, (occurrence_mem_iff hqP Z _).1 (he.symm ▸ hglob), he⟩
  rw [hglobal, ← hreindex, localCodes, sum_sigma]
  apply sum_congr rfl
  intro χ _
  rw [sum_sigma, localRetained, mul_sum]
  apply sum_congr rfl
  intro ρ _
  simp only [occurrenceOf, occurrenceTerm, sum_const, card_range, nsmul_eq_mul, archWindowF_eq_Fρ]
  rw [characterCoeff_eq_zeroCoeff χ a]
  change E8.Gauss.zeroCoeff (r := χ.conductor) χ.primitiveCharacter q a *
      ((dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ : ℂ) * Fρ w Y ρ β) =
    (dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ : ℂ) *
      (E8.Gauss.zeroCoeff (r := χ.conductor) χ.primitiveCharacter q a * Fρ w Y ρ β)
  exact mul_left_comm _ _ _

/-- Combined discarded zero sum at one denominator. -/
def discardedPart {q : ℕ} [NeZero q] {T : ℝ} (Z : ZeroFamily q T)
    (w : Cutoff) (Y β : ℝ) (a : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * localDiscarded Z χ w Y β

/-- Pointwise approximation with the exact global retained family. -/
def retainedApprox (S : Finset DirichletZeroOccurrence) (w : Cutoff) (Y β : ℝ) (q a : ℕ) : ℂ :=
  principalCoeff q * I w Y β - retainedPart S w Y β q a

/-- Splitting the local height-truncated sum and replacing its high-real-part
band by the global occurrence sum is an exact identity. -/
theorem majorApprox_eq_retained_sub_discarded {q : ℕ} [NeZero q] {P T : ℝ}
    (hqP : (q : ℝ) ≤ P) (Z : ZeroFamily q T) (hfin : (retainedZeroOccurrences P T).Finite)
    (w : Cutoff) (Y β : ℝ) (a : ℕ) :
    majorApprox w Y β a Z = retainedApprox hfin.toFinset w Y β q a - discardedPart Z w Y β a := by
  unfold majorApprox retainedApprox discardedPart
  simp_rw [allZeroKernel_eq_retained_add_discarded Z, mul_add]
  rw [sum_add_distrib, retained_sum_reindex hqP Z hfin w Y β a, archWindowI_eq_I]
  ring

/-- Sum the per-character discarded estimate against the proven Gauss
coefficient bound. The two square-root cutoff factors combine to `P`. -/
theorem discardedPart_bound (hCount : DirichletUnitHeightCount) (w : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y P T β : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
      2 ≤ Y → 1 ≤ P → 0 ≤ T → T ≤ Y → (q : ℝ) ≤ Y → (q : ℝ) ≤ P →
      Y * |β| ≤ 2 * P → ∀ Z : ZeroFamily q T,
      ‖discardedPart Z w Y β a‖ ≤ C * Y ^ (4 / 5 : ℝ) * P * Real.log Y := by
  classical
  have hw : ContDiff ℝ 2 w.w := w.smooth.of_le (by simp)
  have hs (t : ℝ) (ht : t < 1 / 2 ∨ 3 < t) : w.w t = 0 := by
    apply w.zero_off
    intro hm
    exact ht.elim (not_lt_of_ge hm.1) (not_lt_of_ge hm.2)
  obtain ⟨C, hC, hDiscard⟩ := discardedDirichletZeros_truncated_sum_bound hCount hw hs
  refine ⟨C, hC, fun Y P T β q _ a hY hP hT hTY hqY hqP hβ Z => ?_⟩
  have hYp : 0 < Y := by linarith
  let E := C * Y ^ (4 / 5 : ℝ) * Real.sqrt P * Real.log Y
  have hE : 0 ≤ E := by unfold E; positivity [Real.log_nonneg (show 1 ≤ Y by linarith)]
  have hlocal (χ : DirichletCharacter ℂ q) : ‖localDiscarded Z χ w Y β‖ ≤ E := by
    have hrq : (χ.conductor : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    unfold localDiscarded
    simp_rw [archWindowF_eq_oscillation_zeroIntegral hYp hs]
    exact hDiscard (conductorPos χ) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      Y P T β hY hP hT hTY (hrq.trans hqY) hβ (Z χ)
  have hφ : Real.sqrt (q.totient : ℝ) ≤ Real.sqrt P := Real.sqrt_le_sqrt
    ((show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hqP)
  unfold discardedPart
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖characterCoeff a χ‖ * E := by
      exact sum_le_sum (fun χ _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hlocal χ) (norm_nonneg _))
    _ = (∑ χ : DirichletCharacter ℂ q, ‖characterCoeff a χ‖) * E := (sum_mul ..).symm
    _ ≤ Real.sqrt P * E := mul_le_mul_of_nonneg_right ((sum_norm_characterCoeff_le a).trans hφ) hE
    _ = _ := by
      have hsq := Real.sq_sqrt (show 0 ≤ P by linarith)
      dsimp [E]
      calc
        _ = C * Y ^ (4 / 5 : ℝ) * (Real.sqrt P) ^ 2 * Real.log Y := by ring
        _ = _ := by rw [hsq]

/-- Pointwise major-arc theorem for any supplied finiteness proof of the global
retained family. The discarded band is absorbed into the same remainder. -/
theorem pointwise_majorArc_retained_of_finite (hI3 : I3) (hCount : DirichletUnitHeightCount)
    (w : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y β : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
      128 ≤ Y → (q : ℝ) ≤ paperCutoff Y → a.Coprime q →
      |β| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y) →
      ∀ hfin : (retainedZeroOccurrences (paperCutoff Y) (paperHeight Y)).Finite,
        ‖primeSum w Y ((a : ℝ) / q + β) - retainedApprox hfin.toFinset w Y β q a‖ ≤
          C * Y ^ remainderExponent * Real.log Y ^ 2 := by
  obtain ⟨C₁, hC₁, hFull⟩ := pointwise_majorArc hI3 w
  obtain ⟨C₂, hC₂, hDiscard⟩ := discardedPart_bound hCount w
  refine ⟨C₁ + C₂, by positivity, fun Y β q _ a hY hq ha hβ hfin => ?_⟩
  have hYp : 0 < Y := by linarith
  have hY₁ : 1 ≤ Y := by linarith
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq₀ : (0 : ℝ) < q := by positivity
  have hqY : (q : ℝ) ≤ Y := hq.trans <| by
    simpa only [paperCutoff, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hY₁ (show θ ≤ (1 : ℝ) by norm_num [θ]))
  have hP₁ : (1 : ℝ) ≤ paperCutoff Y := Real.one_le_rpow hY₁ (by norm_num [θ])
  have hT₀ : 0 ≤ paperHeight Y := by unfold paperHeight; positivity
  have hTY : paperHeight Y ≤ Y := (paperHeight_le_half (by linarith)).trans (by linarith)
  have hβwidth : Y * |β| ≤ 2 * paperCutoff Y := by
    calc
      _ ≤ Y * (2 * paperCutoff Y / ((q : ℝ) * Y)) := mul_le_mul_of_nonneg_left hβ hYp.le
      _ = 2 * paperCutoff Y / (q : ℝ) := by field_simp
      _ ≤ _ := div_le_self (by unfold paperCutoff; positivity) hq₁
  obtain ⟨Z, h⟩ := hFull Y β q a hY hq ha hβ
  have hD := hDiscard Y (paperCutoff Y) (paperHeight Y) β q a (by linarith) hP₁ hT₀ hTY hqY hq hβwidth Z
  have he : Y ^ (4 / 5 : ℝ) * paperCutoff Y ≤ Y ^ remainderExponent := by
    rw [paperCutoff, ← Real.rpow_add hYp]
    exact Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num [remainderExponent, heightExponent, θ])
  have hlog : (1 : ℝ) ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show 3 ≤ Y by linarith))
  have hlog₂ : Real.log Y ≤ Real.log Y ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ Real.log Y by linarith) (sub_nonneg.mpr hlog)]
  have hD' : ‖discardedPart Z w Y β a‖ ≤ C₂ * Y ^ remainderExponent * Real.log Y ^ 2 := by
    refine hD.trans ?_
    rw [mul_assoc C₂]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left he hC₂.le
    · exact hlog₂
    · linarith
    · positivity
  have hIdentity := majorApprox_eq_retained_sub_discarded hq Z hfin w Y β a
  have heq : primeSum w Y ((a : ℝ) / q + β) - retainedApprox hfin.toFinset w Y β q a =
      (primeSum w Y ((a : ℝ) / q + β) - majorApprox w Y β a Z) - discardedPart Z w Y β a := by
    rw [hIdentity]
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add h hD').trans_eq (by ring))

/-- **Retained pointwise major-arc expansion at the paper's parameters.**
The same `hfin.toFinset` supplies the I4 weighted mass and every major-arc sum,
with uniform error `O(Y^(233/250) log² Y)`. -/
theorem pointwise_majorArc_retained (hI3 : I3) (hI4 : I4) (hCount : DirichletUnitHeightCount)
    (w : Cutoff) :
    ∃ C Cmass : ℝ, 0 < C ∧ 0 < Cmass ∧ ∀ Y : ℝ, (3 : ℝ) ^ (500 : ℕ) ≤ Y →
      ∃ hfin : (retainedZeroOccurrences (paperCutoff Y) (paperHeight Y)).Finite,
        (∑ z ∈ hfin.toFinset, Y ^ (occurrenceRealPart z - 1)) ≤ Cmass ∧
        ∀ (β : ℝ) (q : ℕ) [NeZero q] (a : ℕ), (q : ℝ) ≤ paperCutoff Y → a.Coprime q →
          |β| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y) →
          ‖primeSum w Y ((a : ℝ) / q + β) - retainedApprox hfin.toFinset w Y β q a‖ ≤
            C * Y ^ remainderExponent * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hb⟩ := pointwise_majorArc_retained_of_finite hI3 hCount w
  obtain ⟨Cm, hCm, hMass⟩ := step3_logFree_zeroMass_paperParameters hI4
  refine ⟨C, Cm, hC, hCm, fun Y hY => ?_⟩
  have hY₁₂₈ : (128 : ℝ) ≤ Y := (show (128 : ℝ) ≤ (3 : ℝ) ^ (5 : ℕ) by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by decide : (5 : ℕ) ≤ 500)).trans hY)
  obtain ⟨hfin, he⟩ := hMass Y hY
  exact ⟨hfin, he, fun β q _ a hq ha hβ => hb Y β q a hY₁₂₈ hq ha hβ hfin⟩

end

end E8.MajorRetained
