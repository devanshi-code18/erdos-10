import E8.ConductorEnergy

/-!
# Induced Gauss sums (growing.tex, lines 75–81)

Möbius inclusion-exclusion enforces the new coprimality condition. In the
resulting divisor sum, complete lifts of residue classes modulo `r` cancel
unless the divisor is the entire extra factor `m`.
-/

namespace E8.Gauss

open Finset ArithmeticFunction
open E5 (ee ee_add ee_zero norm_ee)
open DirichletCharacter

set_option autoImplicit false

/-- A Gauss sum in the paper's range and positive-sign phase convention. -/
noncomputable def gaussRange (n : ℕ) (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ a ∈ range n, χ (a : ZMod n) * ee ((a : ℝ) / n)

private theorem sum_range_blocks (r j : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ range (r * j), f k = ∑ b ∈ range j, ∑ a ∈ range r, f (a + r * b) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    exact sum_congr rfl (fun a _ => by rw [Nat.add_comm])

/-- Complete lifts of the residue classes of `r` cancel unless `j = 1`. -/
theorem gauss_complete_lifts (r j : ℕ) (hr : 0 < r) (hj : 0 < j) (χ : DirichletCharacter ℂ r) :
    (∑ k ∈ range (r * j), χ (k : ZMod r) * ee ((k : ℝ) / (r * j : ℕ))) =
      if j = 1 then gaussRange r χ else 0 := by
  by_cases he : j = 1
  · subst j
    simp [gaussRange]
  rw [ite_eq_right he, sum_range_blocks]
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have hjR : (j : ℝ) ≠ 0 := by positivity
  have hterm (a b : ℕ) : χ ((a + r * b : ℕ) : ZMod r) * ee (((a + r * b : ℕ) : ℝ) / (r * j : ℕ)) =
      (χ (a : ZMod r) * ee ((a : ℝ) / (r * j : ℕ))) * ee ((b : ℝ) / j) := by
    have hz : ((a + r * b : ℕ) : ZMod r) = (a : ZMod r) := by push_cast; simp
    rw [hz, show (((a + r * b : ℕ) : ℝ) / (r * j : ℕ)) = (a : ℝ) / (r * j : ℕ) + (b : ℝ) / j by
      push_cast; field_simp, ee_add, mul_assoc]
  simp_rw [hterm]
  rw [sum_comm]
  have hgeo : ∑ b ∈ range j, ee ((b : ℝ) / j) = 0 := by
    have hnd : ¬ (j : ℤ) ∣ (1 : ℤ) := by
      intro hd
      have hd' : j ∣ 1 := by exact_mod_cast hd
      exact he (Nat.dvd_one.mp hd')
    simpa [hnd] using LowBlock.sum_ee_grid j hj (1 : ℤ)
  simp_rw [← mul_sum, hgeo, mul_zero, sum_const_zero]

private theorem moebius_sum (n : ℕ) :
    ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  exact h

private theorem moebius_indicator (m n : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors.filter (fun d => d ∣ n), (moebius d : ℂ)) =
      if n.Coprime m then 1 else 0 := by
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right n hm
  have he : m.divisors.filter (fun d => d ∣ n) = (Nat.gcd n m).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, hg.ne'⟩, fun h => ⟨⟨h.1.2, hm.ne'⟩, h.1.1⟩⟩
  rw [he, ← Int.cast_sum, moebius_sum]
  change (((if n.Coprime m then (1 : ℤ) else 0) : ℤ) : ℂ) = _
  split_ifs <;> simp

/-- Extension to `r*m` agrees with the original value times the new coprimality
indicator; nonunits already discarded by `χ` do not need to be excluded twice. -/
theorem changeLevel_mul_moebius (r m : ℕ) (hm : 0 < m)
    (χ : DirichletCharacter ℂ r) (n : ℕ) :
    (changeLevel (dvd_mul_right r m) χ) (n : ZMod (r * m)) =
      χ (n : ZMod r) * ∑ d ∈ m.divisors.filter (fun d => d ∣ n), (moebius d : ℂ) := by
  rw [moebius_indicator m n hm]
  by_cases hc : n.Coprime (r * m)
  · have hcm : n.Coprime m := (Nat.coprime_mul_iff_right.mp hc).2
    have hi : IsCoprime (n : ℤ) ((r * m : ℕ) : ℤ) := by
      simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] using hc
    rw [ite_eq_left hcm, mul_one]
    simpa only [Int.cast_natCast] using changeLevel_eq_cast_of_dvd' χ (dvd_mul_right r m) hi
  · rw [(changeLevel (dvd_mul_right r m) χ).map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
    by_cases hcm : n.Coprime m
    · have hcr : ¬ n.Coprime r := fun h => hc (Nat.coprime_mul_iff_right.mpr ⟨h, hcm⟩)
      rw [ite_eq_left hcm, χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hcr), zero_mul]
    · rw [ite_eq_right hcm, mul_zero]

private theorem gauss_divisor_term {r m d : ℕ} (hr : 0 < r) (hm : 0 < m) (hd : d ∈ m.divisors)
    (χ : DirichletCharacter ℂ r) :
    (∑ n ∈ (range (r * m)).filter (fun n => d ∣ n), χ (n : ZMod r) * ee ((n : ℝ) / (r * m : ℕ))) =
      χ (d : ZMod r) * (if m / d = 1 then gaussRange r χ else 0) := by
  let j := m / d
  have hdD : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hj : 0 < j := Nat.div_pos (Nat.le_of_dvd hm hdD) hd0
  have hsize : r * m = d * (r * j) := by
    have hmd : d * j = m := Nat.mul_div_cancel' hdD
    rw [← hmd]; ring
  have himg : (range (r * m)).filter (fun n => d ∣ n) = (range (r * j)).image (fun k => d * k) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hn, k, rfl⟩
      rw [hsize] at hn
      exact ⟨k, (Nat.mul_lt_mul_left hd0).mp hn, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by rw [hsize]; exact (Nat.mul_lt_mul_left hd0).mpr hk, dvd_mul_right _ _⟩
  rw [himg, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h), ← gauss_complete_lifts r j hr hj χ, mul_sum]
  apply sum_congr rfl
  intro k _
  have hquot : (((d * k : ℕ) : ℝ) / (r * m : ℕ)) = (k : ℝ) / (r * j : ℕ) := by
    rw [hsize]
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have hrjR : ((r * j : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hrjR ⊢
    field_simp
  rw [hquot, Nat.cast_mul, map_mul, mul_assoc]

/-- Exact formula for every induced character, whether or not `χ` was primitive.
The primitive assumption is needed only later, to identify the norm at level `r`. -/
theorem gaussRange_changeLevel_mul (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (χ : DirichletCharacter ℂ r) :
    gaussRange (r * m) (changeLevel (dvd_mul_right r m) χ) =
      (moebius m : ℂ) * χ (m : ZMod r) * gaussRange r χ := by
  classical
  unfold gaussRange at ⊢
  change (∑ n ∈ range (r * m), (changeLevel (dvd_mul_right r m) χ) (n : ZMod (r * m)) *
      ee ((n : ℝ) / (r * m : ℕ))) = (moebius m : ℂ) * χ (m : ZMod r) * gaussRange r χ
  have hterm (n : ℕ) : (changeLevel (dvd_mul_right r m) χ) (n : ZMod (r * m)) * ee ((n : ℝ) / (r * m : ℕ)) =
      ∑ d ∈ m.divisors.filter (fun d => d ∣ n), (moebius d : ℂ) * (χ (n : ZMod r) * ee ((n : ℝ) / (r * m : ℕ))) := by
    rw [changeLevel_mul_moebius r m hm χ n, mul_sum, sum_mul]
    apply sum_congr rfl
    intro d _
    ring
  simp_rw [hterm]
  rw [sum_comm' (t' := m.divisors) (s' := fun d => (range (r * m)).filter (fun n => d ∣ n))]
  swap
  · intro n d; simp only [mem_filter]; tauto
  have he (d : ℕ) (hd : d ∈ m.divisors) :
      (∑ n ∈ (range (r * m)).filter (fun n => d ∣ n), (moebius d : ℂ) * (χ (n : ZMod r) * ee ((n : ℝ) / (r * m : ℕ)))) =
        (moebius d : ℂ) * (χ (d : ZMod r) * (if m / d = 1 then gaussRange r χ else 0)) := by
    rw [← mul_sum, gauss_divisor_term hr hm hd χ]
  rw [sum_congr rfl he, sum_eq_single m]
  · rw [Nat.div_self hm, ite_eq_left rfl, mul_assoc]
  · intro d hd hne
    have hnd : m / d ≠ 1 := by
      intro h
      have hmd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [h, mul_one] at hmd
      exact hne hmd
    rw [ite_eq_right hnd, mul_zero, mul_zero]
  · exact fun h => (h (Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩)).elim

/-- The range formulation agrees with Mathlib's standard Gauss sum. -/
theorem gaussRange_eq_gaussSum (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) :
    gaussRange n χ = gaussSum χ ZMod.stdAddChar := by
  classical
  unfold gaussRange gaussSum
  refine sum_bij (fun a _ => (a : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have he := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] using he
  · intro b _
    exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro a _
    congr 1
    have he := ZMod.stdAddChar_coe (N := n) (a : ℤ)
    simp only [Int.cast_natCast] at he
    rw [he, ee]
    congr 1
    push_cast
    ring

/-- Exact norm of the induced Gauss sum, including all zero cases. -/
theorem gaussRange_changeLevel_norm {r q : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hrq : r ∣ q) (hq : 0 < q) :
    ‖gaussRange q (changeLevel hrq χ)‖ =
      if Squarefree (q / r) ∧ r.Coprime (q / r) then Real.sqrt (r : ℝ) else 0 := by
  have hr := NeZero.pos r
  obtain ⟨m, rfl⟩ := hrq
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  rw [gaussRange_changeLevel_mul r m hr hm χ, Nat.mul_div_cancel_left _ hr]
  by_cases hs : Squarefree m ∧ r.Coprime m
  · rw [ite_eq_left hs, norm_mul, norm_mul, Complex.norm_intCast]
    have hmoeb : (|moebius m| : ℝ) = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hs.1
    rw [hmoeb, one_mul]
    have hu : IsUnit (m : ZMod r) := (ZMod.isUnit_iff_coprime m r).2 hs.2.symm
    rw [← hu.unit_spec, χ.unit_norm_eq_one, one_mul, gaussRange_eq_gaussSum]
    exact χ.norm_gaussSum_stdAddChar hχ
  · rw [ite_eq_right hs]
    by_cases hsf : Squarefree m
    · have hnc : ¬ m.Coprime r := fun hc => hs ⟨hsf, hc.symm⟩
      rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime m r).1 hnc), mul_zero, zero_mul, norm_zero]
    · rw [moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero, zero_mul, zero_mul, norm_zero]

/-- The paper's coefficient: the induced character at `a`, times the Gauss
sum of its inverse (its complex conjugate), divided by `φ(q)`. -/
noncomputable def zeroCoeff {r : ℕ} (χ : DirichletCharacter ℂ r) (q a : ℕ) : ℂ := by
  classical
  exact if hrq : r ∣ q then
    (changeLevel hrq χ) (a : ZMod q) * gaussRange q (changeLevel hrq χ⁻¹) / (Nat.totient q : ℂ)
  else 0

/-- The exact induced Gauss calculation discharges the conductor-energy
module's support and coefficient-size input. -/
theorem zeroCoeff_gaussBound {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) : ConductorEnergy.GaussBound r (zeroCoeff χ) := by
  classical
  constructor
  · intro q a ha hs
    unfold zeroCoeff
    split_ifs with hrq
    · have hq : 0 < q := (mem_range.mp (mem_filter.mp ha).1).pos
      have hns : ¬ (Squarefree (q / r) ∧ r.Coprime (q / r)) := by
        intro h
        exact hs ⟨q / r, (Nat.mul_div_cancel' hrq).symm, h.1, h.2⟩
      have hz := gaussRange_changeLevel_norm χ⁻¹ hχ.inv hrq hq
      rw [ite_eq_right hns, norm_eq_zero] at hz
      rw [hz, mul_zero, zero_div]
    · rfl
  · intro q a ha hs
    have hq : 0 < q := (mem_range.mp (mem_filter.mp ha).1).pos
    obtain ⟨m, rfl, hsf, hcop⟩ := hs
    unfold zeroCoeff
    rw [dite_eq_left (dvd_mul_right r m)]
    have hz := gaussRange_changeLevel_norm χ⁻¹ hχ.inv (dvd_mul_right r m) hq
    rw [Nat.mul_div_cancel_left _ (NeZero.pos r), ite_eq_left ⟨hsf, hcop⟩] at hz
    rw [norm_div, Complex.norm_natCast, norm_mul, hz, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hchar : ‖(changeLevel (dvd_mul_right r m) χ) (a : ZMod (r * m))‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) ((changeLevel (dvd_mul_right r m) χ).norm_le_one _) 2
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hchar (by positivity : (0 : ℝ) ≤ r)

open ComplexConjugate

private theorem gaussSum_eq_sum_units (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) :
    gaussSum χ ZMod.stdAddChar = ∑ u : (ZMod n)ˣ, χ u * ZMod.stdAddChar (u : ZMod n) := by
  classical
  calc
    _ = ∑ a ∈ (univ : Finset (ZMod n)).filter IsUnit, χ a * ZMod.stdAddChar a := by
      unfold gaussSum
      symm
      apply sum_subset (filter_subset _ _)
      intro a _ ha
      have hn : ¬ IsUnit a := fun hu => ha (mem_filter.mpr ⟨mem_univ _, hu⟩)
      rw [χ.map_nonunit hn, zero_mul]
    _ = _ := by
      refine sum_bij (fun a ha => (mem_filter.mp ha).2.unit) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro a ha b hb h
        have he := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) h
        simpa only [(mem_filter.mp ha).2.unit_spec, (mem_filter.mp hb).2.unit_spec] using he
      · intro u _
        refine ⟨u, mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, ?_⟩
        apply Units.ext
        exact IsUnit.unit_spec _
      · intro a ha
        rw [(mem_filter.mp ha).2.unit_spec]

private theorem sum_character_inner (n : ℕ) [NeZero n] (a b : (ZMod n)ˣ) :
    ∑ χ : DirichletCharacter ℂ n, χ a * conj (χ b) = if a = b then (n.totient : ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ n) : χ a * conj (χ b) = χ (↑b⁻¹ * (a : ZMod n)) := by
    rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, map_mul, mul_comm]
  rw [sum_congr rfl (fun χ _ => he χ), DirichletCharacter.sum_characters_eq]
  have h : ((↑b⁻¹ * (a : ZMod n)) = 1) ↔ a = b := by
    constructor
    · intro ha
      have h' := congrArg (fun x : ZMod n => (b : ZMod n) * x) ha
      apply Units.ext
      simpa only [mul_one, ← mul_assoc, Units.mul_inv, one_mul] using h'
    · intro hab
      subst a
      simp
  simp only [h]

/-- Finite Parseval on the unit group: the sum of the squared Gauss norms is `φ(n)²`. -/
theorem sum_gauss_norm_sq (n : ℕ) [NeZero n] :
    ∑ χ : DirichletCharacter ℂ n, ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (n.totient : ℝ) ^ 2 := by
  classical
  let e : (ZMod n)ˣ → ℂ := fun a => ZMod.stdAddChar (a : ZMod n)
  have hnorm (a : (ZMod n)ˣ) : ‖e a‖ = 1 := by simp [e, ZMod.stdAddChar_apply]
  have hExpand (χ : DirichletCharacter ℂ n) :
      ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ, (e a * conj (e b)) * (χ a * conj (χ b)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', gaussSum_eq_sum_units, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold e
    rw [map_mul]
    ring
  have key : (∑ χ : DirichletCharacter ℂ n, ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ)) =
      (n.totient : ℂ) ^ 2 := by
    simp_rw [hExpand]
    rw [sum_comm]
    have hs (a : (ZMod n)ˣ) :
        (∑ χ : DirichletCharacter ℂ n, ∑ b : (ZMod n)ˣ, (e a * conj (e b)) * (χ a * conj (χ b))) =
          (n.totient : ℂ) := by
      rw [sum_comm]
      simp_rw [← mul_sum, sum_character_inner]
      rw [sum_eq_single a]
      · rw [ite_eq_left rfl, Complex.mul_conj', hnorm]
        norm_num
      · intro b _ hb
        rw [ite_eq_right (Ne.symm hb), mul_zero]
      · simp
    rw [sum_congr rfl (fun a _ => hs a)]
    simp only [sum_const, card_univ, nsmul_eq_mul, ZMod.card_units_eq_totient, pow_two]
  exact_mod_cast key

/-- The total absolute Gauss coefficient in line 79 is bounded by `√φ(n)`. -/
theorem sum_gauss_normalized_le (n : ℕ) [NeZero n] :
    ∑ χ : DirichletCharacter ℂ n, ‖gaussSum χ ZMod.stdAddChar‖ / (n.totient : ℝ) ≤
      Real.sqrt (n.totient : ℝ) := by
  classical
  have hφ : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hcard : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ n))
    (fun χ => ‖gaussSum χ ZMod.stdAddChar‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, hcard, sum_gauss_norm_sq] at h
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (sum_nonneg (fun _ _ => norm_nonneg _)), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hφ.le] at h'
  rw [← sum_div, div_le_iff₀ hφ]
  simpa only [mul_comm] using h'

/-- The same exact norm formula stated directly in terms of the conductor of
an arbitrary level-`q` character. -/
theorem gaussRange_conductor_norm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussRange q ψ‖ = if Squarefree (q / ψ.conductor) ∧ ψ.conductor.Coprime (q / ψ.conductor)
      then Real.sqrt (ψ.conductor : ℝ) else 0 := by
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have h := gaussRange_changeLevel_norm ψ.primitiveCharacter ψ.primitiveCharacter_isPrimitive
    ψ.conductor_dvd_level (NeZero.pos q)
  rw [changeLevel_primitiveCharacter] at h
  exact h

/-- Character expansion of the additive phase on the unit group. Applied to
`a*p`, this is the major-arc character expansion before the explicit formula. -/
theorem gauss_character_expansion (n : ℕ) [NeZero n] (a : (ZMod n)ˣ) :
    ∑ χ : DirichletCharacter ℂ n, χ a * gaussSum χ⁻¹ ZMod.stdAddChar =
      (n.totient : ℂ) * ZMod.stdAddChar (a : ZMod n) := by
  classical
  simp_rw [gaussSum_eq_sum_units, mul_sum]
  rw [sum_comm]
  have hterm (b : (ZMod n)ˣ) :
      (∑ χ : DirichletCharacter ℂ n, χ a * (χ⁻¹ b * ZMod.stdAddChar (b : ZMod n))) =
        (if a = b then (n.totient : ℂ) else 0) * ZMod.stdAddChar (b : ZMod n) := by
    simp_rw [← MulChar.star_apply', Complex.star_def, ← mul_assoc, ← sum_mul, sum_character_inner]
  rw [sum_congr rfl (fun b _ => hterm b), sum_eq_single a]
  · simp
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_mul]
  · simp

end E8.Gauss
