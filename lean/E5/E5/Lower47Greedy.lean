import Mathlib

/-!
# Elementary estimates for Theorem 4.7
-/

namespace E5.Lower

open Finset

/-- A minimal crossing subset has mass between `L` and `L + 1`. -/
private lemma exists_crossing_finset {α : Type*} (S : Finset α) (w : α → ℝ) (L : ℝ)
    (hw : ∀ a ∈ S, w a ≤ 1) (hL : 0 ≤ L) (hS : L ≤ ∑ a ∈ S, w a) :
    ∃ T ⊆ S, L ≤ (∑ a ∈ T, w a) ∧ (∑ a ∈ T, w a) ≤ L + 1 := by
  classical
  let candidates := S.powerset.filter fun T => L ≤ ∑ a ∈ T, w a
  have hn : candidates.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image candidates card hn
  obtain ⟨hTS, hTv⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hTS
  refine ⟨T, hsub, hTv, ?_⟩
  by_cases he : T = ∅
  · simp [he]; linarith
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr he
  have hlt : ∑ b ∈ T.erase a, w b < L := by
    by_contra! hnlt
    have he' : T.erase a ∈ candidates :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset a T).trans hsub), hnlt⟩
    exact (not_le_of_gt (card_erase_lt_of_mem ha)) (hmin _ he')
  have hsplit := sum_erase_add T w ha
  have hwa := hw a (hsub ha)
  linarith

/-- Greedily pack `n` pairwise disjoint subsets of mass at least `L`. Each selected
subset costs at most `L + 1` from the mass available to later selections. -/
lemma exists_disjoint_finsets_of_mass {α : Type*} (S : Finset α) (w : α → ℝ) (L : ℝ)
    (n : ℕ) (hw : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ 1) (hL : 0 ≤ L)
    (hmass : (n : ℝ) * (L + 1) ≤ ∑ a ∈ S, w a) :
    ∃ f : Fin n → Finset α, (∀ i, f i ⊆ S ∧ L ≤ ∑ a ∈ f i, w a) ∧
      Pairwise (fun i j => Disjoint (f i) (f j)) := by
  classical
  induction n generalizing S with
  | zero =>
      refine ⟨Fin.elim0, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
  | succ n ih =>
      have hn : 0 ≤ (n : ℝ) * (L + 1) := by positivity
      have hbudget : (n : ℝ) * (L + 1) + (L + 1) ≤ ∑ a ∈ S, w a := by
        simpa [Nat.cast_succ, add_mul] using hmass
      obtain ⟨T, hTS, hTlo, hThi⟩ := exists_crossing_finset S w L
        (fun a ha => (hw a ha).2) hL (by linarith)
      have hrest : S \ T ⊆ S := sdiff_subset
      have hsplit : (∑ a ∈ S \ T, w a) + (∑ a ∈ T, w a) = ∑ a ∈ S, w a :=
        sum_sdiff hTS
      obtain ⟨g, hg, hgd⟩ := ih (S \ T) (fun a ha => hw a (hrest ha)) (by linarith)
      have hdisj (i : Fin n) : Disjoint (g i) T :=
        disjoint_left.mpr fun a ha ht => (mem_sdiff.mp ((hg i).1 ha)).2 ht
      refine ⟨Fin.cons T g, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using And.intro hTS hTlo
        · simpa using And.intro ((hg j).1.trans hrest) (hg j).2
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' _ => ?_) j
          · exact fun h => (h rfl).elim
          · simpa using (hdisj j').symm
        · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
          · simpa using hdisj i'
          · simpa using hgd (fun e => h (congrArg Fin.succ e))

private lemma recip_sum_le_of_subset_union {A B E : Finset ℕ} (h : A ⊆ B ∪ E) :
    (∑ d ∈ A, (1 : ℝ) / d) ≤ (∑ d ∈ B, (1 : ℝ) / d) + ∑ d ∈ E, (1 : ℝ) / d := by
  have hB : B ⊆ B ∪ E := subset_union_left
  have hE : (B ∪ E) \ B ⊆ E := by
    intro a ha
    rcases mem_sdiff.mp ha with ⟨ha, hb⟩
    exact (mem_union.mp ha).resolve_left hb
  calc
    _ ≤ ∑ d ∈ B ∪ E, (1 : ℝ) / d :=
      sum_le_sum_of_subset_of_nonneg h (fun d _ _ => by positivity)
    _ = (∑ d ∈ (B ∪ E) \ B, (1 : ℝ) / d) + ∑ d ∈ B, (1 : ℝ) / d :=
      (sum_sdiff hB).symm
    _ = (∑ d ∈ B, (1 : ℝ) / d) + ∑ d ∈ (B ∪ E) \ B, (1 : ℝ) / d := add_comm _ _
    _ ≤ _ := add_le_add_right
      (sum_le_sum_of_subset_of_nonneg hE (fun d _ _ => show 0 ≤ (1 : ℝ) / d by positivity)) _

private lemma sum_dyadic_recip (n : ℕ) :
    (∑ s ∈ range n, (1 : ℝ) / (2 : ℝ)^s) = 2 - 2 / (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      have hn : (2 : ℝ)^n ≠ 0 := by positivity
      field_simp; ring

open scoped Classical in
/-- Removing powers of two and a fixed initial segment costs only a constant in
both harmonic sums. The residue class `4 mod 8` contributes another `log M / 8`. -/
lemma harmonic_nonpowers_four_mod_eight_lower (D : ℕ) (_hD : 16 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (9 / 8 : ℝ) * Real.log M - C ≤
        (∑ d ∈ (Icc D M).filter (fun d => ¬ ∃ s : ℕ, d = 2^s), (1 : ℝ) / d) +
        ∑ d ∈ ((Icc D M).filter (fun d => ¬ ∃ s : ℕ, d = 2^s)).filter
          (fun d => d % 8 = 4), (1 : ℝ) / d := by
  classical
  refine ⟨2 * ((D : ℝ) + 2) + Real.log 8 / 8, ?_, ?_⟩
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 8 by norm_num)
    positivity
  intro M hM
  let A := Icc 1 M
  let B := (Icc D M).filter (fun d => ¬ ∃ s : ℕ, d = 2^s)
  let P := (range (Nat.log 2 M + 1)).image (fun s => (2 : ℕ)^s)
  let E := range D ∪ P
  let J := range (M / 8)
  let F := J.image (fun j => 8 * j + 4)
  have hcover : A ⊆ B ∪ E := by
    intro d hd
    have hdm := (mem_Icc.mp hd).2
    by_cases hD : D ≤ d
    · by_cases hp : ∃ s : ℕ, d = 2^s
      · obtain ⟨s, hs⟩ := hp
        apply mem_union_right _ (mem_union_right _ ?_)
        have hs' : 2^s ≤ M := hs ▸ hdm
        rw [hs]
        exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_log_of_pow_le (by decide) hs')))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hD, hdm⟩, hp⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr (Nat.lt_of_not_ge hD)))
  have hcoverF : F ⊆ B.filter (fun d => d % 8 = 4) ∪ E := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    have hA : 8 * j + 4 ∈ A := mem_Icc.mpr ⟨by omega, by omega⟩
    rcases mem_union.mp (hcover hA) with hB | hE
    · exact mem_union_left _ (mem_filter.mpr ⟨hB, by omega⟩)
    · exact mem_union_right _ hE
  have hprefix : (∑ d ∈ range D, (1 : ℝ) / d) ≤ D := by
    calc
      _ ≤ ∑ _d ∈ range D, (1 : ℝ) := by
        apply sum_le_sum
        intro d _
        by_cases hd : d = 0
        · simp [hd]
        · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd'
      _ = _ := by simp
  have hpowInj : Function.Injective (fun s : ℕ => (2 : ℕ)^s) :=
    (show StrictMono (fun s : ℕ => (2 : ℕ)^s) from fun _ _ h =>
      Nat.pow_lt_pow_right (by decide) h).injective
  have hpow : (∑ d ∈ P, (1 : ℝ) / d) ≤ 2 := by
    rw [show (∑ d ∈ P, (1 : ℝ) / d) =
        ∑ s ∈ range (Nat.log 2 M + 1), (1 : ℝ) / (2 : ℝ)^s by
      simp [P, sum_image (fun _ _ _ _ h => hpowInj h)]]
    rw [sum_dyadic_recip]
    have : 0 ≤ (2 : ℝ) / (2 : ℝ)^(Nat.log 2 M + 1) := by positivity
    linarith
  have hbad : (∑ d ∈ E, (1 : ℝ) / d) ≤ (D : ℝ) + 2 :=
    (recip_sum_le_of_subset_union (A := E) (B := range D) (E := P) Subset.rfl).trans
      (add_le_add hprefix hpow)
  have hlogA : Real.log M ≤ ∑ d ∈ A, (1 : ℝ) / d := by
    have h := log_le_harmonic_floor (M : ℝ) (by positivity)
    simpa [A, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using h
  have hlogF : (Real.log M - Real.log 8) / 8 ≤ ∑ d ∈ F, (1 : ℝ) / d := by
    have hJ : Real.log M - Real.log 8 ≤ Real.log ((M / 8 + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by exact_mod_cast Nat.ne_of_gt hM) (by norm_num)]
      apply Real.log_le_log (by positivity)
      have hm' : M ≤ 8 * (M / 8 + 1) := by omega
      have hm'' : (M : ℝ) ≤ (8 : ℝ) * ((M / 8 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hm'
      linarith
    have hharm : Real.log ((M / 8 + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ J, (1 : ℝ) / (j + 1 : ℕ) := by
      simpa [J, harmonic, one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        log_add_one_le_harmonic (M / 8)
    calc
      _ ≤ (∑ j ∈ J, (1 : ℝ) / (j + 1 : ℕ)) / 8 := by
        exact div_le_div_of_nonneg_right (hJ.trans hharm) (by norm_num)
      _ = ∑ j ∈ J, (1 : ℝ) / (8 * (j + 1 : ℕ) : ℕ) := by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro j _
        push_cast
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ ∑ j ∈ J, (1 : ℝ) / (8 * j + 4 : ℕ) := by
        apply sum_le_sum
        intro j _
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 8 * j + 4 ≤ 8 * (j + 1) by omega)
      _ = _ := by
        symm
        exact sum_image (fun a _ b _ h => by omega)
  have hmain := hlogA.trans (recip_sum_le_of_subset_union hcover)
  have hres := hlogF.trans (recip_sum_le_of_subset_union hcoverF)
  change (9 / 8 : ℝ) * Real.log M - (2 * ((D : ℝ) + 2) + Real.log 8 / 8) ≤
    (∑ d ∈ B, (1 : ℝ) / d) + ∑ d ∈ B.filter (fun d => d % 8 = 4), (1 : ℝ) / d
  linarith

/-- A positive integral scale has a dyadic multiple in `(H / 2, H]`. -/
lemma exists_dyadic_scale {K H : ℕ} (hK : 0 < K) (hH : 2 * K ≤ H) :
    ∃ m : ℕ, 1 ≤ m ∧ K * 2^m ≤ H ∧ H < 2 * K * 2^m := by
  have hq : 2 ≤ H / K := (Nat.le_div_iff_mul_le hK).2 hH
  let m := Nat.log 2 (H / K)
  have hm : 0 < m := Nat.log_pos (by decide) hq
  have hlo : 2^m ≤ H / K := Nat.pow_log_le_self 2 (by omega)
  have hhi : H / K < 2^(m + 1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨m, hm, ?_, ?_⟩
  · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hK).1 hlo
  · have h := (Nat.div_lt_iff_lt_mul hK).1 hhi
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end E5.Lower
