import E3.SprimeAux

/-!
# Theorem S′ / S″: the core estimate

`sprimeCore : HeadDimOneBoxComparable → HeadBox → AtomLemma → BourgainChangCor45 → SprimeCore`.

Single box parameter `N` (box `[0,N)^K`): heads of order at most `Z` (`(log N)² ≤ Z ≤ exp((log N)^δ)`,
`δ < 1/3`), tails of order at least `N^η`, sparse primes (`ord_q(2)^{10} ≤ q`) anywhere; product at most
`2^{AN}`. Then at least `(η/2) c₀/log(3Z) · N^K` tuples survive. The skeleton is that of NC_K
(`nck_main`, `nck_tail`, the cost lemmas) with the trivial weight (no middle primes): the head lower
bound in the box is the box part of Theorem 10.20, Lemma T is `HeadBox` with `S = ∅`, sparse primes,
large tails `p ∈ (A₁N, N⁴]` and `p > N⁴` are removed absolutely.
-/

namespace E3

open Finset Real

def SprimeCore : Prop :=
  ∀ δ η : ℝ, 0 < δ → δ < 1 / 3 → 0 < η → η < 1 →
  ∃ K : ℕ, Even K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Z : ℝ, Real.log N ^ 2 ≤ Z → Z ≤ Real.exp (Real.log N ^ δ) →
    ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) → (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * N) →
    (∀ q ∈ P, (ord2 q : ℝ) ≤ Z ∨ (N : ℝ) ^ η ≤ ord2 q ∨ (ord2 q : ℝ) ^ (10 : ℝ) ≤ q) →
    η / 2 * (c₀ / Real.log (3 * Z)) * (N : ℝ) ^ K ≤ boxSurvivors K N P r

/-- The numerical estimate for Lemma T's error. -/
lemma sprime_mix_num (Ce εm cP0 l Zinv T8 : ℝ) (hCe : 0 ≤ Ce) (hεm : 0 < εm) (hcP0 : 0 < cP0)
    (hl : 1 ≤ l) (hZinv : Zinv ≤ 40320 / l ^ 2) (hZinv0 : 0 ≤ Zinv) (hT8 : T8 ≤ l ^ (-8 : ℝ))
    (hlM : 3 * (Ce + 1) * 40322 / (εm * cP0) + 1 ≤ l) :
    Ce * (l ^ (-8 : ℝ) + Zinv) + T8 ≤ εm * (cP0 / (3 * l ^ (1 / 3 : ℝ))) := by
  have hlpos : 0 < l := by linarith
  have h8 : l ^ (-8 : ℝ) ≤ 1 / l ^ 2 := by
    rw [Real.rpow_neg hlpos.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (l ^ 2 : ℝ) = l ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h80 : 0 ≤ l ^ (-8 : ℝ) := by positivity
  have hL : Ce * (l ^ (-8 : ℝ) + Zinv) + T8 ≤ (Ce + 1) * 40322 / l ^ 2 := by
    have h1 : Ce * (l ^ (-8 : ℝ) + Zinv) ≤ Ce * (1 / l ^ 2 + 40320 / l ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hCe
    have e : (Ce + 1) * 40322 / l ^ 2 = Ce * (1 / l ^ 2 + 40320 / l ^ 2) + (Ce * 1 + 40322) / l ^ 2 := by ring
    have h2 : T8 ≤ (Ce * 1 + 40322) / l ^ 2 := by
      have : 1 / l ^ 2 ≤ (Ce * 1 + 40322) / l ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  refine le_trans hL ?_
  have h13 : l ^ (1 / 3 : ℝ) ≤ l := by
    calc l ^ (1 / 3 : ℝ) ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = l := Real.rpow_one l
  have h13p : 0 < l ^ (1 / 3 : ℝ) := by positivity
  have hM : 3 * (Ce + 1) * 40322 / (εm * cP0) ≤ l := by linarith
  rw [div_le_iff₀ (by positivity)] at hM
  rw [div_le_iff₀ (by positivity)]
  have e2 : εm * (cP0 / (3 * l ^ (1 / 3 : ℝ))) * l ^ 2 = εm * cP0 * l * (l / l ^ (1 / 3 : ℝ)) / 3 := by
    field_simp
  rw [e2]
  have h3 : 1 ≤ l / l ^ (1 / 3 : ℝ) := by rw [le_div_iff₀ h13p]; linarith
  have h4 : εm * cP0 * l * 1 ≤ εm * cP0 * l * (l / l ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

end E3

namespace E3

open Finset Real

set_option maxHeartbeats 20000000 in
open Classical in
theorem sprimeCore (hHDB : HeadDimOneBoxComparable) (hHB : MS.HeadBox) (hAtom : AtomLemma)
    (hBC : BourgainChangCor45) : SprimeCore := by
  intro δ η hδ hδ3 hη hη1
  obtain ⟨K₁b, hKb⟩ := hHDB
  obtain ⟨Bm, Cm, hMert⟩ := mertens2
  set ηB : ℝ := min η (1 / 100) with hηBdef
  have hηB : 0 < ηB := lt_min hη (by norm_num)
  have hηBη : ηB ≤ η := min_le_left _ _
  have hηB100 : ηB ≤ 1 / 100 := min_le_right _ _
  set η'' : ℝ := min η (1 / 10) with hη''def
  have hη'' : 0 < η'' := lt_min hη (by norm_num)
  have hη''η : η'' ≤ η := min_le_left _ _
  have hη''10 : η'' ≤ 1 / 10 := min_le_right _ _
  set cH : ℝ := max δ (1 / 4) with hcHdef
  have hcH3 : cH < 1 / 3 := max_lt hδ3 (by norm_num)
  have hcH4 : 1 / 4 ≤ cH := le_max_right _ _
  have hδcH : δ ≤ cH := le_max_left _ _
  set Lη : ℝ := Real.log (1 / η) + 1 with hLη
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hLη0 : 1 ≤ Lη := by linarith
  obtain ⟨N₀d, hN₀d⟩ := Filter.eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop Lη).eventually_lt_const
      (show (0 : ℝ) < η / 16 by positivity))
  set dep := 2 * N₀d + 1 with hdepdef
  have hdepodd : Odd dep := ⟨N₀d, rfl⟩
  have hdepb : Lη ^ (dep + 1) / ((dep + 1).factorial : ℝ) ≤ η / 16 := (hN₀d (dep + 1) (by omega)).le
  obtain ⟨K₀e, hEK⟩ := hHB cH (1 / 4) 3 ηB (ηB / 64) (by linarith) hcH3 (by norm_num) (by norm_num) (by norm_num)
    hηB (by linarith) (by positivity) (by linarith) dep
  obtain ⟨εB, hεB, hεB2, hbc⟩ := card_box_hit_le_bc hBC (η'' / 5) (by positivity)
  obtain ⟨K3, C3, -, hAt3⟩ := card_box_hit_le_atom hAtom 3 (by norm_num)
  obtain ⟨KD, CD, -, hAtD⟩ := card_box_hit_le_atom hAtom (3 / η'' + 1)
    (by have h1 : 30 ≤ 3 / η'' := by rw [le_div_iff₀ hη'']; linarith
        linarith)
  set K := 2 * (K₁b + K₀e + K3 + KD + 4 + ⌈3 / (η'' * εB)⌉₊) with hKdef
  have hKe : Even K := ⟨K₁b + K₀e + K3 + KD + 4 + ⌈3 / (η'' * εB)⌉₊, by omega⟩
  have hK1b : K₁b ≤ K := by omega
  have hK0e : K₀e ≤ K := by omega
  have hK3 : K3 ≤ K := by omega
  have hKD : KD ≤ K := by omega
  have hK4 : 4 ≤ K := by omega
  have hKηε : 3 ≤ (K : ℝ) * (η'' * εB) := by
    have h1 : 3 / (η'' * εB) ≤ (⌈3 / (η'' * εB)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / (η'' * εB)⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈3 / (η'' * εB)⌉₊ ≤ K by omega)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (show (0 : ℝ) ≤ η'' * εB by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h3
  obtain ⟨cb, Cb, hcb, hCb, hHBox⟩ := hKb K hK1b hKe
  obtain ⟨Ce, hCe0, hEA⟩ := hEK K hK0e hKe
  set cP0 : ℝ := Real.exp (-(Bm + |Cm| + 3)) with hcP0
  have hcP0pos : 0 < cP0 := Real.exp_pos _
  refine ⟨K, hKe, cb * cP0 / 3, by positivity, fun A hA => ?_⟩
  set c2 : ℝ := cb * cP0 * η / 100 with hc2
  have hc2pos : 0 < c2 := by positivity
  set A₁ : ℝ := max 1 (10 * A * Real.log 2 / c2) with hA₁def
  have hA₁ : 1 ≤ A₁ := le_max_left _ _
  have hA₁' : 10 * A * Real.log 2 / c2 ≤ A₁ := le_max_right _ _
  set εm : ℝ := cb * η ^ 2 / 100 with hεm
  have hεmpos : 0 < εm := by positivity
  obtain ⟨H₀e, hEH⟩ := hEA A₁ hA₁
  obtain ⟨H₀b, hHB'⟩ := hHBox δ hδ3 1 one_pos
  obtain ⟨T8, hT8⟩ := HeadSandwich.power_dominates_head_log
  set C3p := max C3 0 with hC3p
  set CDp := max CD 0 with hCDp
  set M1 : ℝ := 10 * 3 ^ K * A / c2 with hM1
  set M2 : ℝ := 10 * 2 ^ K * (1 + CDp) * A / c2 with hM2
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  set Mfin : ℝ := 10 * (4 * c2 / 10 + A * Real.log 2 / 4) / (cb * η * cP0) with hMfin
  set Mmix : ℝ := 3 * (Ce + 1) * 40322 / (εm * cP0) + 1 with hMmix
  set Λ : ℝ := max (max (max 100 (10 / η'')) (max (1000 * (Real.log A₁ + |Cm| * (1 + 1 / η))) (Real.log (2000 * Lη) / η)))
    (max (max (806400 * 2 ^ K * (1 + C3p) / c2) (Real.log (M1 + M2 + 1))) (max ((Mfin + 1) ^ 2) Mmix)) with hΛdef
  refine ⟨max (max (H₀e : ℝ) (H₀b : ℝ)) (max T8 (Real.exp Λ)), fun N hN Z hZl hZ P r hP hprod hcls => ?_⟩
  have hNe : (H₀e : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : (H₀b : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNT8 : T8 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNexp : Real.exp Λ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  set l := Real.log N with hldef
  have hlΛ : Λ ≤ l := by rw [hldef, ← Real.exp_le_exp, Real.exp_log hNpos]; exact hNexp
  have hl100 : 100 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl10η : 10 / η'' ≤ l := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hlA1 : 1000 * (Real.log A₁ + |Cm| * (1 + 1 / η)) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlL : Real.log (2000 * Lη) / η ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlC3 : 806400 * 2 ^ K * (1 + C3p) / c2 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlM : Real.log (M1 + M2 + 1) ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlfin : (Mfin + 1) ^ 2 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlmix : Mmix ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlpos : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hpowH : ∀ x : ℝ, (N : ℝ) ^ x = Real.exp (x * l) := fun x => rpow_eq_exp_log hNpos x
  have hexp_ge : ∀ (x b : ℝ), 0 < b → Real.log b ≤ x * l → b ≤ (N : ℝ) ^ x := by
    intro x b hb h; rw [hpowH, ← Real.exp_log hb]; exact Real.exp_le_exp.2 h
  have hNM : M1 + M2 + 1 ≤ N := by
    have h1 := hexp_ge 1 (M1 + M2 + 1) (by linarith) (by linarith)
    rwa [Real.rpow_one] at h1
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2R : (2 : ℝ) ≤ N := by
    have h1 : (Real.exp 1) ≤ N := by
      have h2 := hexp_ge 1 (Real.exp 1) (Real.exp_pos 1) (by rw [Real.log_exp]; linarith)
      rwa [Real.rpow_one] at h2
    have := Real.exp_one_gt_d9; linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN2R
  have hη''l : 10 ≤ η'' * l := by
    have h1 := mul_le_mul_of_nonneg_left hl10η hη''.le
    rwa [mul_div_cancel₀ _ hη''.ne'] at h1
  set y : ℝ := (N : ℝ) ^ η with hydef
  set y'' : ℝ := (N : ℝ) ^ η'' with hy''def
  have hy2000 : 2000 * Lη ≤ y := hexp_ge η _ (by positivity) (by
    have h1 := mul_le_mul_of_nonneg_left hlL hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h1)
  have hy2 : 2 ≤ y := by linarith
  have hy''y : y'' ≤ y := Real.rpow_le_rpow_of_exponent_le hN1 hη''η
  have hy''2 : 2 ≤ y'' := hexp_ge η'' 2 (by norm_num) (by
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith)
  have hyN : y ≤ N := by
    calc y ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hη1.le
      _ = N := Real.rpow_one _
  have hyB : (N : ℝ) ^ ηB ≤ y := Real.rpow_le_rpow_of_exponent_le hN1 hηBη
  -- Z
  have hlogZ_le : Real.log Z ≤ l ^ (1 / 3 : ℝ) := by
    have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZl
    have h1 : Real.log Z ≤ l ^ δ := by
      calc Real.log Z ≤ Real.log (Real.exp (l ^ δ)) := Real.log_le_log hZpos hZ
        _ = l ^ δ := Real.log_exp _
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hl1 hδ3.le)
  have hZ4 : 4 ≤ Z := le_trans (by nlinarith) hZl
  have hlogZpos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hl2nn : 0 ≤ l ^ 2 := by positivity
  have hZ₁l : l ^ 2 / 40320 ≤ Z := le_trans (by linarith) hZl
  -- partition of P
  set P₀ := P.filter (fun p => (ord2 p : ℝ) ≤ Z) with hP₀
  set Qs := P.filter (fun p => Z < ord2 p ∧ (ord2 p : ℝ) < y ∧ ¬ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)) with hQs
  set T := P.filter (fun p => y ≤ ord2 p ∧ (p : ℝ) ≤ A₁ * N) with hT
  set R1 := P.filter (fun p => y ≤ ord2 p ∧ A₁ * N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (4 : ℕ)) with hR1
  set R2 := P.filter (fun p => y ≤ ord2 p ∧ (N : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < N) with hR2
  set R3 := P.filter (fun p => y ≤ ord2 p ∧ (N : ℝ) ^ (4 : ℕ) < p ∧ N ≤ ord2 p) with hR3
  set Rem := Qs ∪ R1 ∪ R2 ∪ R3 with hRem
  have hcov : P ⊆ P₀ ∪ ∅ ∪ T ∪ Rem := by
    intro p hp
    rcases le_or_gt (ord2 p : ℝ) Z with h1 | h1
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hp, h1⟩))))))
    rcases lt_or_ge (ord2 p : ℝ) y with h2 | h2
    · have h3 : ¬ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ) := by
        rcases hcls p hp with h | h | h
        · exact absurd h (not_le.2 h1)
        · exact absurd h (not_le.2 h2)
        · have hd1 : (1 : ℝ) ≤ ord2 p := by exact_mod_cast ord2_pos' (hP p hp).1 (hP p hp).2
          have : (ord2 p : ℝ) ^ (3 : ℝ) ≤ (ord2 p : ℝ) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
          linarith
      exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl
        (mem_filter.2 ⟨hp, h1, h2, h3⟩))))))))
    rcases le_or_gt (p : ℝ) (A₁ * N) with h4 | h4
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h4⟩))))
    rcases le_or_gt (p : ℝ) ((N : ℝ) ^ (4 : ℕ)) with h5 | h5
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr
        (mem_filter.2 ⟨hp, h2, h4, h5⟩))))))))
    rcases lt_or_ge (ord2 p) N with h6 | h6
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h5, h6⟩))))))
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h5, h6⟩))))
  -- heads in the box
  have hP₀prop : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Z := by
    intro p hp; rw [hP₀, mem_filter] at hp; exact ⟨(hP p hp.1).1, (hP p hp.1).2, hp.2⟩
  set Pi0 := Vprod P₀ with hPi0def
  have hPi0_ge : cP0 / (3 * Real.log Z) ≤ Pi0 := heads_Vprod_ge Bm Cm hMert P₀ Z hZ4 hP₀prop
  have hPi0nn : 0 ≤ Pi0 := le_trans (by positivity) hPi0_ge
  have hPi0_ge' : cP0 / (3 * l ^ (1 / 3 : ℝ)) ≤ Pi0 := le_trans
    (div_le_div_of_nonneg_left hcP0pos.le (by positivity) (by linarith)) hPi0_ge
  have hsand : ∀ x : Fin K → ℕ, oneW.eval r x ≤ avoidI (∅ : Finset ℕ) r x ∧ avoidI (∅ : Finset ℕ) r x ≤ oneW.eval r x := by
    intro x; rw [oneW_eval]; simp [avoidI]
  have hlow : cb * Pi0 ≤ boxMean K N (fun x => avoidI P₀ r x * oneW.eval r x) := by
    simp only [oneW_eval, mul_one]
    exact (hHB' N N (by exact_mod_cast hNb) (by simp) P₀ r (fun p hp =>
      ⟨(hP₀prop p hp).1, (hP₀prop p hp).2.1, le_trans (hP₀prop p hp).2.2 hZ⟩)).1
  have hgap : boxMean K N (fun x => avoidI P₀ r x * (oneW.eval r x - oneW.eval r x)) ≤ 0 * Pi0 := by
    simp [boxMean]
  -- Lemma T
  have hTprop : ∀ p ∈ T, p.Prime ∧ y < p ∧ (p : ℝ) ≤ A₁ * N := by
    intro p hp; rw [hT, mem_filter] at hp
    have hlt := ord2_lt (hP p hp.1).1 (hP p hp.1).2
    exact ⟨(hP p hp.1).1, lt_of_le_of_lt hp.2.1 (by exact_mod_cast hlt), hp.2.2⟩
  have hTpos : ∀ p ∈ T, 1 ≤ p := fun p hp => (hTprop p hp).1.one_lt.le
  have hT2 : ∀ p ∈ T, 2 ≤ p := fun p hp => (hTprop p hp).1.two_le
  have hZinv : 1 / MS.Z1 cH N ≤ 40320 / l ^ 2 := by
    unfold MS.Z1
    rw [← hldef]
    have h1 : l ^ (1 / 4 : ℝ) ≤ l ^ cH := Real.rpow_le_rpow_of_exponent_le hl1 hcH4
    have h2 := Real.pow_div_factorial_le_exp (l ^ (1 / 4 : ℝ)) (by positivity) 8
    have e : (l ^ (1 / 4 : ℝ)) ^ 8 = l ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]; norm_num
    rw [e] at h2
    have h8 : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8] at h2
    have h3 : l ^ 2 / 40320 ≤ Real.exp (l ^ cH) := le_trans h2 (Real.exp_le_exp.2 h1)
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hT8' : MS.addErr (1 / 4) N ≤ l ^ (-8 : ℝ) := by
    unfold MS.addErr
    have e : (-(1 / 4 : ℝ) - (1 - 2 * (1 / 4)) / 4) = -(3 / 8) := by norm_num
    rw [e]; exact hT8 N hNT8
  have hmixnum := sprime_mix_num Ce εm cP0 l (1 / MS.Z1 cH N) (MS.addErr (1 / 4) N) hCe0 hεmpos hcP0pos hl1
    hZinv (by unfold MS.Z1; positivity) hT8' hlmix
  have hmix : ∀ J ⊆ T, J.card ≤ dep → ∀ w ∈ [oneW, oneW],
      |boxMean K N (fun x => avoidI P₀ r x * w.eval r x * xS J r x)
        - boxMean K N (fun x => avoidI P₀ r x * w.eval r x) / (∏ p ∈ J, (p : ℝ))|
        ≤ εm * Pi0 / (∏ p ∈ J, (p : ℝ)) := by
    intro J hJ hJc w hw
    have hw' : w = oneW := by simpa using hw
    subst hw'
    have hNJ : 0 < ∏ p ∈ J, (p : ℝ) := Finset.prod_pos (fun p hp => by
      have := hTpos p (hJ hp); exact_mod_cast (show 0 < p by omega))
    have h := (hEH N (by exact_mod_cast hNe) P₀ ∅ r r (fun p hp => by
        refine ⟨(hP₀prop p hp).1, (hP₀prop p hp).2.1, ?_⟩
        refine le_trans (hP₀prop p hp).2.2 (le_trans hZ ?_)
        unfold MS.Z1
        exact Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hl1 hδcH))
      (fun q hq => absurd hq (Finset.notMem_empty q))).2.1 ∅
      ⟨Finset.empty_subset _, fun q hq => absurd hq (Finset.notMem_empty q),
        fun p hp => absurd hp (Finset.notMem_empty p)⟩
      ⟨by rw [Finset.prod_empty]; exact Real.one_le_rpow hN1 (by norm_num),
        by rw [Finset.filter_empty, Finset.prod_empty]; exact Real.one_le_rpow hN1 (by positivity)⟩ J hJc
      (fun p hp => by
        have h1 := hJ hp; rw [hT, mem_filter] at h1
        exact ⟨(hP p h1.1).1, h1.2.2, le_trans hyB h1.2.1⟩)
    simp only [xS_empty', oneW_eval, mul_one, MS.pS, MS.NJ, Finset.prod_empty, Finset.card_empty,
      Nat.cast_zero, zero_mul, add_zero, one_mul] at h ⊢
    refine le_trans h (div_le_div_of_nonneg_right ?_ hNJ.le)
    have : εm * (cP0 / (3 * l ^ (1 / 3 : ℝ))) ≤ εm * Pi0 := mul_le_mul_of_nonneg_left hPi0_ge' hεmpos.le
    linarith
  -- tail
  have hlam : ∑ p ∈ T, 1 / (p : ℝ) ≤ Real.log (1 / η) + 1 / 1000 := by
    have h1 := lam_le Bm Cm hMert N η A₁ hη hη1.le hA₁ hN2 hy2 T hTprop
    have h2 : (Real.log A₁ + |Cm| + |Cm| / η) / Real.log N ≤ 1 / 1000 := by
      rw [← hldef, div_le_iff₀ hlpos]
      have : Real.log A₁ + |Cm| + |Cm| / η = Real.log A₁ + |Cm| * (1 + 1 / η) := by ring
      linarith
    linarith
  obtain ⟨hbonf, hbr⟩ := nck_tail T dep hdepodd cb 0 εm η y hcb hη le_rfl (by positivity) rfl hT2
    (fun p hp => (hTprop p hp).2.1) hy2000 hlogη hlam hdepb
  -- main inequality
  have hmain := nck_main (K := K) N (by omega) P P₀ ∅ T Rem r hcov oneW oneW
    dep hdepodd cb 0 εm Pi0 hcb.le le_rfl hεmpos.le hPi0nn hsand hlow hgap hmix hTpos hbonf
  -- removed primes
  have hPcard : (P.card : ℝ) ≤ A * N :=
    card_le_budget P A N (fun q hq => (hP q hq).1.two_le) hprod
  have hNK : (0 : ℝ) < (N : ℝ) ^ K := by positivity
  have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ p ∈ S, (((box K N).filter (hit p r)).card : ℝ) :=
    fun S => Finset.sum_nonneg (fun _ _ => by positivity)
  have hsub_le : ∀ S1 S2 : Finset ℕ, S1 ⊆ S2 →
      ∑ p ∈ S1, (((box K N).filter (hit p r)).card : ℝ) ≤ ∑ p ∈ S2, (((box K N).filter (hit p r)).card : ℝ) :=
    fun S1 S2 h => Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
  have hQs_cost := nck_cost_Qs K N r P hP Z y l c2 C3 hNpos hyN (by linarith) hlpos hZ₁l hc2pos hlC3
    (fun q hq hq2 hd2 hdH => hAt3 K hK3 hKe N q r hq hq2 hd2 hdH)
  have hR1_cost := nck_cost_R1 K N r P hP A A₁ η'' εB y'' l c2 hNpos hN1 hN2R hldef hlpos hη'' hη''10 hεB hεB2
    hy''def hKηε hA hA₁ hc2pos hA₁' (by linarith) hprod hPcard
    (fun q hq hq2 hT => hbc K N q r hq hq2 hT)
  have hR2_cost := nck_cost_R2 K N r P hP A η'' y'' l c2 CD hNpos hN1 hldef hlpos hη'' hy''def hy''2 hA hc2pos
    (by linarith) hPcard (fun q hq hq2 hd2 hdH => hAtD K hKD hKe N q r hq hq2 hd2 hdH)
  have hR3_cost := sprime_cost_R3 K N (by omega) r P hP A hN2 hprod
  have hR1s : R1 ⊆ P.filter (fun p => y'' ≤ ord2 p ∧ A₁ * N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (4 : ℕ)) := by
    intro p hp; rw [hR1, mem_filter] at hp; rw [mem_filter]; exact ⟨hp.1, le_trans hy''y hp.2.1, hp.2.2⟩
  have hR2s : R2 ⊆ P.filter (fun p => y'' ≤ ord2 p ∧ (N : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < N) := by
    intro p hp; rw [hR2, mem_filter] at hp; rw [mem_filter]; exact ⟨hp.1, le_trans hy''y hp.2.1, hp.2.2⟩
  have hR3s : R3 ⊆ P.filter (fun p : ℕ => (N : ℝ) ^ (4 : ℕ) < p ∧ N ≤ ord2 p) := by
    intro p hp; rw [hR3, mem_filter] at hp; rw [mem_filter]; exact ⟨hp.1, hp.2.2⟩
  set B10 : ℝ := c2 * (N : ℝ) ^ K / (10 * l) with hB10
  have hRem_cost : ∑ p ∈ Rem, (((box K N).filter (hit p r)).card : ℝ)
      ≤ 4 * B10 + A * Real.log 2 / (4 * l) * (N : ℝ) ^ K := by
    have hu : ∀ S1 S2 : Finset ℕ, ∑ p ∈ S1 ∪ S2, (((box K N).filter (hit p r)).card : ℝ)
        ≤ ∑ p ∈ S1, (((box K N).filter (hit p r)).card : ℝ)
          + ∑ p ∈ S2, (((box K N).filter (hit p r)).card : ℝ) := by
      intro S1 S2
      rw [← Finset.sum_union_inter]
      have := hnn (S1 ∩ S2); linarith
    have h1 := hu (Qs ∪ R1 ∪ R2) R3
    have h2 := hu (Qs ∪ R1) R2
    have h3 := hu Qs R1
    have h4 := le_trans (hsub_le _ _ hR1s) hR1_cost
    have h5 := le_trans (hsub_le _ _ hR2s) hR2_cost
    have h6 := le_trans (hsub_le _ _ hR3s) hR3_cost
    rw [← hldef] at h6
    linarith
  -- the bracket
  set X := cb * η * cP0 / (3 * Real.log Z) with hX
  have hbrack : 8 / 10 * X ≤ cb * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0) := by
    have e1 : cb * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        = Pi0 * (cb * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)) := by ring
    rw [e1]
    have h2 : cP0 / (3 * Real.log Z) * (8 / 10 * (cb * η)) = 8 / 10 * X := by rw [hX]; field_simp
    calc 8 / 10 * X = cP0 / (3 * Real.log Z) * (8 / 10 * (cb * η)) := h2.symm
      _ ≤ Pi0 * (8 / 10 * (cb * η)) := mul_le_mul_of_nonneg_right hPi0_ge (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr hPi0nn
  -- costs are small against X
  have hcost_small : 4 * B10 + A * Real.log 2 / (4 * l) * (N : ℝ) ^ K ≤ 3 / 10 * X * (N : ℝ) ^ K := by
    have e1 : 4 * B10 + A * Real.log 2 / (4 * l) * (N : ℝ) ^ K = (4 * c2 / 10 + A * Real.log 2 / 4) / l * (N : ℝ) ^ K := by
      rw [hB10]; field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ hNK.le
    have hsq : Mfin + 1 ≤ Real.sqrt l := by
      rw [show Mfin + 1 = Real.sqrt ((Mfin + 1) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hlfin
    have h13 : l ^ (1 / 3 : ℝ) * Real.sqrt l ≤ l := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlpos]
      calc l ^ (1 / 3 + 1 / 2 : ℝ) ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
        _ = l := Real.rpow_one l
    have hMl : Mfin * Real.log Z ≤ l := by
      have h1 : Mfin * Real.log Z ≤ Mfin * l ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hlogZ_le (by positivity)
      have h2 : Mfin * l ^ (1 / 3 : ℝ) ≤ Real.sqrt l * l ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [hMfin] at hMl
    rw [hX, div_le_iff₀ hlpos]
    have hpos : 0 < cb * η * cP0 := by positivity
    have h3 : (4 * c2 / 10 + A * Real.log 2 / 4) * (10 * Real.log Z) ≤ cb * η * cP0 * l := by
      have := hMl
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at this
      linarith
    rw [show 3 / 10 * (cb * η * cP0 / (3 * Real.log Z)) * l = cb * η * cP0 * l / (10 * Real.log Z) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hfinal : (N : ℝ) ^ K * (8 / 10 * X) - (4 * B10 + A * Real.log 2 / (4 * l) * (N : ℝ) ^ K)
      ≤ boxSurvivors K N P r := by
    have h1 := mul_le_mul_of_nonneg_left hbrack hNK.le
    linarith
  have hlog3 : Real.log Z ≤ Real.log (3 * Z) := Real.log_le_log (by linarith) (by linarith)
  have htarget : η / 2 * (cb * cP0 / 3 / Real.log (3 * Z)) * (N : ℝ) ^ K ≤ 5 / 10 * X * (N : ℝ) ^ K := by
    apply mul_le_mul_of_nonneg_right _ hNK.le
    rw [hX]
    have h1 : cb * cP0 / 3 / Real.log (3 * Z) ≤ cb * cP0 / 3 / Real.log Z :=
      div_le_div_of_nonneg_left (by positivity) hlogZpos hlog3
    have e : 5 / 10 * (cb * η * cP0 / (3 * Real.log Z)) = η / 2 * (cb * cP0 / 3 / Real.log Z) := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

end E3
