import E3.StripleAux

/-!
# Theorem S‴ (periodic middles): assembly

`stripleCore : HeadMidBox → NearMidMass → HeadDimOne → AtomLemma → BourgainChangCor45 →
RudnevPointPlane → StripleCore`.

NC_K skeleton (`nck_main`, `nck_tail`) with the middle avoidance `1_Mid` as the (exact) weight
`midW M`; head and middle lower bound: `HeadMidBox` (a) and Theorem 10.20 for `P₀ ∪ M`; Lemma T:
`HeadMidBox` (b) for tails of relative order `≥ N^{η/2}`; near-middle tails (relative order `< N^{η/2}`):
`NearMidMass` and the one-prime Bourgain–Chang bound; primes above `A₁N` as in NC_K (Bourgain–Chang,
atom lemma, Rudnev). Rudnev is needed for `q > N⁴` with `ord_q(2) ≥ N`: the main term is `≍ 1/log N`
and the trivial bound `1/N` per prime would cost `≍ A/log N`.
-/

namespace E3

namespace S3

open Finset Real

set_option maxHeartbeats 40000000 in
open Classical in
theorem stripleCore (hHMB : HeadMidBox) (hNMM : NearMidMass) (hHD : HeadDimOne) (hAtom : AtomLemma)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) : StripleCore := by
  intro c' η ε hc' hc'3 hη hη1 hε hε1
  obtain ⟨Bm, Cm, hMert⟩ := mertens2
  obtain ⟨K₁, hK₁⟩ := hHD
  set η'' : ℝ := min η (1 / 10) with hη''def
  have hη'' : 0 < η'' := lt_min hη (by norm_num)
  have hη''η : η'' ≤ η := min_le_left _ _
  have hη''10 : η'' ≤ 1 / 10 := min_le_right _ _
  set Lη : ℝ := Real.log (1 / η) + 1 with hLη
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hLη0 : 1 ≤ Lη := by linarith
  obtain ⟨N₀d, hN₀d⟩ := Filter.eventually_atTop.1
    ((FloorSemiring.tendsto_pow_div_factorial_atTop Lη).eventually_lt_const
      (show (0 : ℝ) < η / 16 by positivity))
  set dep := 2 * N₀d + 1 with hdepdef
  have hdepodd : Odd dep := ⟨N₀d, rfl⟩
  have hdepb : Lη ^ (dep + 1) / ((dep + 1).factorial : ℝ) ≤ η / 16 := (hN₀d (dep + 1) (by omega)).le
  obtain ⟨K₀m, hKm⟩ := hHMB c' η ε hc' hc'3 hη hη1 hε hε1 dep
  obtain ⟨εB, hεB, hεB2, hbc⟩ := card_box_hit_le_bc hBC (η'' / 5) (by positivity)
  obtain ⟨εb, hεb, -, hbc2⟩ := card_box_hit_le_bc hBC (η / 2) (by positivity)
  set ε₁ : ℝ := min (η * εb) (1 / 4) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨KD, CD, -, hAtD⟩ := card_box_hit_le_atom hAtom (3 / η'' + 1)
    (by have h1 : 30 ≤ 3 / η'' := by rw [le_div_iff₀ hη'']; linarith
        linarith)
  obtain ⟨cR, CR, hcR, hCR, hRud⟩ := card_box_hit_le_rudnev hR
  set K := 2 * (K₁ + K₀m + KD + 4 + ⌈3 / (η'' * εB)⌉₊ + ⌈3 / ε₁⌉₊) with hKdef
  have hKe : Even K := ⟨K₁ + K₀m + KD + 4 + ⌈3 / (η'' * εB)⌉₊ + ⌈3 / ε₁⌉₊, by omega⟩
  have hK1 : K₁ ≤ K := by omega
  have hK0m : K₀m ≤ K := by omega
  have hKD : KD ≤ K := by omega
  have hK4 : 4 ≤ K := by omega
  have hKηε : 3 ≤ (K : ℝ) * (η'' * εB) := by
    have h1 : 3 / (η'' * εB) ≤ (⌈3 / (η'' * εB)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / (η'' * εB)⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈3 / (η'' * εB)⌉₊ ≤ K by omega)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (show (0 : ℝ) ≤ η'' * εB by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h3
  have hKε₁ : 3 ≤ (K : ℝ) * ε₁ := by
    have h1 : 3 / ε₁ ≤ (⌈3 / ε₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / ε₁⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈3 / ε₁⌉₊ ≤ K by omega)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hε₁.le
    rwa [div_mul_cancel₀ _ hε₁.ne'] at h3
  obtain ⟨ch, Ch, hch, hCh, hHd⟩ := hK₁ K hK1 hKe
  set cP0 : ℝ := Real.exp (-(Bm + |Cm| + 3)) with hcP0
  have hcP0pos : 0 < cP0 := Real.exp_pos _
  set cH : ℝ := ch / 2 with hcH
  have hcHpos : 0 < cH := by positivity
  set c2 : ℝ := 8 / 10 * cH * cP0 / 3 with hc2
  have hc2pos : 0 < c2 := by positivity
  refine ⟨K, hKe, c2 / 2, by positivity, fun A hA => ?_⟩
  set A₁ : ℝ := max 1 (10 * A * Real.log 2 / c2) with hA₁def
  have hA₁ : 1 ≤ A₁ := le_max_left _ _
  have hA₁' : 10 * A * Real.log 2 / c2 ≤ A₁ := le_max_right _ _
  set εm : ℝ := cH * η ^ 2 / 100 with hεm
  have hεmpos : 0 < εm := by positivity
  obtain ⟨H₀m, hMB⟩ := hKm K hK0m hKe A₁ hA₁
  obtain ⟨H₀n, hNMh⟩ := hNMM η hη hη1 A₁ hA₁
  set CDp := max CD 0 with hCDp
  set M1 : ℝ := 10 * 3 ^ K * A / c2 with hM1
  set M2 : ℝ := 10 * 2 ^ K * (1 + CDp) * A / c2 with hM2
  set M3 : ℝ := 2 / cR with hM3
  set M6 : ℝ := 20 * A * 3 ^ K / c2 with hM6
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  have hM30 : 0 ≤ M3 := by positivity
  have hM60 : 0 ≤ M6 := by positivity
  set M4 : ℝ := 6 * η / (ch * cP0) + 3 * η / (εm * cP0) + 1 with hM4
  set M5 : ℝ := 2560 / (η ^ 2 * c2) + 1 / η ^ 2 with hM5
  set Λ : ℝ := max (max (max 100 (10 / η'')) (max (1000 * (Real.log A₁ + |Cm| * (1 + 1 / η))) (Real.log (2000 * Lη) / η)))
    (max (max (Real.log (M1 + M2 + M3 + M6 + A₁ ^ 4 + 1)) (80 * CR * A / c2)) (max M4 M5)) with hΛdef
  refine ⟨max (max (H₀m : ℝ) (H₀n : ℝ)) (Real.exp Λ), fun N hN P r Pmid hP hprod hPm1 hPmN hcls => ?_⟩
  have hNm : (H₀m : ℝ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNn : (H₀n : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNexp : Real.exp Λ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  set l := Real.log N with hldef
  have hlΛ : Λ ≤ l := by rw [hldef, ← Real.exp_le_exp, Real.exp_log hNpos]; exact hNexp
  have hl100 : 100 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl10η : 10 / η'' ≤ l := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hlA1 : 1000 * (Real.log A₁ + |Cm| * (1 + 1 / η)) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlL : Real.log (2000 * Lη) / η ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlM : Real.log (M1 + M2 + M3 + M6 + A₁ ^ 4 + 1) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlR : 80 * CR * A / c2 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlΛ
  have hlM4 : M4 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlM5 : M5 ≤ l := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlΛ
  have hlpos : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hpowH : ∀ x : ℝ, (N : ℝ) ^ x = Real.exp (x * l) := fun x => rpow_eq_exp_log hNpos x
  have hexp_ge : ∀ (x b : ℝ), 0 < b → Real.log b ≤ x * l → b ≤ (N : ℝ) ^ x := by
    intro x b hb h; rw [hpowH, ← Real.exp_log hb]; exact Real.exp_le_exp.2 h
  have hNM : M1 + M2 + M3 + M6 + A₁ ^ 4 + 1 ≤ N := by
    have h1 := hexp_ge 1 (M1 + M2 + M3 + M6 + A₁ ^ 4 + 1) (by positivity) (by linarith)
    rwa [Real.rpow_one] at h1
  have hA14 : (0 : ℝ) ≤ A₁ ^ 4 := by positivity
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
  have hηl : 10 ≤ η * l := le_trans hη''l (mul_le_mul_of_nonneg_right hη''η hlpos.le)
  set y : ℝ := (N : ℝ) ^ η with hydef
  set y'' : ℝ := (N : ℝ) ^ η'' with hy''def
  have hy2000 : 2000 * Lη ≤ y := hexp_ge η _ (by positivity) (by
    have h1 := mul_le_mul_of_nonneg_left hlL hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at h1)
  have hy2 : 2 ≤ y := by linarith
  have hy4 : 4 ≤ y := hexp_ge η 4 (by norm_num) (by
    have : Real.log 4 < 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    linarith)
  have hy''y : y'' ≤ y := Real.rpow_le_rpow_of_exponent_le hN1 hη''η
  have hy''2 : 2 ≤ y'' := hexp_ge η'' 2 (by norm_num) (by
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith)
  have hPmidN : Pmid ≤ N := by
    have h1 : (Pmid : ℝ) ≤ N := le_trans hPmN (by
      calc (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one _)
    exact_mod_cast h1
  -- partition of P
  set Z := MS.Z1 c' N with hZdef
  set P₀ := P.filter (fun p => (ord2 p : ℝ) ≤ Z) with hP₀
  set M := P.filter (fun p => Z < ord2 p ∧ (ord2 p : ℝ) < y) with hMdef
  set T := P.filter (fun p => y ≤ ord2 p ∧ (p : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ (η / 2) ≤ relOrd p Pmid) with hT
  set NMs := P.filter (fun p => y ≤ ord2 p ∧ (p : ℝ) ≤ A₁ * N ∧ (relOrd p Pmid : ℝ) < (N : ℝ) ^ (η / 2)) with hNMs
  set R1 := P.filter (fun p => y'' ≤ ord2 p ∧ A₁ * N < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (4 : ℕ)) with hR1
  set R2 := P.filter (fun p => y'' ≤ ord2 p ∧ (N : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < N) with hR2
  set R3 := P.filter (fun p => y ≤ ord2 p ∧ (N : ℝ) ^ (4 : ℕ) < p ∧ N ≤ ord2 p) with hR3
  set Rem := NMs ∪ R1 ∪ R2 ∪ R3 with hRem
  have hcov : P ⊆ P₀ ∪ M ∪ T ∪ Rem := by
    intro p hp
    rcases le_or_gt (ord2 p : ℝ) Z with h1 | h1
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_filter.2 ⟨hp, h1⟩))))))
    rcases lt_or_ge (ord2 p : ℝ) y with h2 | h2
    · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h1, h2⟩))))))
    rcases le_or_gt (p : ℝ) (A₁ * N) with h4 | h4
    · rcases le_or_gt ((N : ℝ) ^ (η / 2)) (relOrd p Pmid) with h5 | h5
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h4, h5⟩))))
      · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl
          (mem_filter.2 ⟨hp, h2, h4, h5⟩))))))))
    have h2'' : y'' ≤ ord2 p := le_trans hy''y h2
    rcases le_or_gt (p : ℝ) ((N : ℝ) ^ (4 : ℕ)) with h5 | h5
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr
        (mem_filter.2 ⟨hp, h2'', h4, h5⟩))))))))
    rcases lt_or_ge (ord2 p) N with h6 | h6
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2'', h5, h6⟩))))))
    · exact mem_union.2 (Or.inr (mem_union.2 (Or.inr (mem_filter.2 ⟨hp, h2, h5, h6⟩))))
  have hP₀prop : ∀ p ∈ P₀, MS.IsHead c' N p := by
    intro p hp; rw [hP₀, mem_filter] at hp; exact ⟨(hP p hp.1).1, (hP p hp.1).2, hp.2⟩
  have hMprop : ∀ q ∈ M, IsMidP c' η N Pmid q := by
    intro q hq; rw [hMdef, mem_filter] at hq
    refine ⟨(hP q hq.1).1, (hP q hq.1).2, hq.2.1, hq.2.2, ?_⟩
    rcases hcls q hq.1 with h | h | h
    · exact absurd h (not_le.2 hq.2.1)
    · exact absurd h (not_le.2 hq.2.2)
    · exact h.2.2
  -- Π = V(P₀ ∪ M) ≥ c/(η log N)
  set Pi0 := Vprod (P₀ ∪ M) with hPi0def
  have hS : ∀ p ∈ P₀ ∪ M, p.Prime := by
    intro p hp; rw [mem_union] at hp
    rcases hp with h | h
    · exact (hP₀prop p h).1
    · exact (hMprop p h).1
  have hZy : Z ≤ y := by
    rw [hZdef, hydef]; unfold MS.Z1
    rw [hpowH]; apply Real.exp_le_exp.2
    rw [← hldef]
    have h2 : l ^ c' * l ^ (1 - c') = l := by rw [← Real.rpow_add hlpos]; norm_num
    have h3 : 1 / η ≤ l ^ (1 - c') := by
      have h5 : l ^ (1 / 2 : ℝ) ≤ l ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      have h6 : 1 / η ≤ l ^ (1 / 2 : ℝ) := by
        have h7 : 1 / η ^ 2 ≤ l := by
          have : 0 ≤ 2560 / (η ^ 2 * c2) := by positivity
          linarith
        rw [← Real.sqrt_eq_rpow]
        rw [show 1 / η = Real.sqrt ((1 / η) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        apply Real.sqrt_le_sqrt
        rw [div_pow, one_pow]; exact h7
      linarith
    have h4 : l ^ c' * (1 / η) ≤ l ^ c' * l ^ (1 - c') := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [h2] at h4
    have h8 : l ^ c' = η * (l ^ c' * (1 / η)) := by field_simp
    rw [h8]
    nlinarith
  have hordS : ∀ p ∈ P₀ ∪ M, (ord2 p : ℝ) ≤ y := by
    intro p hp; rw [mem_union] at hp
    rcases hp with h | h
    · exact le_trans (hP₀prop p h).2.2 hZy
    · exact (hMprop p h).2.2.2.1.le
  have hbig : (((P₀ ∪ M).filter (fun p : ℕ => y ^ 3 < (p : ℝ))).card : ℝ) ≤ (y + 1) ^ 2 := by
    have hsub : (P₀ ∪ M).filter (fun p : ℕ => y ^ 3 < (p : ℝ)) ⊆ P.filter (fun p => ord2 p ≤ ⌊y⌋₊) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨?_, Nat.le_floor (hordS p hp.1)⟩
      rcases mem_union.1 hp.1 with h | h
      · exact (mem_filter.1 h).1
      · exact (mem_filter.1 h).1
    have h1 := card_le_card hsub
    have h2 := card_ord_le_le P hP ⌊y⌋₊
    have h3 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ y + 1 := by push_cast; linarith [Nat.floor_le (show 0 ≤ y by linarith)]
    have h4 : (((P₀ ∪ M).filter (fun p : ℕ => y ^ 3 < (p : ℝ))).card : ℝ) ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h1.trans h2
    exact h4.trans (pow_le_pow_left₀ (by positivity) h3 2)
  have hZX : 2 * (y + 1) ^ 2 / y ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hlogX : Real.log (y ^ 3) = 3 * η * l := by
    rw [Real.log_pow, hydef, Real.log_rpow hNpos]; push_cast; ring
  have hX3 : 3 ≤ y ^ 3 := by nlinarith
  have hPi0_ge : cP0 / (3 * η * l) ≤ Pi0 :=
    nck_Pi Bm Cm hMert (P₀ ∪ M) (y ^ 3) y η l hX3 hS hbig hZX hlogX hη hlpos
  have hPi0nn : 0 ≤ Pi0 := le_trans (by positivity) hPi0_ge
  -- the weights
  have hsand : ∀ x : Fin K → ℕ, (midW M).eval r x ≤ avoidI M r x ∧ avoidI M r x ≤ (midW M).eval r x := by
    intro x; rw [midW_eval]; exact ⟨le_rfl, le_rfl⟩
  have hTprop : ∀ p ∈ T, p.Prime ∧ y < p ∧ (p : ℝ) ≤ A₁ * N := by
    intro p hp; rw [hT, mem_filter] at hp
    have hlt := ord2_lt (hP p hp.1).1 (hP p hp.1).2
    exact ⟨(hP p hp.1).1, lt_of_le_of_lt hp.2.1 (by exact_mod_cast hlt), hp.2.2.1⟩
  have hTpos : ∀ p ∈ T, 1 ≤ p := fun p hp => (hTprop p hp).1.one_lt.le
  have hT2 : ∀ p ∈ T, 2 ≤ p := fun p hp => (hTprop p hp).1.two_le
  have hl3 : Real.log N ^ (-3 : ℝ) = 1 / l ^ 3 := by
    rw [← hldef, Real.rpow_neg hlpos.le, ← one_div]; norm_cast
  have hl3low : 1 / l ^ 3 ≤ cH * (cP0 / (3 * η * l)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 6 * η / (ch * cP0) ≤ l := by
      have : 0 ≤ 3 * η / (εm * cP0) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e : cH * (cP0 / (3 * η * l)) * l ^ 3 = ch * cP0 * l ^ 2 / (6 * η) := by rw [hcH]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hl3mix : 1 / l ^ 3 ≤ εm * (cP0 / (3 * η * l)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 3 * η / (εm * cP0) ≤ l := by
      have : 0 ≤ 6 * η / (ch * cP0) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e : εm * (cP0 / (3 * η * l)) * l ^ 3 = εm * cP0 * l ^ 2 / (3 * η) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hlow : cH * Pi0 ≤ boxMean K N (fun x => avoidI P₀ r x * (midW M).eval r x) := by
    simp only [midW_eval]
    have hab := (hMB N hNm P₀ M ∅ Pmid r r hPm1 hPmN hP₀prop hMprop (by simp)
      (fun p hp => absurd hp (Finset.notMem_empty p))).1
    have hhead := (hHd y hy2 (P₀ ∪ M) r (fun p hp => ⟨hS p hp, by
      rcases mem_union.1 hp with h | h
      · exact (hP₀prop p h).2.1
      · exact (hMprop p h).2.1, hordS p hp⟩)).1
    rw [hl3] at hab
    have h1 : cH * Pi0 ≤ ch * Pi0 - cH * (cP0 / (3 * η * l)) := by
      have : cH * (cP0 / (3 * η * l)) ≤ cH * Pi0 := mul_le_mul_of_nonneg_left hPi0_ge hcHpos.le
      rw [hcH] at this ⊢; linarith
    have h2 := (abs_le.1 hab).1
    linarith
  have hgap : boxMean K N (fun x => avoidI P₀ r x * ((midW M).eval r x - (midW M).eval r x)) ≤ 0 * Pi0 := by
    simp [boxMean]
  have hmix : ∀ J ⊆ T, J.card ≤ dep → ∀ w ∈ [midW M, midW M],
      |boxMean K N (fun x => avoidI P₀ r x * w.eval r x * xS J r x)
        - boxMean K N (fun x => avoidI P₀ r x * w.eval r x) / (∏ p ∈ J, (p : ℝ))|
        ≤ εm * Pi0 / (∏ p ∈ J, (p : ℝ)) := by
    intro J hJ hJc w hw
    have hw' : w = midW M := by simpa using hw
    subst hw'
    have hNJ : 0 < ∏ p ∈ J, (p : ℝ) := Finset.prod_pos (fun p hp => by
      have := hTpos p (hJ hp); exact_mod_cast (show 0 < p by omega))
    have h := (hMB N hNm P₀ M J Pmid r r hPm1 hPmN hP₀prop hMprop hJc (fun p hp => by
        have h1 := hJ hp; rw [hT, mem_filter] at h1
        exact ⟨(hP p h1.1).1, h1.2.2.1, h1.2.1, h1.2.2.2⟩)).2
    simp only [midW_eval, MS.NJ] at h ⊢
    rw [hl3] at h
    refine le_trans h (div_le_div_of_nonneg_right ?_ hNJ.le)
    have : εm * (cP0 / (3 * η * l)) ≤ εm * Pi0 := mul_le_mul_of_nonneg_left hPi0_ge hεmpos.le
    linarith
  -- tail
  have hlam : ∑ p ∈ T, 1 / (p : ℝ) ≤ Real.log (1 / η) + 1 / 1000 := by
    have h1 := lam_le Bm Cm hMert N η A₁ hη hη1.le hA₁ hN2 hy2 T hTprop
    have h2 : (Real.log A₁ + |Cm| + |Cm| / η) / Real.log N ≤ 1 / 1000 := by
      rw [← hldef, div_le_iff₀ hlpos]
      have : Real.log A₁ + |Cm| + |Cm| / η = Real.log A₁ + |Cm| * (1 + 1 / η) := by ring
      linarith
    linarith
  obtain ⟨hbonf, hbr⟩ := nck_tail T dep hdepodd cH 0 εm η y hcHpos hη le_rfl (by positivity) rfl hT2
    (fun p hp => (hTprop p hp).2.1) hy2000 hlogη hlam hdepb
  have hmain := nck_main (K := K) N (by omega) P P₀ M T Rem r hcov (midW M) (midW M)
    dep hdepodd cH 0 εm Pi0 hcHpos.le le_rfl hεmpos.le hPi0nn hsand hlow hgap hmix hTpos hbonf
  have hbrack : c2 / l ≤ cH * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0) := by
    have e1 : cH * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        = Pi0 * (cH * bonf dep T (fun p => 1 / (p : ℝ))
        - 0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - εm * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0)) := by ring
    rw [e1]
    have h2 : cP0 / (3 * η * l) * (8 / 10 * (cH * η)) = c2 / l := by
      rw [hc2]; field_simp
    calc c2 / l = cP0 / (3 * η * l) * (8 / 10 * (cH * η)) := h2.symm
      _ ≤ Pi0 * (8 / 10 * (cH * η)) := mul_le_mul_of_nonneg_right hPi0_ge (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr hPi0nn
  -- removed primes
  have hPcard : (P.card : ℝ) ≤ A * N :=
    card_le_budget P A N (fun q hq => (hP q hq).1.two_le) hprod
  have hNK : (0 : ℝ) < (N : ℝ) ^ K := by positivity
  set B10 : ℝ := c2 * (N : ℝ) ^ K / (10 * l) with hB10
  have hR1_cost := nck_cost_R1 K N r P hP A A₁ η'' εB y'' l c2 hNpos hN1 hN2R hldef hlpos hη'' hη''10 hεB hεB2
    hy''def hKηε hA hA₁ hc2pos hA₁' (by linarith) hprod hPcard
    (fun q hq hq2 hT => hbc K N q r hq hq2 hT)
  have hR2_cost := nck_cost_R2 K N r P hP A η'' y'' l c2 CD hNpos hN1 hldef hlpos hη'' hy''def hy''2 hA hc2pos
    (by linarith) hPcard (fun q hq hq2 hd2 hdH => hAtD K hKD hKe N q r hq hq2 hd2 hdH)
  have hR3_cost := nck_cost_R3 K N r P hP A y l c2 cR CR hNpos hN1 hldef hlpos hA hc2pos hcR hCR hK4
    (by linarith) hlR hPcard hRud
  -- near-middle tails
  have hNMsprop : ∀ q ∈ NMs, (q : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ η ≤ ord2 q := by
    intro q hq; rw [hNMs, mem_filter] at hq; exact ⟨hq.2.2.1, hq.2.1⟩
  have hNA2 : A₁ < N := by
    have h1 : A₁ ≤ A₁ ^ 2 := by nlinarith
    have h2 : A₁ ^ 2 ≤ A₁ ^ 4 := by nlinarith
    linarith
  have hNM_cost0 := nearmid_cost K N r NMs εb η A₁ (fun q hq => hP q (mem_filter.1 hq).1) hεb hη hη1 hA₁ hN1
    (by linarith) (fun q hq hq2 hT => hbc2 K N q r hq hq2 hT) hNMsprop hNA2
  have hNMmass : ∑ q ∈ NMs, (1 : ℝ) / q ≤ (N : ℝ) ^ (-(η / 8)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (hNMh N hNn P Pmid hP hPm1 hPmidN)
    intro q hq; rw [hNMs, mem_filter] at hq; rw [mem_filter]
    exact ⟨hq.1, hq.2.2.1, hq.2.1, hq.2.2.2⟩
  have hNMcard : (NMs.card : ℝ) ≤ A * N := le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hPcard
  have hpow3 : (3 * (N : ℝ) ^ (1 - ε₁)) ^ K ≤ 3 ^ K * (N : ℝ) ^ K / (N : ℝ) ^ (3 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 - ε₁)), ← Real.rpow_mul hNpos.le]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (by positivity), ← Real.rpow_natCast (N : ℝ) K, ← Real.rpow_natCast (N : ℝ) 3,
      ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast; nlinarith
  have hNMexp : (N : ℝ) ^ (-(η / 8)) ≤ c2 / (20 * l) := by
    rw [hpowH, show -(η / 8) * l = -(η / 8 * l) by ring, Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ η / 8 * l by positivity)
    have h2 : 2560 / (η ^ 2 * c2) ≤ l := by
      have : 0 ≤ 1 / η ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : 20 * l ≤ c2 * ((η / 8 * l) ^ 2 / 2) := by
      have e : c2 * ((η / 8 * l) ^ 2 / 2) = (l * (η ^ 2 * c2)) * l / 128 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h2 hlpos.le
      nlinarith
    have h4 : 0 ≤ 1 + η / 8 * l := by positivity
    nlinarith
  have hNMA : A * N * (3 ^ K * (N : ℝ) ^ K / (N : ℝ) ^ (3 : ℕ)) ≤ c2 / (20 * l) * (N : ℝ) ^ K := by
    have hNl : l ≤ N := by
      have := Real.add_one_le_exp l
      rw [hldef, Real.exp_log hNpos] at this; linarith
    have hNM6 : M6 ≤ N := by linarith
    rw [hM6, div_le_iff₀ hc2pos] at hNM6
    have e : A * N * (3 ^ K * (N : ℝ) ^ K / (N : ℝ) ^ (3 : ℕ)) = (A * 3 ^ K) * (N : ℝ) ^ K / (N : ℝ) ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : c2 / (20 * l) * (N : ℝ) ^ K * (N : ℝ) ^ 2 = (N : ℝ) ^ K * (c2 * N * N / (20 * l)) := by ring
    rw [e2, mul_comm (A * 3 ^ K)]
    apply mul_le_mul_of_nonneg_left _ hNK.le
    rw [le_div_iff₀ (by positivity)]
    have h1 : 20 * A * 3 ^ K ≤ N * c2 := by linarith
    have h2 : A * 3 ^ K * (20 * l) ≤ (N * c2) * l := by nlinarith
    have h3 : (N * c2) * l ≤ (N * c2) * N := mul_le_mul_of_nonneg_left hNl (by positivity)
    nlinarith
  have hNM_cost : ∑ q ∈ NMs, (((box K N).filter (hit q r)).card : ℝ) ≤ B10 := by
    have h1 : (N : ℝ) ^ K * ∑ q ∈ NMs, (1 : ℝ) / q ≤ (N : ℝ) ^ K * (c2 / (20 * l)) :=
      mul_le_mul_of_nonneg_left (hNMmass.trans hNMexp) hNK.le
    have h2 : (NMs.card : ℝ) * (3 * (N : ℝ) ^ (1 - ε₁)) ^ K ≤ c2 / (20 * l) * (N : ℝ) ^ K := by
      refine le_trans ?_ hNMA
      exact mul_le_mul hNMcard hpow3 (by positivity) (by positivity)
    have e : B10 = (N : ℝ) ^ K * (c2 / (20 * l)) + c2 / (20 * l) * (N : ℝ) ^ K := by rw [hB10]; field_simp; ring
    rw [e]
    have := hNM_cost0
    rw [← hε₁def] at this
    linarith
  have hRem_cost : ∑ p ∈ Rem, (((box K N).filter (hit p r)).card : ℝ) ≤ 5 * B10 := by
    have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ p ∈ S, (((box K N).filter (hit p r)).card : ℝ) :=
      fun S => Finset.sum_nonneg (fun _ _ => by positivity)
    have hu : ∀ S1 S2 : Finset ℕ, ∑ p ∈ S1 ∪ S2, (((box K N).filter (hit p r)).card : ℝ)
        ≤ ∑ p ∈ S1, (((box K N).filter (hit p r)).card : ℝ)
          + ∑ p ∈ S2, (((box K N).filter (hit p r)).card : ℝ) := by
      intro S1 S2
      rw [← Finset.sum_union_inter]
      have := hnn (S1 ∩ S2); linarith
    have h1 := hu (NMs ∪ R1 ∪ R2) R3
    have h2 := hu (NMs ∪ R1) R2
    have h3 := hu NMs R1
    linarith
  have hfinal : (N : ℝ) ^ K * (c2 / l) - 5 * B10 ≤ boxSurvivors K N P r := by
    have h1 := mul_le_mul_of_nonneg_left hbrack hNK.le
    linarith
  have e1 : (N : ℝ) ^ K * (c2 / l) - 5 * B10 = c2 / 2 * (N : ℝ) ^ K / Real.log N := by
    rw [hB10, ← hldef]; field_simp; ring
  linarith

end S3

end E3
