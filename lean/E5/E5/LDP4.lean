import E5.LDP3

/-!
# Corollary 6.15 (paper `cor:growing-tilt`), modulo Theorem 6.14 for real tilts

Paper: "Assume GRH. For `λ ∈ [0.416, 1/2)`, `#{p<2^L : wt(p) ≤ λL} = 2^{L H₂(λ) + O(√(L log L))}`, and for
`λ ∈ (1/2, 0.584]`, `#{p<2^L : wt(p) ≥ λL} = 2^{L H₂(λ) + O(√(L log L))}`."

Here GRH enters only through Theorem 6.14, used as the named hypothesis `TiltPNT qlo qhi`
(real tilts, a window slightly beyond `[lo, hi]`, as in the paper's endpoint-slack sentence). The
`O` constant is uniform in `λ`; the proof gives `O(√L)`.
-/

namespace E5

open Real Finset

/-- Lipschitz bound for the entropy near `1/2`: `|h'(c)| ≤ 1/2` for `c ∈ [2/5, 3/5]` -/
lemma binEntropy_lip {x y : ℝ} (hx : 2 / 5 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3 / 5) :
    |binEntropy y - binEntropy x| ≤ (y - x) / 2 := by
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope binEntropy h binEntropy_continuous.continuousOn
    (fun t ht => (differentiableAt_binEntropy (by linarith [ht.1]) (by linarith [ht.2])).differentiableWithinAt)
  rw [deriv_binEntropy] at hd
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  have hyx : 0 < y - x := by linarith
  have e : binEntropy y - binEntropy x = (Real.log (1 - c) - Real.log c) * (y - x) := by
    rw [hd]; field_simp
  rw [e, abs_mul, abs_of_pos hyx]
  have hb : |Real.log (1 - c) - Real.log c| ≤ 1 / 2 := by
    rw [abs_le]
    constructor
    · -- log(1−c) − log c = −log(c/(1−c)) ≥ −(c/(1−c) − 1)
      have := Real.log_le_sub_one_of_pos (show 0 < c / (1 - c) by positivity)
      rw [Real.log_div hc0.ne' hc1.ne'] at this
      have : c / (1 - c) ≤ 3 / 2 := by rw [div_le_iff₀ hc1]; linarith [hc.2]
      linarith
    · have := Real.log_le_sub_one_of_pos (show 0 < (1 - c) / c by positivity)
      rw [Real.log_div hc1.ne' hc0.ne'] at this
      have : (1 - c) / c ≤ 3 / 2 := by rw [div_le_iff₀ hc0]; linarith [hc.1]
      linarith
  nlinarith [abs_nonneg (Real.log (1 - c) - Real.log c)]

/-- **Corollary 6.15, modulo Theorem 6.14 (real tilts) on a window `[qlo, qhi] ⊋ [lo, hi]`.**
There are `C` and `L₀` such that for every `L ≥ L₀`:
for every `λ ∈ (1/2, hi]`, `|log₂ #{p < 2^L prime : s₂(p) ≥ λL} − L·H₂(λ)| ≤ C√(L log L)`, and
for every `λ ∈ [lo, 1/2)`, `|log₂ #{p < 2^L prime : s₂(p) ≤ λL} − L·H₂(λ)| ≤ C√(L log L)`. -/
theorem cor_6_15 (qlo qhi lo hi : ℝ) (hqlo : 2 / 5 ≤ qlo) (hqhi : qhi ≤ 3 / 5) (hlo : qlo < lo)
    (hhi : hi < qhi) (hlo2 : lo < 1 / 2) (hhi2 : 1 / 2 < hi) (hT : TiltPNT qlo qhi) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ hi →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, lo ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) := by
  obtain ⟨L₁, hL₁⟩ := conc qlo qhi hqlo hqhi hT
  set δ := min (qhi - hi) (lo - qlo) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨8, max (max L₁ 64) (⌈(4 / δ) ^ 2⌉₊), fun L hL => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL64 : (64 : ℝ) ≤ L := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLδ : (4 / δ) ^ 2 ≤ L := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hLpos : (0 : ℝ) < L := by linarith
  set sq := √(L : ℝ) with hsq
  have hsqpos : 0 < sq := Real.sqrt_pos.2 hLpos
  have hsqsq : sq * sq = L := Real.mul_self_sqrt hLpos.le
  have h4δ : 4 / sq ≤ δ := by
    have : 4 / δ ≤ sq := by
      rw [hsq]; apply Real.le_sqrt_of_sq_le hLδ
    rw [div_le_iff₀ hsqpos]; rw [div_le_iff₀ hδ0] at this; linarith
  have hδ1 : δ ≤ qhi - hi := min_le_left _ _
  have hδ2 : δ ≤ lo - qlo := min_le_right _ _
  have h2L : 2 / sq * L = 2 * sq := by rw [← hsqsq]; field_simp
  have hlog2 : (5 : ℝ) / 8 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hlog2' : 0 < Real.log 2 := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hsqrt : sq ≤ √(L * Real.log L) := by
    rw [hsq]; apply Real.sqrt_le_sqrt; nlinarith
  -- from natural-log bounds to the statement
  have finish : ∀ (cnt : ℕ) (lam : ℝ), (0 : ℝ) < cnt →
      L * binEntropy lam - 5 * sq ≤ Real.log cnt → Real.log cnt ≤ L * binEntropy lam →
      |Real.logb 2 cnt - L * H2 lam| ≤ 8 * √(L * Real.log L) := by
    intro cnt lam hc hlow hup
    have e : Real.logb 2 cnt - L * H2 lam = (Real.log cnt - L * binEntropy lam) / Real.log 2 := by
      unfold Real.logb H2; field_simp
    rw [e, abs_div, abs_of_pos hlog2', div_le_iff₀ hlog2']
    have : |Real.log cnt - L * binEntropy lam| ≤ 5 * sq := by rw [abs_le]; constructor <;> linarith
    nlinarith [Real.sqrt_nonneg (L * Real.log L)]
  constructor
  · intro lam h1 h2
    set ls := lam + 2 / sq
    obtain ⟨hpos, hb⟩ := hL₁ L hL1 ls (by
        have : 0 < 2 / sq := by positivity
        linarith) (by
        have : 2 / sq + 2 / sq = 4 / sq := by ring
        linarith)
    rw [← hsq] at hpos hb
    set S := (primesBelow L).filter (fun p => ls * L - 2 * sq ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ ls * L + 2 * sq)
    have hsub : S ⊆ (primesBelow L).filter (fun p => lam * L ≤ (s2 p : ℝ)) := by
      intro p hp
      simp only [S, mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have : ls * L - 2 * sq = lam * L := by simp only [ls]; rw [add_mul, h2L]; ring
      linarith [hp.2.1]
    have hcard : (S.card : ℝ) ≤ countGe L lam := by exact_mod_cast card_le_card hsub
    have hcpos : (0 : ℝ) < countGe L lam := lt_of_lt_of_le hpos hcard
    have hup := chernoff_ge L (le_of_lt h1) (by linarith)
    have hent := binEntropy_lip (show 2 / 5 ≤ lam by linarith) (show lam ≤ ls by
      simp only [ls]; have : 0 < 2 / sq := by positivity
      linarith) (show ls ≤ 3 / 5 by
      simp only [ls]; have : 2 / sq ≤ 4 / sq := by
        apply div_le_div_of_nonneg_right (by norm_num) hsqpos.le
      linarith)
    rw [abs_le] at hent
    apply finish _ lam hcpos
    · have h3 : Real.log S.card ≤ Real.log (countGe L lam) := Real.log_le_log hpos hcard
      have h4 : (L : ℝ) * ((ls - lam) / 2) = sq := by simp only [ls]; rw [← hsqsq]; field_simp; ring
      nlinarith [hent.1]
    · rw [← Real.log_exp (L * binEntropy lam)]; exact Real.log_le_log hcpos hup
  · intro lam h1 h2
    set ls := lam - 2 / sq
    obtain ⟨hpos, hb⟩ := hL₁ L hL1 ls (by
        have : 2 / sq + 2 / sq = 4 / sq := by ring
        linarith) (by
        have : 0 < 2 / sq := by positivity
        linarith)
    rw [← hsq] at hpos hb
    set S := (primesBelow L).filter (fun p => ls * L - 2 * sq ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ ls * L + 2 * sq)
    have hsub : S ⊆ (primesBelow L).filter (fun p => (s2 p : ℝ) ≤ lam * L) := by
      intro p hp
      simp only [S, mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have : ls * L + 2 * sq = lam * L := by simp only [ls]; rw [sub_mul, h2L]; ring
      linarith [hp.2.2]
    have hcard : (S.card : ℝ) ≤ countLe L lam := by exact_mod_cast card_le_card hsub
    have hcpos : (0 : ℝ) < countLe L lam := lt_of_lt_of_le hpos hcard
    have hup := chernoff_le L (show 0 < lam by linarith) (le_of_lt h2)
    have hent := binEntropy_lip (show 2 / 5 ≤ ls by
      simp only [ls]; have : 2 / sq ≤ 4 / sq := by
        apply div_le_div_of_nonneg_right (by norm_num) hsqpos.le
      linarith) (show ls ≤ lam by
      simp only [ls]; have : 0 < 2 / sq := by positivity
      linarith) (show lam ≤ 3 / 5 by linarith)
    rw [abs_le] at hent
    apply finish _ lam hcpos
    · have h3 : Real.log S.card ≤ Real.log (countLe L lam) := Real.log_le_log hpos hcard
      have h4 : (L : ℝ) * ((lam - ls) / 2) = sq := by simp only [ls]; rw [← hsqsq]; field_simp; ring
      nlinarith [hent.2]
    · rw [← Real.log_exp (L * binEntropy lam)]; exact Real.log_le_log hcpos hup

end E5

namespace E5

/-- **Corollary 6.15 as stated in paper v24** (`λ ∈ [0.416, 1/2)` and `(1/2, 0.584]`), modulo Theorem 6.14
for real tilts on `[0.4159, 0.5841]` (the paper's endpoint slack: "the certificate passes at `q = 0.5841`"). -/
theorem cor_6_15_paper (hT : TiltPNT (4159 / 10000) (5841 / 10000)) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 584 / 1000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 416 / 1000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT

/-- the A′ version (`λ` in `[0.46677, 0.53323]`), modulo A′ for real tilts on `[0.46674, 0.53326]` -/
theorem cor_6_15_Aprime (hT : TiltPNT (46674 / 100000) (53326 / 100000)) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 53323 / 100000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 46677 / 100000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15 _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT

end E5
