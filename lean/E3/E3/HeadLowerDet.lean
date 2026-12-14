import E3.HeadConv

/-!
# Theorem 10.20: the lower recurrence in probability form
-/

namespace E3

open Finset Real

open Classical in
/-- Removing tests: `#avoid(P) ≥ #avoid(S) - ∑_{q∈Bad} #B_q` when `P ⊆ S ∪ Bad`. -/
lemma avoid_card_ge (K M : ℕ) [NeZero M] (P S Bad : Finset ℕ) (t : ℕ → ℕ) (hcov : P ⊆ S ∪ Bad) :
    ((univ.filter (avoidC (K := K) (M := M) S t)).card : ℝ)
      - ∑ q ∈ Bad, ((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ)
      ≤ ((univ.filter (avoidC (K := K) (M := M) P t)).card : ℝ) := by
  have hsub : univ.filter (avoidC (K := K) (M := M) S t) ⊆
      univ.filter (avoidC (K := K) (M := M) P t) ∪ Bad.biUnion (fun q => univ.filter (hitC (K := K) (M := M) q t)) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    by_cases hP : avoidC P t a
    · exact mem_union.2 (Or.inl (by simpa using hP))
    · unfold avoidC at hP
      push_neg at hP
      obtain ⟨p, hp, hhit⟩ := hP
      rcases mem_union.1 (hcov hp) with h | h
      · exact absurd hhit (ha p h)
      · exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨p, h, by simpa using hhit⟩))
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_biUnion_le (s := Bad) (t := fun q => univ.filter (hitC (K := K) (M := M) q t))
  have h3 : (univ.filter (avoidC (K := K) (M := M) S t)).card ≤ (univ.filter (avoidC (K := K) (M := M) P t)).card
      + ∑ q ∈ Bad, (univ.filter (hitC (K := K) (M := M) q t)).card := by omega
  have h4 : ((univ.filter (avoidC (K := K) (M := M) S t)).card : ℝ) ≤ ((univ.filter (avoidC (K := K) (M := M) P t)).card : ℝ)
      + ∑ q ∈ Bad, ((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ) := by exact_mod_cast h3
  linarith

open Classical in
/-- **Lower recurrence, probability form.** -/
theorem lower_det (K₀ : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFib : ∀ K : ℕ, K₀ ≤ K → ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n]
      (q s R : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n →
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → ∀ o : Cplx K m,
        |((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
          - (n : ℝ) ^ K / q| ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2)
    (K : ℕ) (hK : K₀ ≤ K) (P old Qg Bad : Finset ℕ) (t : ℕ → ℕ) (Y : ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hold : old ⊆ P) (hQgP : Qg ⊆ P) (hBadP : Bad ⊆ P)
    (hcov : P ⊆ old ∪ Qg ∪ Bad)
    (hQg : ∀ q ∈ Qg, (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart Y (ord2 q) ∧ 1 / (q : ℝ) + C / (q : ℝ) ^ 2 ≤ 1) :
    (∏ q ∈ Qg, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))) * headProb K old t
      - ∑ q ∈ Qg, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
          ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), hitProb K p t
      - ∑ q ∈ Bad, hitProb K q t
      ≤ headProb K P t := by
  set M := lcmOrd P with hMdef
  have hM := lcmOrd_pos P hP
  haveI : NeZero M := ⟨hM.ne'⟩
  have hMK : (0 : ℝ) < (M : ℝ) ^ K := by positivity
  have hdvdP : ∀ p ∈ P, ord2 p ∣ M := fun p hp => ord2_dvd_lcmOrd hp
  have hiter := lower_iter K₀ C hC hFib K hK M old Qg t Y (fun p hp => hdvdP p (hold hp))
    (fun q hq => ⟨(hP q (hQgP hq)).1, (hP q (hQgP hq)).2, hdvdP q (hQgP hq), (hQg q hq).1, (hQg q hq).2⟩)
    Qg le_rfl
  have hrem := avoid_card_ge K M P (old ∪ Qg) Bad t hcov
  -- divide by M^K
  have hconvP := avoid_count_eq K M P t hP dvd_rfl
  have hconvO := avoid_count_eq K M old t (fun p hp => hP p (hold hp)) (Finset.lcm_mono hold)
  have hconvH : ∀ p ∈ P, ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ) / (M : ℝ) ^ K = hitProb K p t :=
    fun p hp => hit_count_eq K M p t (hP p hp).1 (hP p hp).2 (hdvdP p hp)
  have hsub1 : ∀ q ∈ Qg, ∀ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), p ∈ P := by
    intro q _ p hp
    rcases mem_union.1 (mem_filter.1 hp).1 with h | h
    · exact hold h
    · exact hQgP h
  have key : ((univ.filter (avoidC (K := K) (M := M) P t)).card : ℝ) / (M : ℝ) ^ K
      ≥ (∏ q ∈ Qg, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))) *
          (((univ.filter (avoidC (K := K) (M := M) old t)).card : ℝ) / (M : ℝ) ^ K)
        - ∑ q ∈ Qg, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
            ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)),
              (((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ) / (M : ℝ) ^ K)
        - ∑ q ∈ Bad, (((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ) / (M : ℝ) ^ K) := by
    rw [ge_iff_le, le_div_iff₀ hMK]
    have e : ((∏ q ∈ Qg, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))) *
          (((univ.filter (avoidC (K := K) (M := M) old t)).card : ℝ) / (M : ℝ) ^ K)
        - ∑ q ∈ Qg, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
            ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)),
              (((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ) / (M : ℝ) ^ K)
        - ∑ q ∈ Bad, (((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ) / (M : ℝ) ^ K)) * (M : ℝ) ^ K
        = (∏ q ∈ Qg, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))) * ((univ.filter (avoidC (K := K) (M := M) old t)).card : ℝ)
          - ∑ q ∈ Qg, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
              ∑ p ∈ (old ∪ Qg).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
          - ∑ q ∈ Bad, ((univ.filter (hitC (K := K) (M := M) q t)).card : ℝ) := by
      simp only [sub_mul, Finset.sum_mul, ← Finset.sum_div, mul_assoc]
      field_simp
    rw [e]
    linarith
  rw [hconvP, hconvO] at key
  rw [Finset.sum_congr rfl (fun q hq => by
      rw [Finset.sum_congr rfl (fun p hp => hconvH p (hsub1 q hq p hp))])] at key
  rw [Finset.sum_congr rfl (fun q hq => hconvH q (hBadP hq))] at key
  linarith

end E3
