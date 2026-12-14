import E3.HeadBlocks

/-!
# Theorem 10.20, lower recurrence (local deletion): one step and the iteration over good primes
-/

namespace E3

open Finset

/-- Avoidance of every test in `S`. -/
def avoidC {K M : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) (a : Cplx K M) : Prop := ∀ p ∈ S, ¬ hitC p t a

instance {K M : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) : DecidablePred (avoidC (K := K) (M := M) S t) := by
  unfold avoidC; infer_instance

/-- The large exponent primes of `ord_q 2`: `I(q) = {ℓ > Y : ℓ ∣ ord_q 2}`. -/
noncomputable def Ival (Y : ℝ) (q : ℕ) : Finset ℕ := (ord2 q).primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ))

/-- The test `p` touches the blocks `I`. -/
def Touches (I : Finset ℕ) (p : ℕ) : Prop := ∃ ℓ ∈ I, ℓ ∣ ord2 p

open Classical in
/-- **One step of local deletion.** -/
lemma lower_one_step (K₀ : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFib : ∀ K : ℕ, K₀ ≤ K → ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n]
      (q s R : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n →
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → ∀ o : Cplx K m,
        |((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
          - (n : ℝ) ^ K / q| ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2)
    (K : ℕ) (hK : K₀ ≤ K) (M : ℕ) [NeZero M] (S : Finset ℕ) (t : ℕ → ℕ)
    (hS : ∀ p ∈ S, ord2 p ∣ M) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqM : ord2 q ∣ M) (Y : ℝ)
    (hR : (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart Y (ord2 q)) :
    (1 - (1 / q + C / (q : ℝ) ^ 2)) * ((univ.filter (avoidC (K := K) (M := M) S t)).card : ℝ)
      - (1 / q + C / (q : ℝ) ^ 2) *
        ∑ p ∈ S.filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
      ≤ ((univ.filter (fun a : Cplx K M => avoidC S t a ∧ ¬ hitC q t a)).card : ℝ) := by
  have hM0 : M ≠ 0 := NeZero.ne M
  set I := Ival Y q with hI
  have hd0 : ord2 q ≠ 0 := (ord2_pos' hq hq2).ne'
  -- s, R
  have hsR : coblockOf (ord2 q) I * blockOf (ord2 q) I = ord2 q := coblock_mul_block _ hd0 I
  have hRrough : blockOf (ord2 q) I = roughPart Y (ord2 q) := by rw [hI, Ival, roughPart_eq_blockOf]
  have hs_dvd : coblockOf (ord2 q) I ∣ coblockOf M I := coblockOf_dvd _ M hM0 hqM I
  have hR_dvd : blockOf (ord2 q) I ∣ blockOf M I := blockOf_dvd _ M hM0 hqM I
  have hnot : ∀ p ∈ S, ¬ Touches I p → ord2 p ∣ coblockOf M I := by
    intro p hp hnt
    exact dvd_coblock_of_disjoint _ M hM0 (hS p hp) I (fun ℓ hℓ hdiv => hnt ⟨ℓ, hℓ, hdiv⟩)
  have hmn : coblockOf M I * blockOf M I = M := coblock_mul_block M hM0 I
  have hcop := coprime_coblock_block M I
  have hm0 := coblockOf_pos M I
  have hn0 := blockOf_pos M I
  generalize coblockOf M I = m at hs_dvd hnot hmn hcop hm0
  generalize blockOf M I = n at hR_dvd hmn hcop hn0
  subst hmn
  haveI : NeZero m := ⟨hm0.ne'⟩
  haveI : NeZero n := ⟨hn0.ne'⟩
  set β : ℝ := 1 / q + C / (q : ℝ) ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hstep := lower_step (crtEquiv K m n hcop) (avoidC S t) (avoidC (S.filter (fun p => ¬ Touches I p)) t)
    (hitC q t) (S.filter (Touches I)) (fun p => hitC p t)
    (fun a ha p hp => ha p (mem_filter.1 hp).1)
    (fun a b hab => by
      unfold avoidC
      constructor
      · intro h p hp hb
        have hp' := mem_filter.1 hp
        exact h p hp ((dependsOn_fst hcop (hitC p t) (ord2 p) (hnot p hp'.1 hp'.2)
          (hitC_dependsOn p t (ord2 p) dvd_rfl) a b hab).2 hb)
      · intro h p hp ha
        have hp' := mem_filter.1 hp
        exact h p hp ((dependsOn_fst hcop (hitC p t) (ord2 p) (hnot p hp'.1 hp'.2)
          (hitC_dependsOn p t (ord2 p) dvd_rfl) a b hab).1 ha))
    (fun a hF hE => by
      unfold avoidC at hF hE
      push_neg at hE
      obtain ⟨p, hp, hhit⟩ := hE
      by_cases ht : Touches I p
      · exact ⟨p, mem_filter.2 ⟨hp, ht⟩, hhit⟩
      · exact absurd hhit (hF p (mem_filter.2 ⟨hp, ht⟩)))
    β hβ0
    (fun o => by
      have hf := hFib K hK m n hcop q (coblockOf (ord2 q) I) (blockOf (ord2 q) I) t hq hq2 hsR.symm
        hs_dvd hR_dvd (by rw [hRrough]; exact hR) o
      have hcard : (Fintype.card (Cplx K n) : ℝ) = (n : ℝ) ^ K := by rw [card_cplx]; push_cast; ring
      rw [hcard]
      have := (abs_le.1 hf).2
      have e : β * (n : ℝ) ^ K = (n : ℝ) ^ K / q + C * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
        rw [hβ]; ring
      rw [e]; linarith)
  exact hstep

open Classical in
/-- **Iteration of the lower recurrence over the good primes.** -/
lemma lower_iter (K₀ : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFib : ∀ K : ℕ, K₀ ≤ K → ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n]
      (q s R : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n →
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → ∀ o : Cplx K m,
        |((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
          - (n : ℝ) ^ K / q| ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2)
    (K : ℕ) (hK : K₀ ≤ K) (M : ℕ) [NeZero M] (S0 Qg : Finset ℕ) (t : ℕ → ℕ) (Y : ℝ)
    (hS0 : ∀ p ∈ S0, ord2 p ∣ M)
    (hQg : ∀ q ∈ Qg, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M ∧ (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart Y (ord2 q) ∧
      1 / (q : ℝ) + C / (q : ℝ) ^ 2 ≤ 1) :
    ∀ Q ⊆ Qg,
      (∏ q ∈ Q, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))) * ((univ.filter (avoidC (K := K) (M := M) S0 t)).card : ℝ)
        - ∑ q ∈ Q, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
            ∑ p ∈ (S0 ∪ Qg).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
        ≤ ((univ.filter (avoidC (K := K) (M := M) (S0 ∪ Q) t)).card : ℝ) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro _; simp
  | insert q Q hqQ ih =>
    intro hsub
    have hQsub : Q ⊆ Qg := fun x hx => hsub (mem_insert_of_mem hx)
    have hqQg : q ∈ Qg := hsub (mem_insert_self _ _)
    obtain ⟨hq, hq2, hqM, hR, hβ1⟩ := hQg q hqQg
    have IH := ih hQsub
    have hS : ∀ p ∈ S0 ∪ Q, ord2 p ∣ M := by
      intro p hp
      rcases mem_union.1 hp with h | h
      · exact hS0 p h
      · exact (hQg p (hQsub h)).2.2.1
    have hstep := lower_one_step K₀ C hC hFib K hK M (S0 ∪ Q) t hS q hq hq2 hqM Y hR
    set β := 1 / (q : ℝ) + C / (q : ℝ) ^ 2 with hβ
    have hβ0 : 0 ≤ β := by positivity
    -- the events
    have hev : univ.filter (fun a : Cplx K M => avoidC (S0 ∪ Q) t a ∧ ¬ hitC q t a)
        = univ.filter (avoidC (K := K) (M := M) (S0 ∪ insert q Q) t) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, avoidC, mem_union, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩ p hp
        rcases hp with hp | rfl | hp
        · exact h1 p (Or.inl hp)
        · exact h2
        · exact h1 p (Or.inr hp)
      · intro h
        exact ⟨fun p hp => h p (by tauto), h q (Or.inr (Or.inl rfl))⟩
    rw [hev] at hstep
    -- enlarge the deleted set
    have hDsub : ∑ p ∈ (S0 ∪ Q).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
        ≤ ∑ p ∈ (S0 ∪ Qg).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset_filter _ (Finset.union_subset_union le_rfl hQsub)
      · intro _ _ _; positivity
    rw [Finset.prod_insert hqQ, Finset.sum_insert hqQ]
    set N0 := ((univ.filter (avoidC (K := K) (M := M) S0 t)).card : ℝ)
    set Pq := ∏ q ∈ Q, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2))
    set Err := ∑ q ∈ Q, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) *
            ∑ p ∈ (S0 ∪ Qg).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
    set Dq := ∑ p ∈ (S0 ∪ Qg).filter (Touches (Ival Y q)), ((univ.filter (hitC (K := K) (M := M) p t)).card : ℝ)
    have hErr0 : 0 ≤ Err := Finset.sum_nonneg (fun q' hq' => by
      have h1 : 0 ≤ 1 / (q' : ℝ) + C / (q' : ℝ) ^ 2 := by positivity
      exact mul_nonneg h1 (Finset.sum_nonneg (fun _ _ => by positivity)))
    have h1b : 0 ≤ 1 - β := by linarith
    have h2 := mul_le_mul_of_nonneg_left IH h1b
    have h3 := mul_le_mul_of_nonneg_left hDsub hβ0
    have h4 : (1 - β) * Err ≤ Err := by nlinarith
    nlinarith

end E3
