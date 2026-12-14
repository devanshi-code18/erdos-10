import E3.HUAtom

/-!
# Theorem 10.20 (3b), upper half: one step of the upper recurrence

For a good new prime `q` (with `Y`-rough part `R = roughPart Y (ord_q 2) ≥ q^{1/20}`) and the
conjunction `E` of a finite set `S` of tests:
`#(E ∖ B_q) ≤ (1 - α) #E + ∑_{p ∈ S touching I(q)} #(B_p ∩ B_q)`, `α = 1/q - C/q²`,
where `I(q)` is the set of primes `ℓ > Y` dividing `ord_q 2`, and `p` touches `I(q)` if some
`ℓ ∈ I(q)` divides `ord_p 2`. Proof: split the modulus `M = m·n` with `n` the `I(q)`-part, let
`F` be the conjunction of the tests not touching `I(q)` (measurable modulo `m`), apply the fibre
bound (`FibreHit`) on the fibres of the first block, and `upper_step` (E3/Complete.lean).
-/

namespace E3

namespace HU

open Finset

/-- `I(q)`: the primes `ℓ > Y` dividing `ord_q 2`. -/
noncomputable def bigPrimes (Y : ℝ) (q : ℕ) : Finset ℕ :=
  (ord2 q).primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ))

/-- `p` touches `I(q)`. -/
def touches (Y : ℝ) (q p : ℕ) : Prop := ∃ ℓ ∈ bigPrimes Y q, ℓ ∣ ord2 p

noncomputable instance (Y : ℝ) (q : ℕ) : DecidablePred (touches Y q) := Classical.decPred _

/-! ## Splitting the modulus -/

/-- `M = m n` with `n` the part of `M` supported on the primes of `I`. -/
lemma split_mod (M : ℕ) (hM : M ≠ 0) (I : Finset ℕ) :
    ∃ m n : ℕ, M = m * n ∧ Nat.Coprime m n ∧
      (∀ ℓ ∈ I, ∀ d : ℕ, d ∣ M → ℓ ^ d.factorization ℓ ∣ n) ∧
      (∀ r : ℕ, r.Prime → r ∣ n → r ∈ I) := by
  classical
  set n := ∏ ℓ ∈ M.primeFactors.filter (· ∈ I), ℓ ^ M.factorization ℓ
  set m := ∏ ℓ ∈ M.primeFactors.filter (· ∉ I), ℓ ^ M.factorization ℓ
  refine ⟨m, n, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hM]
    rw [← Finset.prod_filter_mul_prod_filter_not M.primeFactors (· ∉ I)]
    simp only [not_not]
    rfl
  · apply Nat.Coprime.prod_left
    intro a ha
    apply Nat.Coprime.prod_right
    intro b hb
    simp only [mem_filter, Nat.mem_primeFactors] at ha hb
    exact Nat.coprime_pow_primes _ _ ha.1.1 hb.1.1 (fun h => ha.2 (h ▸ hb.2))
  · intro ℓ hℓ d hd
    by_cases h0 : d.factorization ℓ = 0
    · rw [h0, pow_zero]; exact one_dvd _
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hM hd
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization d ▸ Finsupp.mem_support_iff.2 h0)
    have hle : d.factorization ℓ ≤ M.factorization ℓ := (Nat.factorization_le_iff_dvd hd0 hM).2 hd ℓ
    have hmem : ℓ ∈ M.primeFactors.filter (· ∈ I) := by
      simp only [mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hℓp, ?_, hM⟩, hℓ⟩
      exact (Nat.dvd_of_mem_primeFactors (Nat.support_factorization d ▸ Finsupp.mem_support_iff.2 h0)).trans hd
    exact (pow_dvd_pow ℓ hle).trans (Finset.dvd_prod_of_mem _ hmem)
  · intro r hr hrn
    obtain ⟨ℓ, hℓ, hdvd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hrn
    simp only [mem_filter, Nat.mem_primeFactors] at hℓ
    have := (Nat.prime_dvd_prime_iff_eq hr hℓ.1.1).1 (hr.dvd_of_dvd_pow hdvd)
    rw [this]; exact hℓ.2

/-- A divisor of `M = m n` with no prime factor in common with `n` divides `m`. -/
lemma dvd_left_of_coprime_primes {m n d : ℕ} (hd : d ∣ m * n)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ d → ¬ r ∣ n) : d ∣ m := by
  have : Nat.Coprime d n := Nat.coprime_of_dvd (fun r hr hrd hrn => hcop r hr hrd hrn)
  exact this.dvd_of_dvd_mul_right hd

/-- `roughPart Y d ∣ d`. -/
lemma roughPart_dvd (Y : ℝ) (d : ℕ) : roughPart Y d ∣ d := by
  unfold roughPart
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  calc ∏ ℓ ∈ d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)), ℓ ^ d.factorization ℓ
      ∣ ∏ ℓ ∈ d.primeFactors, ℓ ^ d.factorization ℓ := Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    _ = d := (Nat.prod_primeFactors_pow_factorization hd.ne').symm

/-- `roughPart Y d ∣ n` whenever every `ℓ^{v_ℓ(d)}` (`ℓ ∈ I(q)`) divides `n`. -/
lemma roughPart_dvd_of (Y : ℝ) (d n : ℕ) (h : ∀ ℓ ∈ d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)),
    ℓ ^ d.factorization ℓ ∣ n) : roughPart Y d ∣ n := by
  unfold roughPart
  have key : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → (∀ ℓ ∈ T, ℓ ^ d.factorization ℓ ∣ n) →
      ∏ ℓ ∈ T, ℓ ^ d.factorization ℓ ∣ n := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a T ha ih =>
      intro hp hdv
      rw [prod_insert ha]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.Coprime.prod_right
        intro b hb
        exact Nat.coprime_pow_primes _ _ (hp a (mem_insert_self a T)) (hp b (mem_insert_of_mem hb))
          (fun h => ha (h ▸ hb))
      · exact hdv a (mem_insert_self a T)
      · exact ih (fun ℓ hℓ => hp ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ => hdv ℓ (mem_insert_of_mem hℓ))
  exact key _ (fun ℓ hℓ => Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1) h

/-- The `Y`-smooth cofactor `d / roughPart Y d` has no prime factor `ℓ > Y`. -/
lemma smooth_no_big (Y : ℝ) (d : ℕ) (hd : d ≠ 0) (r : ℕ) (hr : r.Prime) (hrY : Y < (r : ℝ))
    (hrs : r ∣ d / roughPart Y d) : False := by
  have hR := roughPart_dvd Y d
  set R := roughPart Y d
  set s := d / R
  have hdsR : d = s * R := (Nat.div_mul_cancel hR).symm
  have hs0 : s ≠ 0 := by rintro h; rw [h, zero_mul] at hdsR; exact hd hdsR
  have hR0 : R ≠ 0 := by rintro h; rw [h, mul_zero] at hdsR; exact hd hdsR
  have hrd : r ∣ d := hrs.trans (Nat.div_dvd_of_dvd hR)
  have hmem : r ∈ d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ)) := by
    simp only [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hr, hrd, hd⟩, hrY⟩
  have h1 : r ^ d.factorization r ∣ R := Finset.dvd_prod_of_mem _ hmem
  have h2 : d.factorization r ≤ R.factorization r := (hr.pow_dvd_iff_le_factorization hR0).1 h1
  have h3 : d.factorization r = s.factorization r + R.factorization r := by
    rw [hdsR, Nat.factorization_mul hs0 hR0]; rfl
  have h4 : 1 ≤ s.factorization r := (hr.dvd_iff_one_le_factorization hs0).1 hrs
  omega

/-! ## The step -/

lemma avoidC_dependsOn {K M : ℕ} (T : Finset ℕ) (t : ℕ → ℕ) (d : ℕ) (hT : ∀ p ∈ T, ord2 p ∣ d) :
    DependsOn (avoidC (K := K) (M := M) T t) d := by
  intro a b hab
  unfold avoidC
  exact forall₂_congr (fun p hp => not_congr (hitC_dependsOn p t d (hT p hp) a b hab))

/-- **One step of the upper recurrence** (counts in the complete model modulo `M`). -/
theorem step_count (K₀ : ℕ) (C : ℝ)
    (hfib : ∀ K : ℕ, K₀ ≤ K → ∀ (m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n]
      (q s R : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → ord2 q = s * R → s ∣ m → R ∣ n →
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ R → ∀ o : Cplx K m,
        |((univ.filter (fun i : Cplx K n => hitC q t ((crtEquiv K m n h).symm (o, i)))).card : ℝ)
          - (n : ℝ) ^ K / q| ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2)
    (K : ℕ) (hK : K₀ ≤ K) (M : ℕ) [NeZero M] (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (Y : ℝ)
    (hR : (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart Y (ord2 q)) (hqM : ord2 q ∣ M)
    (S : Finset ℕ) (hS : ∀ p ∈ S, ord2 p ∣ M) (t : ℕ → ℕ)
    (hα : 0 ≤ 1 / (q : ℝ) - C / (q : ℝ) ^ 2) :
    ((univ.filter (fun a : Cplx K M => avoidC S t a ∧ ¬ hitC q t a)).card : ℝ)
      ≤ (1 - (1 / (q : ℝ) - C / (q : ℝ) ^ 2)) * ((univ.filter (avoidC (K := K) (M := M) S t)).card : ℝ)
        + ∑ p ∈ S.filter (touches Y q),
            ((univ.filter (fun a : Cplx K M => hitC p t a ∧ hitC q t a)).card : ℝ) := by
  obtain ⟨m, n, hMmn, hcop, hdivn, hprim⟩ := split_mod M (NeZero.ne M) (bigPrimes Y q)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hMmn; exact NeZero.ne M hMmn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hMmn; exact NeZero.ne M hMmn
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero n := ⟨hn0⟩
  subst hMmn
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hd0 : ord2 q ≠ 0 := (ord2_pos_of_odd (hq.odd_of_ne_two hq2)).ne'
  set R := roughPart Y (ord2 q) with hRdef
  set s := ord2 q / R with hsdef
  have hRn : R ∣ n := roughPart_dvd_of Y (ord2 q) n (fun ℓ hℓ => hdivn ℓ hℓ (ord2 q) hqM)
  have hord : ord2 q = s * R := (Nat.div_mul_cancel (roughPart_dvd Y (ord2 q))).symm
  have hsm : s ∣ m := by
    apply dvd_left_of_coprime_primes ((Nat.div_dvd_of_dvd (roughPart_dvd Y (ord2 q))).trans hqM)
    intro r hr hrs hrn
    have hrI := hprim r hr hrn
    simp only [bigPrimes, mem_filter] at hrI
    exact smooth_no_big Y (ord2 q) hd0 r hr hrI.2 hrs
  set α := 1 / (q : ℝ) - C / (q : ℝ) ^ 2
  set e := crtEquiv K m n hcop
  set E := avoidC (K := K) (M := m * n) S t
  set F := avoidC (K := K) (M := m * n) (S.filter (fun p => ¬ touches Y q p)) t
  have hEF : ∀ a, E a → F a := by
    intro a ha p hp
    exact ha p (mem_filter.1 hp).1
  have hFdep : DependsOn F m := by
    apply avoidC_dependsOn
    intro p hp
    rw [mem_filter] at hp
    apply dvd_left_of_coprime_primes (hS p hp.1)
    intro r hr hrd hrn
    exact hp.2 ⟨r, hprim r hr hrn, hrd⟩
  have hF : ∀ a b, (e a).1 = (e b).1 → (F a ↔ F b) := dependsOn_fst hcop F m (dvd_refl m) hFdep
  have hdel : ∀ a, F a → ¬ E a → ∃ p ∈ S.filter (touches Y q), hitC p t a := by
    intro a hFa hEa
    simp only [E, avoidC, not_forall, not_not] at hEa
    obtain ⟨p, hp, hhit⟩ := hEa
    by_cases htp : touches Y q p
    · exact ⟨p, mem_filter.2 ⟨hp, htp⟩, hhit⟩
    · exact absurd hhit (hFa p (mem_filter.2 ⟨hp, htp⟩))
  have hB : ∀ o : Cplx K m, α * Fintype.card (Cplx K n)
      ≤ ((univ.filter (fun i : Cplx K n => hitC q t (e.symm (o, i)))).card : ℝ) := by
    intro o
    have h := hfib K hK m n hcop q s R t hq hq2 hord hsm hRn hR o
    rw [card_cplx]
    push_cast
    have := (abs_le.1 h).1
    have e1 : α * (n : ℝ) ^ K = (n : ℝ) ^ K / q - C * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
      simp only [α]; ring
    rw [e1]; linarith
  have hstep := upper_step e E F (hitC q t) (S.filter (touches Y q)) (fun p => hitC p t)
    hEF hF hdel α hα hB
  have hsplit : ((univ.filter E).card : ℝ) = ((univ.filter (fun a => E a ∧ hitC q t a)).card : ℝ)
      + ((univ.filter (fun a => E a ∧ ¬ hitC q t a)).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := univ.filter E) (fun a => hitC q t a)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    exact_mod_cast this.symm
  linarith

end HU

end E3
