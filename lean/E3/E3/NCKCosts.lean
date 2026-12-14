import E3.NCKMertens

/-!
# NC_K: the per-`H` estimates (each a separate lemma with explicit numeric hypotheses)
-/

namespace E3

open Finset Real

/-- Sparse middle primes cost at most `c₂ H^K/(10 l)`. -/
lemma nck_cost_Qs (K H : ℕ) (r : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (Z₁ y l c2 C3 : ℝ) (hHpos : (0 : ℝ) < H) (hyH : y ≤ H) (hZ₁2 : 2 ≤ Z₁) (hlpos : 0 < l)
    (hZ₁l : l ^ 2 / 40320 ≤ Z₁) (hc2 : 0 < c2) (hlC3 : 806400 * 2 ^ K * (1 + max C3 0) / c2 ≤ l)
    (hAt3 : ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ ord2 q → ord2 q ≤ H →
      (((box K H).filter (hit q r)).card : ℝ) ≤ (2 * H : ℝ) ^ K * (1 / q + C3 * (ord2 q : ℝ) ^ (-(3 : ℝ)))) :
    ∑ q ∈ P.filter (fun p => Z₁ < ord2 p ∧ (ord2 p : ℝ) < y ∧ ¬ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)),
      (((box K H).filter (hit q r)).card : ℝ) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
  set Qs := P.filter (fun p => Z₁ < ord2 p ∧ (ord2 p : ℝ) < y ∧ ¬ (p : ℝ) < (ord2 p : ℝ) ^ (3 : ℝ)) with hQs
  have hm2 : 2 ≤ ⌊Z₁⌋₊ + 1 := by
    have : 1 ≤ ⌊Z₁⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h1 := cost_sparse K H r C3 Qs P (filter_subset _ _) hP (⌊Z₁⌋₊ + 1) hm2
    (fun q hq => by
      rw [hQs, mem_filter] at hq
      refine ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by linarith)).2 hq.2.1), ?_⟩
      have := not_lt.1 hq.2.2.2
      rwa [show ((ord2 q : ℝ) ^ (3 : ℝ)) = (ord2 q : ℝ) ^ (3 : ℕ) by norm_cast] at this)
    (fun q hq => by
      rw [hQs, mem_filter] at hq
      have hd2 : 2 ≤ ord2 q := by
        have : (2 : ℝ) < ord2 q := lt_of_le_of_lt hZ₁2 hq.2.1
        exact_mod_cast this.le
      have hdH : ord2 q ≤ H := by
        have : (ord2 q : ℝ) ≤ H := le_trans hq.2.2.1.le hyH
        exact_mod_cast this
      exact hAt3 q (hP q hq.1).1 (hP q hq.1).2 hd2 hdH)
  have hfl : (((⌊Z₁⌋₊ + 1 : ℕ) : ℝ) - 1) = ⌊Z₁⌋₊ := by push_cast; ring
  rw [hfl] at h1
  have hflZ : Z₁ / 2 ≤ (⌊Z₁⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one Z₁; linarith
  have h2 : 1 / (⌊Z₁⌋₊ : ℝ) ≤ 80640 / l ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have h3 : (2 * H : ℝ) ^ K * (1 + max C3 0) * (1 / (⌊Z₁⌋₊ : ℝ))
      ≤ (2 * H : ℝ) ^ K * (1 + max C3 0) * (80640 / l ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (2 * H : ℝ) ^ K * (1 + max C3 0) * (80640 / l ^ 2) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
    rw [mul_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 806400 * 2 ^ K * (1 + max C3 0) ≤ c2 * l := by
      have := mul_le_mul_of_nonneg_left hlC3 hc2.le
      rwa [mul_div_cancel₀ _ hc2.ne'] at this
    have hX0 : 0 ≤ (H : ℝ) ^ K * l := by positivity
    have e1 : 2 ^ K * (H : ℝ) ^ K * (1 + max C3 0) * 80640 * (10 * l)
        = (806400 * 2 ^ K * (1 + max C3 0)) * ((H : ℝ) ^ K * l) := by ring
    have e2 : c2 * (H : ℝ) ^ K * l ^ 2 = (c2 * l) * ((H : ℝ) ^ K * l) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h5 hX0
  linarith

/-- Tail primes in `(A₁H, H^4]` cost at most `2 c₂ H^K/(10 l)` (one-prime Bourgain–Chang). -/
lemma nck_cost_R1 (K H : ℕ) (r : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (A A₁ η εB y l c2 : ℝ) (hHpos : (0 : ℝ) < H) (hH1 : (1 : ℝ) ≤ H) (hH2 : (2 : ℝ) ≤ H) (hl : l = Real.log H)
    (hlpos : 0 < l) (hη : 0 < η) (hη10 : η ≤ 1 / 10) (hεB : 0 < εB) (hεB2 : εB ≤ 1 / 2)
    (hy : y = (H : ℝ) ^ η) (hKηε : 3 ≤ (K : ℝ) * (η * εB)) (hA : 1 ≤ A) (hA₁ : 1 ≤ A₁)
    (hc2 : 0 < c2) (hA₁' : 10 * A * Real.log 2 / c2 ≤ A₁) (hHm : 10 * 3 ^ K * A / c2 ≤ H)
    (hprod : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H)) (hPcard : (P.card : ℝ) ≤ A * H)
    (hbc : ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℝ) ^ (η / 5) < ord2 q →
      (((box K H).filter (hit q r)).card : ℝ)
        ≤ (H : ℝ) ^ K / q + ((H : ℝ) * (ord2 q : ℝ) ^ (-εB) + (H : ℝ) ^ (1 - εB) + (q : ℝ) ^ (η / 5)) ^ K) :
    ∑ q ∈ P.filter (fun p => y ≤ ord2 p ∧ A₁ * H < p ∧ (p : ℝ) ≤ (H : ℝ) ^ (4 : ℕ)),
      (((box K H).filter (hit q r)).card : ℝ) ≤ 2 * (c2 * (H : ℝ) ^ K / (10 * l)) := by
  set R1 := P.filter (fun p => y ≤ ord2 p ∧ A₁ * H < p ∧ (p : ℝ) ≤ (H : ℝ) ^ (4 : ℕ)) with hR1
  have hHK : (0 : ℝ) < (H : ℝ) ^ K := by positivity
  have hpowH : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (x * l) := fun x => by rw [hl]; exact rpow_eq_exp_log hHpos x
  have hper : ∀ q ∈ R1, (((box K H).filter (hit q r)).card : ℝ)
      ≤ (H : ℝ) ^ K * (1 / q) + 3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H := by
    intro q hq
    rw [hR1, mem_filter] at hq
    obtain ⟨hqP, hyq, hAq, hq4⟩ := hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (hP q hqP).1.pos
    have hq4' : (q : ℝ) ≤ (H : ℝ) ^ (4 : ℝ) := by
      rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hq4
    have hqδ : (q : ℝ) ^ (η / 5) ≤ (H : ℝ) ^ (4 * η / 5) := by
      calc (q : ℝ) ^ (η / 5) ≤ ((H : ℝ) ^ (4 : ℝ)) ^ (η / 5) := Real.rpow_le_rpow hqpos.le hq4' (by positivity)
        _ = (H : ℝ) ^ (4 * η / 5) := by rw [← Real.rpow_mul hHpos.le]; ring_nf
    have hlt : (H : ℝ) ^ (4 * η / 5) < y := by
      rw [hy, hpowH, hpowH]; apply Real.exp_lt_exp.2; nlinarith
    have hTq : (q : ℝ) ^ (η / 5) < ord2 q := lt_of_le_of_lt hqδ (lt_of_lt_of_le hlt hyq)
    have hb := hbc q (hP q hqP).1 (hP q hqP).2 hTq
    have hy0 : 0 < y := by rw [hy]; positivity
    have t1 : (H : ℝ) * (ord2 q : ℝ) ^ (-εB) ≤ (H : ℝ) ^ (1 - η * εB) := by
      have h1 : (ord2 q : ℝ) ^ (-εB) ≤ y ^ (-εB) := Real.rpow_le_rpow_of_nonpos hy0 hyq (by linarith)
      have e : (H : ℝ) * y ^ (-εB) = (H : ℝ) ^ (1 - η * εB) := by
        rw [hy, ← Real.rpow_mul hHpos.le, show (1 - η * εB) = 1 + η * -εB by ring,
          Real.rpow_add hHpos, Real.rpow_one]
      calc (H : ℝ) * (ord2 q : ℝ) ^ (-εB) ≤ (H : ℝ) * y ^ (-εB) := mul_le_mul_of_nonneg_left h1 hHpos.le
        _ = _ := e
    have t2 : (H : ℝ) ^ (1 - εB) ≤ (H : ℝ) ^ (1 - η * εB) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by nlinarith)
    have t3 : (q : ℝ) ^ (η / 5) ≤ (H : ℝ) ^ (1 - η * εB) :=
      le_trans hqδ (Real.rpow_le_rpow_of_exponent_le hH1 (by nlinarith))
    have hβ : (H : ℝ) * (ord2 q : ℝ) ^ (-εB) + (H : ℝ) ^ (1 - εB) + (q : ℝ) ^ (η / 5)
        ≤ 3 * (H : ℝ) ^ (1 - η * εB) := by linarith
    have hβK : ((H : ℝ) * (ord2 q : ℝ) ^ (-εB) + (H : ℝ) ^ (1 - εB) + (q : ℝ) ^ (η / 5)) ^ K
        ≤ 3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H := by
      calc _ ≤ (3 * (H : ℝ) ^ (1 - η * εB)) ^ K := pow_le_pow_left₀ (by positivity) hβ K
        _ = 3 ^ K * (H : ℝ) ^ ((1 - η * εB) * K) := by
            rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ _), ← Real.rpow_mul hHpos.le]
        _ ≤ 3 ^ K * (H : ℝ) ^ ((K : ℝ) - 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hH1 (by nlinarith)
        _ = 3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H := by
            rw [Real.rpow_sub hHpos, Real.rpow_natCast, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp
    rw [mul_one_div]
    exact le_trans hb (add_le_add le_rfl hβK)
  have hAH : 1 < A₁ * H := by nlinarith
  have hR1card : (R1.card : ℝ) ≤ A * Real.log 2 * H / l := by
    have hsub : R1 ⊆ P.filter (fun q : ℕ => A₁ * H < (q : ℝ)) := by
      intro q hq; rw [hR1, mem_filter] at hq; rw [mem_filter]; exact ⟨hq.1, hq.2.2.1⟩
    have h1 := card_big_primes_le P A H (A₁ * H) hAH (fun q hq => (hP q hq).1.pos) hprod
    have h2 : ((R1.card : ℕ) : ℝ) ≤ ((P.filter (fun q : ℕ => A₁ * H < (q : ℝ))).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have h3 : l ≤ Real.log (A₁ * H) := by rw [hl]; exact Real.log_le_log hHpos (by nlinarith)
    have h4 : A * Real.log 2 * H / Real.log (A₁ * H) ≤ A * Real.log 2 * H / l :=
      div_le_div_of_nonneg_left (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity) hlpos h3
    linarith
  have hsum1 : ∑ q ∈ R1, (1 / (q : ℝ)) ≤ A * Real.log 2 / (A₁ * l) := by
    have hper1 : ∀ q ∈ R1, 1 / (q : ℝ) ≤ 1 / (A₁ * H) := by
      intro q hq; rw [hR1, mem_filter] at hq
      exact one_div_le_one_div_of_le (by positivity) hq.2.2.1.le
    calc _ ≤ (A * Real.log 2 * H / l) * (1 / (A₁ * H)) := sum_le_card_mul hper1 (by positivity) hR1card
      _ = A * Real.log 2 / (A₁ * l) := by field_simp
  have hsum2 : (R1.card : ℝ) ≤ A * H :=
    le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hPcard
  have hpart1 : (H : ℝ) ^ K * (A * Real.log 2 / (A₁ * l)) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 10 * A * Real.log 2 ≤ A₁ * c2 := by
      have := mul_le_mul_of_nonneg_right hA₁' hc2.le
      rwa [div_mul_cancel₀ _ hc2.ne'] at this
    have hX : 0 ≤ (H : ℝ) ^ K * l := by positivity
    have e1 : (H : ℝ) ^ K * (A * Real.log 2) * (10 * l) = (10 * A * Real.log 2) * ((H : ℝ) ^ K * l) := by ring
    have e2 : c2 * (H : ℝ) ^ K * (A₁ * l) = (A₁ * c2) * ((H : ℝ) ^ K * l) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right h1 hX
  have hpart2 : A * H * (3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
    have h1 : 10 * 3 ^ K * A ≤ c2 * H := by rw [div_le_iff₀ hc2] at hHm; linarith
    have hHl : l ≤ H := by
      have := Real.add_one_le_exp l
      rw [hl, Real.exp_log hHpos] at this; rw [hl]; linarith
    have e : A * H * (3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H) = 3 ^ K * A * (H : ℝ) ^ K / (H : ℝ) ^ 2 := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hX : 0 ≤ (H : ℝ) ^ K := hHK.le
    have e1 : 3 ^ K * A * (H : ℝ) ^ K * (10 * l) = (10 * 3 ^ K * A) * ((H : ℝ) ^ K * l) := by ring
    have e2 : c2 * (H : ℝ) ^ K * (H : ℝ) ^ 2 = (c2 * H) * ((H : ℝ) ^ K * H) := by ring
    rw [e1, e2]
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hHl hX) (by positivity) (by positivity)
  calc ∑ q ∈ R1, (((box K H).filter (hit q r)).card : ℝ)
      ≤ ∑ q ∈ R1, ((H : ℝ) ^ K * (1 / q) + 3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H) := sum_le_sum hper
    _ = (H : ℝ) ^ K * ∑ q ∈ R1, (1 / (q : ℝ)) + R1.card * (3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) ^ K * (A * Real.log 2 / (A₁ * l)) + A * H * (3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H) := by
        have h1 := mul_le_mul_of_nonneg_left hsum1 hHK.le
        have h2 := mul_le_mul_of_nonneg_right hsum2 (show (0 : ℝ) ≤ 3 ^ K * (H : ℝ) ^ K / (H : ℝ) ^ 2 / H by positivity)
        linarith
    _ ≤ 2 * (c2 * (H : ℝ) ^ K / (10 * l)) := by linarith

/-- Tail primes above `H^4` with order in `[H^η, H)` cost at most `c₂ H^K/(10 l)` (atom lemma). -/
lemma nck_cost_R2 (K H : ℕ) (r : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (A η y l c2 CD : ℝ) (hHpos : (0 : ℝ) < H) (hH1 : (1 : ℝ) ≤ H) (hl : l = Real.log H) (hlpos : 0 < l)
    (hη : 0 < η) (hy : y = (H : ℝ) ^ η) (hy2 : 2 ≤ y) (hA : 1 ≤ A) (hc2 : 0 < c2)
    (hHm : 10 * 2 ^ K * (1 + max CD 0) * A / c2 ≤ H) (hPcard : (P.card : ℝ) ≤ A * H)
    (hAtD : ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ ord2 q → ord2 q ≤ H →
      (((box K H).filter (hit q r)).card : ℝ) ≤ (2 * H : ℝ) ^ K * (1 / q + CD * (ord2 q : ℝ) ^ (-(3 / η + 1)))) :
    ∑ q ∈ P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < H),
      (((box K H).filter (hit q r)).card : ℝ) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
  set R2 := P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ ord2 p < H) with hR2
  set CDp := max CD 0
  have hHK : (0 : ℝ) < (H : ℝ) ^ K := by positivity
  have hper : ∀ q ∈ R2, (((box K H).filter (hit q r)).card : ℝ)
      ≤ 2 ^ K * (1 + CDp) * (H : ℝ) ^ K / (H : ℝ) ^ 3 := by
    intro q hq
    rw [hR2, mem_filter] at hq
    obtain ⟨hqP, hyq, hq4, hqH⟩ := hq
    have hd2 : 2 ≤ ord2 q := by
      have : (2 : ℝ) ≤ ord2 q := le_trans hy2 hyq
      exact_mod_cast this
    have h := hAtD q (hP q hqP).1 (hP q hqP).2 hd2 hqH.le
    have hd0 : (0 : ℝ) < ord2 q := by positivity
    have t1 : 1 / (q : ℝ) ≤ 1 / (H : ℝ) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (H : ℝ) ^ 3 ≤ (H : ℝ) ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
      linarith
    have hy0 : 0 < y := by linarith
    have t2 : CD * (ord2 q : ℝ) ^ (-(3 / η + 1)) ≤ CDp * (1 / (H : ℝ) ^ 3) := by
      have h1 : (ord2 q : ℝ) ^ (-(3 / η + 1)) ≤ y ^ (-(3 / η + 1)) :=
        Real.rpow_le_rpow_of_nonpos hy0 hyq (by have : 0 < 3 / η := (by positivity); linarith)
      have h2 : y ^ (-(3 / η + 1)) ≤ 1 / (H : ℝ) ^ 3 := by
        rw [hy, ← Real.rpow_mul hHpos.le]
        have : η * -(3 / η + 1) ≤ -3 := by
          rw [mul_neg, mul_add, mul_div_cancel₀ _ hη.ne']; linarith
        calc (H : ℝ) ^ (η * -(3 / η + 1)) ≤ (H : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 this
          _ = 1 / (H : ℝ) ^ 3 := by
              rw [Real.rpow_neg hHpos.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                one_div]
      calc CD * (ord2 q : ℝ) ^ (-(3 / η + 1)) ≤ CDp * (ord2 q : ℝ) ^ (-(3 / η + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ CDp * (1 / (H : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (h1.trans h2) (le_max_right _ _)
    calc _ ≤ (2 * H : ℝ) ^ K * (1 / q + CD * (ord2 q : ℝ) ^ (-(3 / η + 1))) := h
      _ ≤ (2 * H : ℝ) ^ K * (1 / (H : ℝ) ^ 3 + CDp * (1 / (H : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 ^ K * (1 + CDp) * (H : ℝ) ^ K / (H : ℝ) ^ 3 := by rw [mul_pow]; field_simp
  have hcard : (R2.card : ℝ) ≤ A * H := le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hPcard
  have hHl : l ≤ H := by
    have := Real.add_one_le_exp l
    rw [hl, Real.exp_log hHpos] at this; rw [hl]; linarith
  calc _ ≤ A * H * (2 ^ K * (1 + CDp) * (H : ℝ) ^ K / (H : ℝ) ^ 3) := sum_le_card_mul hper (by positivity) hcard
    _ ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
        have h1 : 10 * 2 ^ K * (1 + CDp) * A ≤ c2 * H := by rw [div_le_iff₀ hc2] at hHm; linarith
        have e : A * H * (2 ^ K * (1 + CDp) * (H : ℝ) ^ K / (H : ℝ) ^ 3)
            = 2 ^ K * (1 + CDp) * A * (H : ℝ) ^ K / (H : ℝ) ^ 2 := by field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        have hX : 0 ≤ (H : ℝ) ^ K := hHK.le
        have e1 : 2 ^ K * (1 + CDp) * A * (H : ℝ) ^ K * (10 * l) = (10 * 2 ^ K * (1 + CDp) * A) * ((H : ℝ) ^ K * l) := by ring
        have e2 : c2 * (H : ℝ) ^ K * (H : ℝ) ^ 2 = (c2 * H) * ((H : ℝ) ^ K * H) := by ring
        rw [e1, e2]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hHl hX) (by positivity) (by positivity)

/-- Tail primes above `H^4` with order `≥ H` cost at most `c₂ H^K/(10 l)` (four-term concentration). -/
lemma nck_cost_R3 (K H : ℕ) (r : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (A y l c2 cR CR : ℝ) (hHpos : (0 : ℝ) < H) (hH1 : (1 : ℝ) ≤ H) (hl : l = Real.log H) (hlpos : 0 < l)
    (hA : 1 ≤ A) (hc2 : 0 < c2) (hcR : 0 < cR) (hCR : 0 ≤ CR) (hK4 : 4 ≤ K) (hHc : 2 / cR ≤ H)
    (hlR : 80 * CR * A / c2 ≤ l) (hPcard : (P.card : ℝ) ≤ A * H)
    (hRud : ∀ (p E K : ℕ) (r : ℕ → ℕ), p.Prime → p ≠ 2 → 1 ≤ E → E ≤ ord2 p →
      2 * (E : ℝ) ^ 3 ≤ cR * (p : ℝ) ^ 2 → 4 ≤ K →
      (((box K E).filter (hit p r)).card : ℝ) ≤ CR * (E : ℝ) ^ (K - 2) * Real.sqrt E) :
    ∑ q ∈ P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ H ≤ ord2 p),
      (((box K H).filter (hit q r)).card : ℝ) ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
  set R3 := P.filter (fun p => y ≤ ord2 p ∧ (H : ℝ) ^ (4 : ℕ) < p ∧ H ≤ ord2 p) with hR3
  have hHK : (0 : ℝ) < (H : ℝ) ^ K := by positivity
  have hHnat : 1 ≤ H := by exact_mod_cast hH1
  have hper : ∀ q ∈ R3, (((box K H).filter (hit q r)).card : ℝ) ≤ CR * (H : ℝ) ^ (K - 2) * Real.sqrt H := by
    intro q hq
    rw [hR3, mem_filter] at hq
    obtain ⟨hqP, -, hq4, hqH⟩ := hq
    have hcq : 2 * (H : ℝ) ^ 3 ≤ cR * (q : ℝ) ^ 2 := by
      have h1 : (H : ℝ) ^ 8 ≤ (q : ℝ) ^ 2 := by
        have : (H : ℝ) ^ 8 = ((H : ℝ) ^ 4) ^ 2 := by ring
        rw [this]; exact pow_le_pow_left₀ (by positivity) hq4.le 2
      have h3 : 2 ≤ cR * H := by rw [div_le_iff₀ hcR] at hHc; linarith
      have h4 : (H : ℝ) ≤ (H : ℝ) ^ 5 := by
        calc (H : ℝ) = (H : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (H : ℝ) ^ 5 := pow_le_pow_right₀ hH1 (by norm_num)
      have h5 : 2 * (H : ℝ) ^ 3 ≤ cR * (H : ℝ) ^ 8 := by
        have e : (H : ℝ) ^ 8 = (H : ℝ) ^ 5 * (H : ℝ) ^ 3 := by ring
        rw [e]
        have : 0 ≤ (H : ℝ) ^ 3 := by positivity
        have : 2 ≤ cR * (H : ℝ) ^ 5 := le_trans h3 (mul_le_mul_of_nonneg_left h4 hcR.le)
        nlinarith
      have : cR * (H : ℝ) ^ 8 ≤ cR * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hcR.le
      linarith
    exact hRud q H K r (hP q hqP).1 (hP q hqP).2 hHnat hqH hcq hK4
  have hcard : (R3.card : ℝ) ≤ A * H := le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hPcard
  calc _ ≤ A * H * (CR * (H : ℝ) ^ (K - 2) * Real.sqrt H) := sum_le_card_mul hper (by positivity) hcard
    _ ≤ c2 * (H : ℝ) ^ K / (10 * l) := by
        have hsq : l ^ 2 / 8 ≤ Real.sqrt H := by
          have h1 := Real.pow_div_factorial_le_exp (l / 2) (by positivity) 2
          have h2 : Real.exp (l / 2) = Real.sqrt H := by
            rw [Real.sqrt_eq_rpow, rpow_eq_exp_log hHpos, ← hl]; ring_nf
          rw [h2] at h1
          have h3 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [h3] at h1
          nlinarith
        have hsqH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hHpos.le
        have hHK2 : (H : ℝ) ^ (K - 2) * (H : ℝ) ^ 2 = (H : ℝ) ^ K := by
          rw [← pow_add]; congr 1; omega
        have h1 : 80 * CR * A ≤ c2 * l := by
          have := mul_le_mul_of_nonneg_left hlR hc2.le
          rwa [mul_div_cancel₀ _ hc2.ne'] at this
        have hsqpos : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
        -- A H CR H^{K-2} √H = CR A H^K / √H
        have e1 : A * H * (CR * (H : ℝ) ^ (K - 2) * Real.sqrt H) = CR * A * (H : ℝ) ^ K / Real.sqrt H := by
          rw [eq_div_iff hsqpos.ne', ← hHK2]
          calc A * H * (CR * (H : ℝ) ^ (K - 2) * Real.sqrt H) * Real.sqrt H
              = A * H * CR * (H : ℝ) ^ (K - 2) * (Real.sqrt H * Real.sqrt H) := by ring
            _ = CR * A * ((H : ℝ) ^ (K - 2) * (H : ℝ) ^ 2) := by rw [hsqH]; ring
        rw [e1, div_le_div_iff₀ hsqpos (by positivity)]
        have h2 : 10 * CR * A * l ≤ c2 * (l ^ 2 / 8) := by nlinarith
        have h3 : c2 * (l ^ 2 / 8) ≤ c2 * Real.sqrt H := mul_le_mul_of_nonneg_left hsq hc2.le
        have hX : 0 ≤ (H : ℝ) ^ K := hHK.le
        have e2 : CR * A * (H : ℝ) ^ K * (10 * l) = (10 * CR * A * l) * (H : ℝ) ^ K := by ring
        have e3 : c2 * (H : ℝ) ^ K * Real.sqrt H = (c2 * Real.sqrt H) * (H : ℝ) ^ K := by ring
        rw [e2, e3]
        exact mul_le_mul_of_nonneg_right (h2.trans h3) hX

end E3
