import E3.NCKAnalytic

/-!
# NC_K: absolute removal of the sparse middle primes and of the tail primes above `A₁H`
-/

namespace E3

open Finset Real

/-- One-prime Bourgain–Chang on a progression, any fixed `δ ∈ (0,1)` (period-reduced). -/
lemma prog_sum_le_bc_delta (hBC : BourgainChangCor45) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (q H L c ξ : ℕ), q.Prime → q ≠ 2 → 0 < L → ξ ∈ Ico 1 q →
      (q : ℝ) ^ δ < orderOf ((2 ^ L : ℕ) : ZMod q) →
      ‖∑ a ∈ prog H L c, eN q (ξ * 2 ^ a : ℤ)‖
        ≤ (progLen H L c : ℝ) * (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) ^ (-ε)
          + (progLen H L c : ℝ) ^ (1 - ε) + (q : ℝ) ^ δ := by
  obtain ⟨ε, hε, hε2, hred⟩ := bc_period_reduction hBC δ hδ 2
  refine ⟨ε, hε, hε2, ?_⟩
  intro q H L c ξ hq hq2 hL hξ hT
  rw [prog_sum_eq H L c q hL ξ, geom_sum_eq_orbitSum q (2 ^ L) _ _ hq.ne_zero (coprime_two_pow hq hq2 L)]
  apply hred q (2 ^ L) hq.one_lt (by rw [primeFactorsList_length_prime hq]; norm_num)
    (coprime_two_pow hq hq2 L)
  · intro p hp
    rw [primeFactors_prime hq, Finset.mem_singleton] at hp
    subst hp; exact hT
  · refine Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_left.2 ⟨?_, coprime_two_pow hq hq2 c⟩,
      Nat.Coprime.pow_left _ (coprime_two_pow hq hq2 L)⟩
    simp only [mem_Ico] at hξ
    exact ((Nat.Prime.coprime_iff_not_dvd hq).2
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))).symm

lemma prog_one_zero (H : ℕ) : prog H 1 0 = range H := by
  unfold prog progLen; ext a; simp

lemma progLen_one_zero (H : ℕ) : progLen H 1 0 = H := by unfold progLen; simp

lemma orderOf_two_pow_one (q : ℕ) : orderOf ((2 ^ 1 : ℕ) : ZMod q) = ord2 q := by
  unfold ord2; norm_num

/-- Box atoms for one prime from Bourgain–Chang: `#hits ≤ H^K/q + (H ord^{-ε} + H^{1-ε} + q^δ)^K`. -/
lemma card_box_hit_le_bc (hBC : BourgainChangCor45) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (K H q : ℕ) (r : ℕ → ℕ), q.Prime → q ≠ 2 →
      (q : ℝ) ^ δ < ord2 q →
      (((box K H).filter (hit q r)).card : ℝ)
        ≤ (H : ℝ) ^ K / q + ((H : ℝ) * (ord2 q : ℝ) ^ (-ε) + (H : ℝ) ^ (1 - ε) + (q : ℝ) ^ δ) ^ K := by
  obtain ⟨ε, hε, hε2, hb⟩ := prog_sum_le_bc_delta hBC δ hδ
  refine ⟨ε, hε, hε2, fun K H q r hq hq2 hT => ?_⟩
  set β := (H : ℝ) * (ord2 q : ℝ) ^ (-ε) + (H : ℝ) ^ (1 - ε) + (q : ℝ) ^ δ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hone : ∀ ξ ∈ Ico 1 q, ‖∑ a ∈ range H, eN q (ξ * 2 ^ a : ℤ)‖ ≤ β := by
    intro ξ hξ
    have := hb q H 1 0 ξ hq hq2 one_pos hξ (by rw [orderOf_two_pow_one]; exact hT)
    rw [prog_one_zero, progLen_one_zero, orderOf_two_pow_one] at this
    exact this
  have h := abs_count_hits_sub_le (K := K) (fun _ => range H) q hq.ne_zero (r q) (β ^ K) (by positivity)
    (fun ξ hξ => by
      calc ∏ _i : Fin K, ‖∑ a ∈ range H, eN q (ξ * 2 ^ a : ℤ)‖ ≤ ∏ _i : Fin K, β :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hone ξ hξ)
        _ = β ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hbox : (Fintype.piFinset (fun _ : Fin K => range H)).filter
      (fun a => (∑ i, 2 ^ a i) % q = r q % q) = (box K H).filter (hit q r) := rfl
  rw [hbox] at h
  simp only [card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have := (abs_le.1 h).2
  linarith

/-- `|P| ≤ AH` from the bit budget. -/
lemma card_le_budget (P : Finset ℕ) (A H : ℝ) (hP : ∀ q ∈ P, 2 ≤ q)
    (hprod : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H)) : (P.card : ℝ) ≤ A * H := by
  have h1 : (2 : ℝ) ^ (P.card : ℝ) ≤ 2 ^ (A * H) := by
    rw [Real.rpow_natCast, ← Finset.prod_const]
    refine le_trans ?_ hprod
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun q hq => by exact_mod_cast hP q hq)
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h1

/-- Sparse middle primes: `∑ hits ≤ (2H)^K (1 + C⁺)/(m-1)` when all orders are `≥ m ≥ 2` and
`q ≥ ord_q(2)^3`, from the atom lemma at exponent 3. -/
lemma cost_sparse (K H : ℕ) (r : ℕ → ℕ) (C₃ : ℝ) (Qs P : Finset ℕ) (hQsP : Qs ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (m : ℕ) (hm : 2 ≤ m)
    (hQs : ∀ q ∈ Qs, m ≤ ord2 q ∧ ((ord2 q : ℝ)) ^ 3 ≤ q)
    (hat : ∀ q ∈ Qs, (((box K H).filter (hit q r)).card : ℝ)
      ≤ (2 * H : ℝ) ^ K * (1 / q + C₃ * (ord2 q : ℝ) ^ (-(3 : ℝ)))) :
    ∑ q ∈ Qs, (((box K H).filter (hit q r)).card : ℝ)
      ≤ (2 * H : ℝ) ^ K * (1 + max C₃ 0) * (1 / ((m : ℝ) - 1)) := by
  have hord : ∀ q ∈ Qs, (2 : ℝ) ≤ ord2 q := fun q hq => by
    have := (hQs q hq).1; exact_mod_cast (show 2 ≤ ord2 q by omega)
  have hper : ∀ q ∈ Qs, (((box K H).filter (hit q r)).card : ℝ)
      ≤ (2 * H : ℝ) ^ K * (1 + max C₃ 0) * (1 / ((ord2 q : ℝ)) ^ 3) := by
    intro q hq
    have hd := hord q hq
    have hq3 := (hQs q hq).2
    have hd3 : (0 : ℝ) < (ord2 q : ℝ) ^ 3 := by positivity
    have e1 : (ord2 q : ℝ) ^ (-(3 : ℝ)) = 1 / (ord2 q : ℝ) ^ 3 := by
      rw [Real.rpow_neg (by linarith), one_div]
      norm_cast
    have e2 : 1 / (q : ℝ) ≤ 1 / (ord2 q : ℝ) ^ 3 := one_div_le_one_div_of_le hd3 hq3
    have e3 : C₃ * (1 / (ord2 q : ℝ) ^ 3) ≤ max C₃ 0 * (1 / (ord2 q : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (2 * H : ℝ) ^ K * (1 / q + C₃ * (ord2 q : ℝ) ^ (-(3 : ℝ))) := hat q hq
      _ ≤ (2 * H : ℝ) ^ K * ((1 + max C₃ 0) * (1 / (ord2 q : ℝ) ^ 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [e1]; nlinarith
      _ = _ := by ring
  have hsum : ∑ q ∈ Qs, 1 / ((ord2 q : ℝ)) ^ 3 ≤ 1 / ((m : ℝ) - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => ord2 q) (t := Qs.image ord2)
      (fun q hq => Finset.mem_image_of_mem _ hq)]
    calc ∑ d ∈ Qs.image ord2, ∑ q ∈ Qs.filter (fun q => ord2 q = d), 1 / ((ord2 q : ℝ)) ^ 3
        = ∑ d ∈ Qs.image ord2, ((Qs.filter (fun q => ord2 q = d)).card : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2]), Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ ∑ d ∈ Qs.image ord2, (d : ℝ) * (1 / (d : ℝ) ^ 3) := by
          refine sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : (Qs.filter (fun q => ord2 q = d)).card ≤ d :=
            le_trans (Finset.card_le_card (fun q hq => by
              simp only [mem_filter] at hq ⊢; exact ⟨hQsP hq.1, hq.2⟩)) (card_ord_eq_le P hP d)
          exact_mod_cast this
      _ = ∑ d ∈ Qs.image ord2, 1 / (d : ℝ) ^ 2 := by
          refine sum_congr rfl (fun d hd => ?_)
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd
          have := hord q hq
          field_simp
      _ ≤ 1 / ((m : ℝ) - 1) := sum_inv_sq_le _ m hm (fun d hd => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd; exact (hQs q hq).1)
  calc ∑ q ∈ Qs, (((box K H).filter (hit q r)).card : ℝ)
      ≤ ∑ q ∈ Qs, (2 * H : ℝ) ^ K * (1 + max C₃ 0) * (1 / ((ord2 q : ℝ)) ^ 3) := sum_le_sum hper
    _ = (2 * H : ℝ) ^ K * (1 + max C₃ 0) * ∑ q ∈ Qs, 1 / ((ord2 q : ℝ)) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- A sum of per-prime costs over a set of at most `N` primes, each cost at most `B`. -/
lemma sum_le_card_mul {S : Finset ℕ} {f : ℕ → ℝ} {B N : ℝ} (hf : ∀ q ∈ S, f q ≤ B) (hB : 0 ≤ B)
    (hN : (S.card : ℝ) ≤ N) : ∑ q ∈ S, f q ≤ N * B := by
  calc ∑ q ∈ S, f q ≤ ∑ _q ∈ S, B := sum_le_sum hf
    _ = S.card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * B := mul_le_mul_of_nonneg_right hN hB

end E3
