import E3.FibreHit

/-!
# Fibre hit counts for an arbitrary subgroup exponent `γ`

`fibreHitG`: on a fibre `{x ∈ [0, mn)^K : x ≡ o (mod m)}` the number of hits of `q` is
`n^K/q + O(n^K/q²)` when `2^m` has order `R ∣ n` modulo `q` with `R ≥ q^γ` (BGK).
The proofs follow `fibre_expsum_le` and `fibreHit` (exponent `1/20` there).
-/

namespace E3

namespace MSP

open Finset Real

/-- The progression sums on a fibre: `‖∑_{x ∈ prog(mn, m, c)} e_q(ξ 2^x)‖ ≤ C n q^{-ν}`. -/
lemma fibre_expsum_le' (hBGK : BGKPrime) (γ : ℝ) (hγ : 0 < γ) :
    ∃ ν C : ℝ, 0 < ν ∧ ∀ (m n q R c ξ : ℕ), 0 < m → q.Prime → q ≠ 2 → orderOf ((2 : ZMod q) ^ m) = R →
      R ∣ n → (q : ℝ) ^ γ ≤ R → c < m → ξ ∈ Ico 1 q →
      ‖∑ x ∈ prog (m * n) m c, eN q (ξ * 2 ^ x : ℤ)‖ ≤ C * n * (q : ℝ) ^ (-ν) := by
  obtain ⟨ν, C, hν, hb⟩ := bgk_orbit hBGK γ hγ
  refine ⟨ν, C, hν, fun m n q R c ξ hm hq hq2 hord hRn hR hc hξ => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hθ : Nat.Coprime (2 ^ m) q := coprime_two_pow hq hq2 m
  have hT : orderOf (((2 ^ m : ℕ) : ZMod q)) = R := by
    push_cast; exact hord
  rw [prog_sum_eq (m * n) m c q hm ξ]
  have hlen : progLen (m * n) m c = n := by
    unfold progLen
    have : m * n + m - 1 - c = m * n + (m - 1 - c) := by omega
    rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hlen]
  obtain ⟨k, rfl⟩ := hRn
  set x := ξ * 2 ^ c with hx
  have hper : ∀ j, eN q ((x * (2 ^ m) ^ (j + R) : ℕ) : ℤ) = eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ) := by
    intro j
    apply eN_congr q hq.ne_zero
    push_cast
    rw [pow_add]
    have : ((2 : ZMod q) ^ m) ^ R = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    rw [this, mul_one]
  have hsum := sum_range_periodic (g := fun j => eN q ((x * (2 ^ m) ^ j : ℕ) : ℤ)) hper k 0
  rw [add_zero, Finset.sum_range_zero, add_zero] at hsum
  rw [hsum]
  have hxq : ¬ q ∣ x := by
    rw [hx]
    intro h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · simp only [mem_Ico] at hξ; exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · have := (Nat.Prime.coprime_iff_not_dvd hq).1 ((coprime_two_pow hq hq2 c).symm)
      exact this h1
  have hbgk := hb q (2 ^ m) x hq hθ hxq (by rw [hT]; exact hR)
  rw [hT] at hbgk
  rw [norm_mul]
  have hk : ‖(k : ℂ)‖ = k := by simp
  rw [hk]
  calc (k : ℝ) * ‖∑ s ∈ range R, eN q ((x * (2 ^ m) ^ s : ℕ) : ℤ)‖
      ≤ k * (C * R * (q : ℝ) ^ (-ν)) := mul_le_mul_of_nonneg_left hbgk (by positivity)
    _ = C * ((R * k : ℕ) : ℝ) * (q : ℝ) ^ (-ν) := by push_cast; ring

theorem fibreHitG (hBGK : BGKPrime) (γ : ℝ) (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (m n q R : ℕ) (t : ℕ → ℕ) (o : Fin K → ℕ),
      0 < m → 0 < n → q.Prime → q ≠ 2 → orderOf ((2 : ZMod q) ^ m) = R → R ∣ n → (q : ℝ) ^ γ ≤ R →
      (∀ j, o j < m) →
      |(((Fintype.piFinset (fun j => prog (m * n) m (o j))).filter
          (fun x => (∑ j, 2 ^ x j) % q = t q % q)).card : ℝ) - (n : ℝ) ^ K / q|
        ≤ C * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
  obtain ⟨ν, C, hν, hexp⟩ := fibre_expsum_le' hBGK γ hγ
  set C1 := max C 1 with hC1
  set q₀ : ℝ := C1 ^ (2 / ν) with hq₀
  refine ⟨⌈4 / ν⌉₊, max 1 (q₀ ^ 2), by positivity, ?_⟩
  intro K hK m n q R t o hm hn hq hq2 hord hRn hR ho
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  have hcardS : ∀ j, ((prog (m * n) m (o j)).card : ℝ) = n := by
    intro j
    rw [card_prog _ _ _ hm]
    have hc := ho j
    unfold progLen
    have : m * n + m - 1 - (o j) = m * n + (m - 1 - (o j)) := by omega
    rw [this, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  have hprodS : (∏ j, ((prog (m * n) m (o j)).card : ℝ)) = (n : ℝ) ^ K := by
    simp_rw [hcardS]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- per-coordinate bound
  have hone : ∀ ξ ∈ Ico 1 q, ∀ j, ‖∑ x ∈ prog (m * n) m (o j), eN q (ξ * 2 ^ x : ℤ)‖
      ≤ min (n : ℝ) (C1 * n * (q : ℝ) ^ (-ν)) := by
    intro ξ hξ j
    refine le_min ?_ ?_
    · calc _ ≤ ∑ x ∈ prog (m * n) m (o j), ‖eN q (ξ * 2 ^ x : ℤ)‖ := norm_sum_le _ _
        _ = n := by simp only [norm_eN, sum_const, nsmul_eq_mul, mul_one]; exact hcardS j
    · have := hexp m n q R (o j) ξ hm hq hq2 hord hRn hR (ho j) hξ
      calc _ ≤ C * n * (q : ℝ) ^ (-ν) := this
        _ ≤ C1 * n * (q : ℝ) ^ (-ν) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (by positivity)
  set β := min (n : ℝ) (C1 * n * (q : ℝ) ^ (-ν)) with hβ
  have hβ0 : 0 ≤ β := le_min (by positivity) (by positivity)
  have hcount := abs_count_hits_sub_le (K := K) (fun j => prog (m * n) m (o j)) q hq.ne_zero (t q)
    (β ^ K) (by positivity) (fun ξ hξ => by
      calc ∏ j, ‖∑ x ∈ prog (m * n) m (o j), eN q (ξ * 2 ^ x : ℤ)‖ ≤ ∏ _j : Fin K, β :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hone ξ hξ j)
        _ = β ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [hprodS] at hcount
  refine le_trans hcount ?_
  -- β^K ≤ max 1 q₀² · n^K / q²
  have hnK : (0 : ℝ) < (n : ℝ) ^ K := by positivity
  by_cases hbig : q₀ ≤ q
  · -- C1 q^{-ν} ≤ q^{-ν/2}
    have h1 : C1 * (q : ℝ) ^ (-ν) ≤ (q : ℝ) ^ (-(ν / 2)) := by
      have hC1q : C1 ≤ (q : ℝ) ^ (ν / 2) := by
        calc C1 = (C1 ^ (2 / ν)) ^ (ν / 2) := by
              rw [← Real.rpow_mul (by positivity)]; field_simp; simp
          _ ≤ (q : ℝ) ^ (ν / 2) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
      calc C1 * (q : ℝ) ^ (-ν) ≤ (q : ℝ) ^ (ν / 2) * (q : ℝ) ^ (-ν) :=
            mul_le_mul_of_nonneg_right hC1q (by positivity)
        _ = (q : ℝ) ^ (-(ν / 2)) := by rw [← Real.rpow_add hqpos]; ring_nf
    have h2 : β ≤ n * (q : ℝ) ^ (-(ν / 2)) := by
      calc β ≤ C1 * n * (q : ℝ) ^ (-ν) := min_le_right _ _
        _ = n * (C1 * (q : ℝ) ^ (-ν)) := by ring
        _ ≤ n * (q : ℝ) ^ (-(ν / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : β ^ K ≤ (n : ℝ) ^ K * (q : ℝ) ^ (-(ν / 2) * K) := by
      calc β ^ K ≤ (n * (q : ℝ) ^ (-(ν / 2))) ^ K := pow_le_pow_left₀ hβ0 h2 K
        _ = (n : ℝ) ^ K * (q : ℝ) ^ (-(ν / 2) * K) := by
            rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hqpos.le]
    have h4 : (q : ℝ) ^ (-(ν / 2) * K) ≤ (q : ℝ) ^ (-2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have hK' : 4 / ν ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hK)
      have := mul_le_mul_of_nonneg_left hK' (show 0 ≤ ν / 2 by positivity)
      rw [show ν / 2 * (4 / ν) = 2 by field_simp; ring] at this
      linarith
    have h5 : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
      rw [Real.rpow_neg hqpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    calc β ^ K ≤ (n : ℝ) ^ K * (q : ℝ) ^ (-2 : ℝ) := le_trans h3 (mul_le_mul_of_nonneg_left h4 hnK.le)
      _ = 1 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by rw [h5]; ring
      _ ≤ max 1 (q₀ ^ 2) * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnK.le
  · push_neg at hbig
    have h1 : β ^ K ≤ (n : ℝ) ^ K := pow_le_pow_left₀ hβ0 (min_le_left _ _) K
    have h2 : (n : ℝ) ^ K ≤ q₀ ^ 2 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (q : ℝ) ^ 2 ≤ q₀ ^ 2 := pow_le_pow_left₀ hqpos.le hbig.le 2
      nlinarith
    calc β ^ K ≤ q₀ ^ 2 * (n : ℝ) ^ K / (q : ℝ) ^ 2 := h1.trans h2
      _ ≤ max 1 (q₀ ^ 2) * (n : ℝ) ^ K / (q : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnK.le

end MSP

end E3
