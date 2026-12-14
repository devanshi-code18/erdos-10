import E3.RU1Sums
import E3.RSieveN

/-!
# Theorem R, U1: the sieve sum `S_small`

For fixed `(ℓ*, g, T)` with `g > Y²` and `∏T ≤ g`, the primes `p ∈ (g⁴, g⁴Y⁴]` with
`q = g ℓ* ∏T ∣ p − 1` and `ℓ ∤ p − 1` for the primes `ℓ < ℓ*` not dividing `g` have
`∑ 1/p ≪ (log Y/log g) · sieveProd(ℓ*, g)/φ(q)`: the dimension-2 upper sieve (`sieve_N`, sifting
range `w = √g`) in each of the `J ≤ 12 log Y` dyadic blocks, with `V(w) ≤ K_V/log w` (Mertens).
-/

namespace E3.R.U1

open Finset Real

theorem S_small (hS : SieveNBound) : ∃ C1 : ℝ, 0 < C1 ∧ ∀ (Y l g : ℕ) (T : Finset ℕ), 3 ≤ Y → l.Prime → l ≤ Y →
    g ≠ 0 → 2 ∣ g → (∀ ℓ ∈ g.primeFactors, ℓ < l) → T ⊆ PR Y l → (Y : ℝ) ^ 2 < g → ∏ t ∈ T, t ≤ g →
    ∑ p ∈ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter (fun p => p.Prime ∧ g * l * ∏ t ∈ T, t ∣ p - 1 ∧
        ∀ ℓ ∈ (Lset l).filter (fun ℓ => ¬ ℓ ∣ g), ¬ ℓ ∣ p - 1), (1 : ℝ) / p
      ≤ C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) * sieveProd l g := by
  obtain ⟨Cs, hCs, hsieve⟩ := hS
  obtain ⟨Bm, Cm, hM⟩ := mertens2
  set KV := Real.exp (-Bm + |Cm| / Real.log 2 + 1) with hKV
  have hKV0 : 0 < KV := Real.exp_pos _
  refine ⟨24 * Cs * KV, by positivity, fun Y l g T hY3 hl hlY hg0 hg2 hgl hT hYg hTg => ?_⟩
  set q := g * l * ∏ t ∈ T, t with hq
  set L := (Lset l).filter (fun ℓ => ¬ ℓ ∣ g) with hL
  set w : ℝ := Real.sqrt g with hw
  set P : ℕ → Prop := fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1 with hP
  have hTp : ∀ t ∈ T, t.Prime ∧ l < t ∧ t ≤ Y := fun t ht => PR_mem.1 (hT ht)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 hg0
  have hgR : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hYw : (Y : ℝ) < w := (Real.lt_sqrt hY0).2 hYg
  have hY3' : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hw3 : 3 ≤ w := by linarith
  have hww : w * w = g := Real.mul_self_sqrt hgR.le
  have hw0 : 0 < w := by linarith
  have hwg : w ≤ g := by nlinarith
  have hTpos : 0 < ∏ t ∈ T, t := prod_pos (fun t ht => (hTp t ht).1.pos)
  have hq0 : 0 < q := by rw [hq]; exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hg0) hl.pos) hTpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2 : 2 ∣ q := by rw [hq]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hg2 _) _
  -- q ≤ g² Y
  have hqle : (q : ℝ) ≤ (g : ℝ) * g * Y := by
    have h1 : ((∏ t ∈ T, t : ℕ) : ℝ) ≤ g := by exact_mod_cast hTg
    have h2 : (l : ℝ) ≤ Y := by exact_mod_cast hlY
    rw [hq, Nat.cast_mul, Nat.cast_mul]
    have : (0 : ℝ) ≤ ((∏ t ∈ T, t : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (g : ℝ) * l * ((∏ t ∈ T, t : ℕ) : ℝ) ≤ (g : ℝ) * Y * g := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hgR.le) h1 this (by positivity)
      _ = (g : ℝ) * g * Y := by ring
  -- primes of q are ≤ Y
  have hqpf : ∀ ℓ ∈ q.primeFactors, (ℓ : ℝ) < w := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓd := Nat.dvd_of_mem_primeFactors hℓ
    have hℓY : ℓ ≤ Y := by
      rw [hq] at hℓd
      rcases (Nat.Prime.dvd_mul hℓp).1 hℓd with h | h
      · rcases (Nat.Prime.dvd_mul hℓp).1 h with h' | h'
        · have := hgl ℓ (Nat.mem_primeFactors.2 ⟨hℓp, h', hg0⟩); omega
        · have := (Nat.prime_dvd_prime_iff_eq hℓp hl).1 h'; omega
      · obtain ⟨t, ht, hdt⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 h
        have := (Nat.prime_dvd_prime_iff_eq hℓp (hTp t ht).1).1 hdt
        have := (hTp t ht).2.2; omega
    have : (ℓ : ℝ) ≤ Y := by exact_mod_cast hℓY
    linarith
  have hLprop : ∀ ℓ ∈ L, ℓ.Prime ∧ ¬ ℓ ∣ q ∧ (ℓ : ℝ) < w := by
    intro ℓ hℓ
    rw [hL, mem_filter, mem_Lset] at hℓ
    obtain ⟨⟨hℓp, hℓl⟩, hℓg⟩ := hℓ
    refine ⟨hℓp, ?_, ?_⟩
    · intro hd
      rw [hq] at hd
      rcases (Nat.Prime.dvd_mul hℓp).1 hd with h | h
      · rcases (Nat.Prime.dvd_mul hℓp).1 h with h' | h'
        · exact hℓg h'
        · have := (Nat.prime_dvd_prime_iff_eq hℓp hl).1 h'; omega
      · obtain ⟨t, ht, hdt⟩ := (Prime.dvd_finsetProd_iff hℓp.prime _).1 h
        have := (Nat.prime_dvd_prime_iff_eq hℓp (hTp t ht).1).1 hdt
        have := (hTp t ht).2.1; omega
    · have : (ℓ : ℝ) ≤ Y := by exact_mod_cast (show ℓ ≤ Y by omega)
      linarith
  -- the sieve product and the Mertens factor
  set V := ∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ) with hVdef
  have hV : V ≤ 2 * KV / Real.log g := by
    have h := mprod_le Bm Cm hM w (by linarith)
    have hlw : Real.log w = Real.log g / 2 := by
      rw [hw, Real.log_sqrt hgR.le]
    have hlg : 0 < Real.log g := Real.log_pos (by
      have : (9 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
      linarith)
    rw [hlw] at h
    calc V ≤ KV / (Real.log g / 2) := h
      _ = 2 * KV / Real.log g := by field_simp
  have hV0 : 0 ≤ V := by
    apply prod_nonneg
    intro p hp
    rw [mem_primesIco (le_refl 0)] at hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hsp0 : 0 ≤ sieveProd l g := by
    unfold sieveProd
    apply prod_nonneg
    intro ℓ hℓ
    exact sieve_factor_nonneg (mem_Lset.1 (mem_filter.1 hℓ).1).1.two_le
  have htot : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
  -- one block
  have hblock : ∀ j : ℕ, ∑ p ∈ (Finset.Ico (g ^ 4 * 2 ^ j) (g ^ 4 * 2 ^ j + g ^ 4 * 2 ^ j)).filter P, (1 : ℝ) / p
      ≤ Cs * V * sieveProd l g / q.totient := by
    intro j
    set N := g ^ 4 * 2 ^ j with hN
    have hN0 : 0 < N := by rw [hN]; positivity
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    have hg4N : (g : ℝ) ^ 4 ≤ N := by
      rw [hN]; push_cast
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith [pow_pos hgR 4]
    have hwq : w ≤ (N : ℝ) / q := by
      rw [le_div_iff₀ hqR]
      calc w * q ≤ w * ((g : ℝ) * g * Y) := mul_le_mul_of_nonneg_left hqle hw0.le
        _ ≤ w * ((g : ℝ) * g * w) := by
            apply mul_le_mul_of_nonneg_left _ hw0.le
            exact mul_le_mul_of_nonneg_left hYw.le (by positivity)
        _ = (g : ℝ) * g * g := by rw [show w * ((g : ℝ) * g * w) = (g : ℝ) * g * (w * w) by ring, hww]
        _ ≤ (g : ℝ) ^ 4 := by
            have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
            calc (g : ℝ) * g * g = (g : ℝ) ^ 3 * 1 := by ring
              _ ≤ (g : ℝ) ^ 3 * g := mul_le_mul_of_nonneg_left this (by positivity)
              _ = (g : ℝ) ^ 4 := by ring
        _ ≤ N := hg4N
    have hwN : w ≤ N := by
      have : (g : ℝ) ≤ (g : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
        have h3 : (1 : ℝ) ≤ (g : ℝ) ^ 3 := one_le_pow₀ this
        calc (g : ℝ) = (g : ℝ) * 1 := by ring
          _ ≤ (g : ℝ) * (g : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 hgR.le
          _ = (g : ℝ) ^ 4 := by ring
      linarith
    have hc := hsieve N N q L w hw3 hwq hwN hq0 hq2 hqpf hLprop
    have hsum : ∑ p ∈ (Finset.Ico N (N + N)).filter P, (1 : ℝ) / p
        ≤ (((Finset.Ico N (N + N)).filter P).card : ℝ) / N := by
      calc ∑ p ∈ (Finset.Ico N (N + N)).filter P, (1 : ℝ) / p
          ≤ ∑ p ∈ (Finset.Ico N (N + N)).filter P, (1 : ℝ) / N := by
            apply sum_le_sum; intro p hp
            have hpN := (mem_Ico.1 (mem_filter.1 hp).1).1
            exact one_div_le_one_div_of_le hNR (by exact_mod_cast hpN)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    refine hsum.trans ?_
    rw [div_le_iff₀ hNR]
    refine hc.trans (le_of_eq ?_)
    unfold sieveProd
    rw [← hL]
    first | (field_simp; ring) | field_simp
  -- assemble
  have hJ := J_le Y (by omega)
  have hlgpos : 0 < Real.log g := Real.log_pos (by
    have : (9 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
    linarith)
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have htq := totient_q (Y := Y) hl hg0 hgl hT
  rw [← hq] at htq
  calc ∑ p ∈ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter P, (1 : ℝ) / p
      ≤ ∑ j ∈ Finset.range (4 * (Nat.log 2 Y + 1)),
          ∑ p ∈ (Finset.Ico (g ^ 4 * 2 ^ j) (g ^ 4 * 2 ^ j + g ^ 4 * 2 ^ j)).filter P, (1 : ℝ) / p :=
        sum_blocks (g ^ 4) Y (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hg0)) P _ (fun p => by positivity)
    _ ≤ ∑ j ∈ Finset.range (4 * (Nat.log 2 Y + 1)), Cs * V * sieveProd l g / q.totient :=
        sum_le_sum (fun j _ => hblock j)
    _ = ((4 * (Nat.log 2 Y + 1) : ℕ) : ℝ) * (Cs * V * sieveProd l g / q.totient) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (12 * Real.log Y) * (Cs * (2 * KV / Real.log g) * sieveProd l g / q.totient) := by
        apply mul_le_mul hJ _ (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ htot.le
        apply mul_le_mul_of_nonneg_right _ hsp0
        exact mul_le_mul_of_nonneg_left hV hCs.le
    _ = 24 * Cs * KV * (Real.log Y / Real.log g) / (q.totient : ℝ) * sieveProd l g := by
        field_simp; ring
    _ = _ := by rw [htq]

end E3.R.U1
