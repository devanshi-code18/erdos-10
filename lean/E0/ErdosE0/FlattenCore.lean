import ErdosE0.Flatten3

/-!
# Lemma 9.1, sparse case: the flattening inequality (Steps 1–6 combined)

`flatten_contra`: under the paper's hypotheses (with `e` in the role of `d^δ`), the assumption
`‖ν * ν‖₂ ≥ ‖ν‖₂ / e` is contradictory, provided `e ≥ 8` and `d` is large compared to a fixed power
of `e`.
-/

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- `l2sq ν ≤ 1/d` when `0 ≤ ν ≤ 1/d` and `∑ ν = 1`. -/
theorem l2sq_le_inv (ν : ZMod p → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) {d : ℝ}
    (hsup : ∀ x, ν x ≤ 1 / d) : l2sq ν ≤ 1 / d := by
  calc l2sq ν = ∑ x, ν x * ν x := by unfold l2sq; simp [sq]
    _ ≤ ∑ x, (1 / d) * ν x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hsup x) (hν0 x)
    _ = 1 / d := by rw [← Finset.mul_sum, hν1, mul_one]

set_option maxHeartbeats 2000000 in
/-- **Flattening, contradiction form** (Steps 1–6). -/
theorem flatten_contra (C : ℕ) (hC : 1 ≤ C)
    (hBSG : ∀ (U : Finset (ZMod p)) (K' : ℝ), 1 ≤ K' → U.Nonempty →
      (U.card : ℝ) ^ 3 ≤ K' * (Finset.addEnergy U U : ℝ) →
        ∃ B ⊆ U, B.Nonempty ∧ (U.card : ℝ) ≤ C * K' ^ C * B.card ∧
          ((B - B).card : ℝ) ≤ C * K' ^ C * B.card)
    (H : Subgroup (ZMod p)ˣ) (ν : ZMod p → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (hsup : ∀ x, ν x ≤ 1 / (Nat.card H : ℝ))
    (hinv : ∀ h ∈ H, ∀ x, ν ((h : ZMod p) * x) = ν x)
    (A : ℝ) (hA : 0 < A) (hL : 1 / l2sq ν ≤ (Nat.card H : ℝ) ^ A)
    (hp : (Nat.card H : ℝ) ^ (2 * A + 2) ≤ p)
    (J : ℕ) (hJ : 4 * A + 4 ≤ (2 : ℝ) ^ J)
    (e : ℝ) (he : 8 ≤ e)
    (hc2 : 2 * (C * (4 * e ^ 30) ^ C) ≤ (Nat.card H : ℝ) ^ (1 / 2 : ℝ))
    (hc3 : e ^ 4 < Nat.card H)
    (hc4 : 8 * e ^ 6 * (C * (4 * e ^ 30) ^ C) *
        (2 * (C * (4 * e ^ 30) ^ C) ^ 3) ^ (14 * 1372 ^ J) < Nat.card H)
    (hneg : l2 ν / e ≤ l2 (conv ν ν)) : False := by
  classical
  set d : ℝ := (Nat.card H : ℝ) with hd
  set Dc : ℝ := C * (4 * e ^ 30) ^ C with hDc
  have he1 : 1 ≤ e := by linarith
  have hepos : 0 < e := by linarith
  have hK' : 1 ≤ 4 * e ^ 30 := by nlinarith [one_le_pow₀ (n := 30) he1]
  have hDc1 : 1 ≤ Dc := by
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (C : ℝ) * (4 * e ^ 30) ^ C := mul_le_mul this (one_le_pow₀ hK') zero_le_one (by linarith)
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast Nat.card_pos
  have hpos := l2sq_pos ν hν0 hν1
  have hLd : d ≤ 1 / l2sq ν := by
    have := l2sq_le_inv ν hν0 hν1 hsup
    rw [le_div_iff₀ hpos]
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  -- Steps 1, 2
  have h1 := step1 ν hν0 hν1 he hneg
  obtain ⟨hE, hu, hulow, hcube⟩ := step2 ν hν0 hν1 he h1
  set U := Uset ν e
  have hUpos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hulow
  have hUne : U.Nonempty := Finset.card_pos.1 (by exact_mod_cast hUpos)
  -- BSG
  obtain ⟨B, hBU, hBne, hUB, hBB⟩ := hBSG U (4 * e ^ 30) hK' hUne hcube
  rw [← hDc] at hUB hBB
  set n : ℝ := (B.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hBne.card_pos
  -- U is H-invariant
  have hUinv : ∀ h ∈ H, ∀ x ∈ U, (h : ZMod p) * x ∈ U := by
    intro h hh x hx
    simp only [U, Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hinv h hh x]; exact hx
  -- Step 3
  obtain ⟨S, hScard, hSgood⟩ := step3 H U B hUinv hBU hBne
  have hM1 : ∀ s ∈ S, Good B s (2 * Dc ^ 3) := by
    intro s hs
    obtain ⟨-, hs2⟩ := hSgood s hs
    unfold Good
    refine hs2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc 2 * ((B - B).card : ℝ) ^ 2 * U.card ≤ 2 * (Dc * n) ^ 2 * (Dc * n) := by
          gcongr
      _ = 2 * Dc ^ 3 * n * n ^ 2 := by ring
  have hSlow : d / (2 * Dc) ≤ S.card := by
    refine le_trans ?_ hScard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc d * (2 * U.card) ≤ d * (2 * (Dc * n)) := by gcongr
      _ = d * n * (2 * Dc) := by ring
  have hdhalf : d ^ (1 / 2 : ℝ) ≤ S.card := by
    refine le_trans ?_ hSlow
    rw [le_div_iff₀ (by positivity)]
    have hsq : d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) = d := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc d ^ (1 / 2 : ℝ) * (2 * Dc) ≤ d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by gcongr
      _ = d := hsq
  have hS2 : 2 ≤ S.card := by
    have : (2 : ℝ) ≤ S.card := le_trans (le_trans (by linarith) hc2) hdhalf
    exact_mod_cast this
  -- Step 5
  have hDM : Dc ≤ 2 * Dc ^ 3 := by nlinarith [pow_le_pow_right₀ hDc1 (show 1 ≤ 3 by norm_num)]
  have hgrow := iterate_growth hBne hDc1 hBB J (2 * Dc ^ 3) hDM S hS2 hM1
  set Mfin : ℝ := (2 * Dc ^ 3) ^ (14 * 1372 ^ J)
  have hM1ge : 1 ≤ 2 * Dc ^ 3 := le_trans hDc1 hDM
  -- n² < card bound
  have hn2 : n ^ 2 ≤ e ^ 8 * d ^ (2 * A) := by
    have hnU : n ≤ U.card := by rw [hn]; exact_mod_cast Finset.card_le_card hBU
    have hUd : (U.card : ℝ) ≤ e ^ 4 * d ^ A := by
      calc (U.card : ℝ) ≤ e ^ 4 / l2sq ν := hu
        _ = e ^ 4 * (1 / l2sq ν) := by ring
        _ ≤ e ^ 4 * d ^ A := by gcongr
    calc n ^ 2 ≤ (e ^ 4 * d ^ A) ^ 2 := pow_le_pow_left₀ hnpos.le (hnU.trans hUd) 2
      _ = e ^ 8 * d ^ (2 * A) := by
          rw [mul_pow, ← Real.rpow_natCast (d ^ A), ← Real.rpow_mul (by linarith)]; ring_nf
  have hbig : e ^ 8 * d ^ (2 * A) < d ^ (2 * A + 2) := by
    rw [Real.rpow_add (by linarith), Real.rpow_two]
    have : e ^ 8 < d ^ 2 := by
      calc e ^ 8 = (e ^ 4) ^ 2 := by ring
        _ < d ^ 2 := pow_lt_pow_left₀ hc3 (by positivity) (by norm_num)
    have hdA : 0 < d ^ (2 * A) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  obtain ⟨Λ, hΛcard, hΛgood⟩ : ∃ Λ : Finset (ZMod p), n ^ 2 < Λ.card ∧ ∀ s ∈ Λ, Good B s Mfin := by
    rcases hgrow with hall | ⟨S', hS', hS'g⟩
    · refine ⟨Finset.univ, ?_, fun s _ => hall s⟩
      rw [Finset.card_univ, ZMod.card]
      exact lt_of_le_of_lt hn2 (lt_of_lt_of_le hbig hp)
    · refine ⟨S', ?_, fun s hs => (hS'g s hs).mono (pow_le_pow_right₀ hM1ge (by
        have := Nat.one_le_pow J 1372 (by norm_num); omega))⟩
      have h2J : d ^ (2 * A + 2) ≤ (S.card : ℝ) ^ (2 ^ J) := by
        calc d ^ (2 * A + 2) ≤ d ^ ((1 / 2 : ℝ) * (2 ^ J : ℕ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hd1
              push_cast; linarith
          _ = (d ^ (1 / 2 : ℝ)) ^ (2 ^ J) := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
          _ ≤ (S.card : ℝ) ^ (2 ^ J) := pow_le_pow_left₀ (by positivity) hdhalf _
      have : (S.card : ℝ) ^ (2 ^ J) ≤ S'.card := by exact_mod_cast hS'
      linarith
  -- Step 6
  have hΛcard' : B.card ^ 2 < Λ.card := by
    have : ((B.card ^ 2 : ℕ) : ℝ) < Λ.card := by push_cast; rw [← hn]; exact hΛcard
    exact_mod_cast this
  obtain ⟨s, hs, -, hslarge⟩ := exists_large_dilate B hBne Λ hΛcard'
  have hsgood := hΛgood s hs
  unfold Good at hsgood
  rw [← hn] at hslarge hsgood
  have hnle : n ≤ 2 * Mfin := by
    have h1 : n ^ 2 / 2 ≤ Mfin * n := hslarge.trans hsgood
    have h2 : n * n ≤ (2 * Mfin) * n := by
      have := h1; rw [div_le_iff₀ (by norm_num)] at this; linarith
    exact le_of_mul_le_mul_right h2 hnpos
  -- lower bound on n
  have hnlow : d / (4 * e ^ 6) / Dc ≤ n := by
    have h2 : 1 / (4 * e ^ 6 * l2sq ν) ≤ Dc * n := hulow.trans hUB
    have h3 : d / (4 * e ^ 6) ≤ 1 / (4 * e ^ 6 * l2sq ν) := by
      have : (1 / l2sq ν) / (4 * e ^ 6) = 1 / (4 * e ^ 6 * l2sq ν) := by field_simp
      rw [← this]
      exact div_le_div_of_nonneg_right hLd (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith [h3.trans h2]
  have hfin : d / (4 * e ^ 6) / Dc ≤ 2 * Mfin := hnlow.trans hnle
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hfin
  have : 8 * e ^ 6 * Dc * Mfin = 2 * Mfin * Dc * (4 * e ^ 6) := by ring
  linarith

end Erdos10.E0
