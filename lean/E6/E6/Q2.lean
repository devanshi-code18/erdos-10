import Mathlib
import E3.BCReduction

/-!
# Erdős #10, paper v23, Theorem 10.16 (`thm:barriers-q2`, "Theorem Q2"): two-prime short geometric
sums, as a deduction from Bourgain–Chang Corollary 4.5.

The input is `E3.BourgainChangCor45` (file `E3/InputBC.lean` of this repository), which carries the
source's implicit range `q^δ < t ≤ ord_q(θ)`. The paper's proof applies the corollary at length
`H`, which may exceed `ord_{qq'}(2)`; we use the proved period reduction `E3.bc_period_reduction`
(with `δ = η/3`, `C₀ = 3`), which gives the theorem with `ε = η·ε₀/2` after `η ↦ min(η, 1)`.
-/

open Finset

namespace Erdos10.Q2

/-- `e(t 2^a/q + t' 2^a/q')`. -/
noncomputable def term (q q' : ℕ) (t t' : ℤ) (a : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * 2 ^ a : ℤ) / (q : ℂ) + (t' * 2 ^ a : ℤ) / (q' : ℂ)))

/-- Eventually `c·H^a ≤ H^b / 4` for `a < b`. -/
lemma eventually_rpow_le {a b c : ℝ} (hab : a < b) :
    ∀ᶠ H : ℝ in Filter.atTop, c * H ^ a ≤ H ^ b / 4 := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop (4 * |c| + 1)
  filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with H hH hpos
  have h1 : H ^ b = H ^ a * H ^ (b - a) := by rw [← Real.rpow_add hpos]; ring_nf
  have ha : 0 < H ^ a := Real.rpow_pos_of_pos hpos a
  rw [h1]
  calc c * H ^ a ≤ |c| * H ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) ha.le
    _ ≤ H ^ a * (4 * |c| + 1) / 4 := by nlinarith [abs_nonneg c]
    _ ≤ H ^ a * H ^ (b - a) / 4 := by gcongr

lemma omega_two_primes {q q' : ℕ} (hq : q.Prime) (hq' : q'.Prime) :
    (Nat.primeFactorsList (q * q')).length = 2 := by
  rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hq'.ne_zero).length_eq, List.length_append,
    Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hq']
  rfl

/-- **Theorem 10.16 (two-prime short geometric sums), modulo Bourgain–Chang Cor. 4.5.**
Fix `A ≥ 1`. For every `η > 0` there is `ε > 0` such that for all large `H`, all primes
`q ≠ q' ≤ AH` with `ord_q(2) ≥ H^η`, `ord_{q'}(2) ≥ H^η`, and all `t ≢ 0 (mod q)`,
`t' ≢ 0 (mod q')`: `|Σ_{a<H} e(t2^a/q + t'2^a/q')| ≤ H^{1-ε}`. -/
theorem thm_barriers_q2 (hBC : E3.BourgainChangCor45) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
      ∀ q q' : ℕ, q.Prime → q'.Prime → q ≠ q' → (q : ℝ) ≤ A * H → (q' : ℝ) ≤ A * H →
      (H : ℝ) ^ η ≤ orderOf (2 : ZMod q) → (H : ℝ) ^ η ≤ orderOf (2 : ZMod q') →
      ∀ t t' : ℤ, ¬ (q : ℤ) ∣ t → ¬ (q' : ℤ) ∣ t' →
        ‖∑ a ∈ range H, term q q' t t' a‖ ≤ (H : ℝ) ^ (1 - ε) := by
  intro η hη
  set η' := min η 1 with hη'
  have hη'pos : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  obtain ⟨ε₀, hε₀, hε₀half, hred⟩ := E3.bc_period_reduction hBC (η' / 3) (by positivity) 3
  refine ⟨η' * ε₀ / 2, by positivity, ?_⟩
  set ε := η' * ε₀ / 2 with hεdef
  have hε_le : ε ≤ 1 / 4 := by
    have : η' * ε₀ ≤ 1 * (1 / 2) := mul_le_mul hη'1 hε₀half hε₀.le (by norm_num)
    linarith
  -- asymptotic choices
  have e1 := eventually_rpow_le (a := 1 - η' * ε₀) (b := 1 - ε) (c := 1) (by
    have : 0 < η' * ε₀ := by positivity
    linarith)
  have e2 := eventually_rpow_le (a := 1 - ε₀) (b := 1 - ε) (c := 1) (by
    have : η' * ε₀ ≤ ε₀ := by nlinarith
    linarith)
  have e3 := eventually_rpow_le (a := 2 / 3) (b := 1 - ε) (c := A ^ (2 / 3 : ℝ)) (by linarith)
  have e4 := eventually_rpow_le (a := 0) (b := 1 - ε) (c := 2) (by linarith)
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨max (max H₁ (A ^ 2 + 1)) 1, ?_⟩
  intro H hH q q' hq hq' hne hqA hq'A hordq hordq' t t' ht ht'
  have hH1 : (1 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
  have hHA : A ^ 2 + 1 ≤ (H : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHpos : (0 : ℝ) < H := by linarith
  obtain ⟨b1, b2, b3, b4⟩ := hH₁ H (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : orderOf (2 : ZMod 2) = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, orderOf_eq_zero_iff']
      intro n hn h; simp [zero_pow hn.ne'] at h
    rw [this] at hordq; push_cast at hordq
    exact absurd hordq (not_le.2 (Real.rpow_pos_of_pos hHpos η))
  have hq'2 : q' ≠ 2 := by
    rintro rfl
    have : orderOf (2 : ZMod 2) = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, orderOf_eq_zero_iff']
      intro n hn h; simp [zero_pow hn.ne'] at h
    rw [this] at hordq'; push_cast at hordq'
    exact absurd hordq' (not_le.2 (Real.rpow_pos_of_pos hHpos η))
  set N := q * q' with hN
  have hNpos : 0 < N := Nat.mul_pos hq.pos hq'.pos
  have hN1 : 1 < N := by
    have := hq.two_le; have := hq'.two_le; nlinarith
  haveI : NeZero N := ⟨hNpos.ne'⟩
  -- the frequency ξ = t q' + t' q
  set ξ : ℤ := t * q' + t' * q with hξ
  set ξ' : ℕ := (ξ % (N : ℤ)).toNat with hξ'
  have hξ'eq : ((ξ' : ℤ) : ZMod N) = ((ξ : ℤ) : ZMod N) := by
    rw [hξ', Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hNpos.ne'))]
    exact ZMod.intCast_mod ξ N
  have hcop : Nat.Coprime ξ' N := by
    have key : ∀ (p r : ℕ) (u : ℤ), p.Prime → r.Prime → p ≠ r → ¬ (p : ℤ) ∣ u →
        ∀ v : ℤ, ¬ (p : ℤ) ∣ u * r + v * p := by
      intro p r u hp hr hpr hu v h
      have h1 : (p : ℤ) ∣ u * r := by
        have : (p : ℤ) ∣ u * r + v * p - v * p := dvd_sub h (dvd_mul_left _ _)
        simpa using this
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h1 with h2 | h2
      · exact hu h2
      · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).1 (by exact_mod_cast h2))
    have hdvd : ∀ p : ℕ, p ∣ N → (p : ℤ) ∣ ξ' → (p : ℤ) ∣ ξ := by
      intro p hp h
      have : ((ξ : ℤ) : ZMod p) = ((ξ' : ℤ) : ZMod p) := by
        have h1 := congrArg (ZMod.castHom hp (ZMod p)) hξ'eq
        simp only [map_intCast] at h1; exact h1.symm
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
      rw [this]; exact h
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro h
      exact key q q' t hq hq' hne ht t' (hdvd q (dvd_mul_right _ _) (by exact_mod_cast h))
    · rw [Nat.coprime_comm, hq'.coprime_iff_not_dvd]
      intro h
      have := hdvd q' (dvd_mul_left _ _) (by exact_mod_cast h)
      rw [hξ, add_comm] at this
      exact key q' q t' hq' hq (Ne.symm hne) ht' t this
  -- terms as e_N(ξ' 2^a)
  have hterm : ∀ a, term q q' t t' a = E3.eN N ((ξ' * 2 ^ a : ℕ) : ℤ) := by
    intro a
    have h1 : term q q' t t' a = E3.eN N (ξ * 2 ^ a) := by
      unfold term E3.eN
      congr 1
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hq'0 : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'.ne_zero
      rw [hN, hξ]; push_cast; field_simp
    rw [h1]
    apply E3.eN_congr N hNpos.ne'
    push_cast; rw [← hξ'eq, Int.cast_natCast]
  -- index shift to the orbit sum `Σ_{s=1}^{H}`
  have hshift : ‖∑ a ∈ range H, term q q' t t' a‖ ≤ ‖E3.orbitSum N 2 ξ' H‖ + 2 := by
    simp only [hterm]
    rw [E3.orbitSum_eq_range]
    set g : ℕ → ℂ := fun a => E3.eN N ((ξ' * 2 ^ a : ℕ) : ℤ)
    have hsum : ∑ a ∈ range H, g a = ∑ s ∈ range H, g (s + 1) + g 0 - g H := by
      have h1 := Finset.sum_range_succ g H
      have h2 := Finset.sum_range_succ' g H
      linear_combination h1.symm.trans h2
    have hg : ∀ a, ‖g a‖ = 1 := fun a => E3.norm_eN _ _
    calc ‖∑ a ∈ range H, g a‖ = ‖∑ s ∈ range H, g (s + 1) + g 0 - g H‖ := by rw [hsum]
      _ ≤ ‖∑ s ∈ range H, g (s + 1)‖ + ‖g 0‖ + ‖g H‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr; exact norm_add_le _ _
      _ = _ := by rw [hg, hg]; ring
  -- apply the period reduction
  have hcop2 : Nat.Coprime 2 N := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
    · exact (Nat.coprime_primes Nat.prime_two hq').2 (Ne.symm hq'2)
  have hNle : (N : ℝ) ≤ (A * H) ^ 2 := by
    rw [hN]; push_cast; rw [sq]
    exact mul_le_mul hqA hq'A (by positivity) (by positivity)
  have hNδ : (N : ℝ) ^ (η' / 3) ≤ A ^ (2 / 3 : ℝ) * (H : ℝ) ^ (2 / 3 : ℝ) := by
    calc (N : ℝ) ^ (η' / 3) ≤ ((A * H) ^ 2 : ℝ) ^ (η' / 3) :=
          Real.rpow_le_rpow (by positivity) hNle (by positivity)
      _ = (A * H) ^ (2 * η' / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
      _ ≤ (A * H) ^ (2 / 3 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by nlinarith)
          linarith
      _ = A ^ (2 / 3 : ℝ) * (H : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow (by linarith) (by positivity)
  have hNδ' : (N : ℝ) ^ (η' / 3) < (H : ℝ) ^ η' := by
    calc (N : ℝ) ^ (η' / 3) ≤ ((A * H) ^ 2 : ℝ) ^ (η' / 3) :=
          Real.rpow_le_rpow (by positivity) hNle (by positivity)
      _ = (A ^ 2 * H) ^ (η' / 3) * (H : ℝ) ^ (η' / 3) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; ring_nf
      _ < (H * H) ^ (η' / 3) * (H : ℝ) ^ (η' / 3) := by
          apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hHpos _)
          apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
          nlinarith
      _ = (H : ℝ) ^ η' := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hHpos,
            ← Real.rpow_add hHpos]; ring_nf
  have hordη : ∀ p : ℕ, p.Prime → (p = q ∨ p = q') → (H : ℝ) ^ η' ≤ orderOf (2 : ZMod p) := by
    intro p _ hp
    have hHη : (H : ℝ) ^ η' ≤ (H : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hH1 (min_le_left _ _)
    rcases hp with rfl | rfl
    · exact hHη.trans hordq
    · exact hHη.trans hordq'
  have hpf : ∀ p ∈ N.primeFactors, (N : ℝ) ^ (η' / 3) < (orderOf ((2 : ℕ) : ZMod p) : ℝ) := by
    intro p hp
    rw [hN, Nat.primeFactors_mul hq.ne_zero hq'.ne_zero, hq.primeFactors, hq'.primeFactors] at hp
    simp only [mem_union, mem_singleton] at hp
    have hpp : p.Prime := by rcases hp with rfl | rfl <;> assumption
    have := hordη p hpp hp
    push_cast
    linarith
  have hΩ : (Nat.primeFactorsList N).length < 3 := by rw [hN, omega_two_primes hq hq']; norm_num
  have hb := hred N 2 hN1 hΩ hcop2 hpf H ξ' hcop
  -- order of 2 mod N is at least H^η'
  have hT : (H : ℝ) ^ η' ≤ (orderOf ((2 : ℕ) : ZMod N) : ℝ) := by
    have hdvd : orderOf (2 : ZMod q) ∣ orderOf (2 : ZMod N) := by
      have h := orderOf_map_dvd (ZMod.castHom (dvd_mul_right q q') (ZMod q)).toMonoidHom (2 : ZMod N)
      have h2 : (ZMod.castHom (dvd_mul_right q q') (ZMod q)).toMonoidHom (2 : ZMod N) = 2 := by
        show (ZMod.castHom (dvd_mul_right q q') (ZMod q)) (2 : ZMod N) = 2
        rw [map_ofNat]
      rwa [h2] at h
    have hTpos : 0 < orderOf (2 : ZMod N) := by
      have hu : IsUnit (2 : ZMod N) := by
        rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) by norm_cast, ZMod.isUnit_iff_coprime]; exact hcop2
      have h : orderOf ((hu.unit : (ZMod N)ˣ) : ZMod N) = orderOf hu.unit := orderOf_units
      rw [IsUnit.unit_spec] at h
      rw [h]; exact orderOf_pos _
    have := Nat.le_of_dvd hTpos hdvd
    push_cast
    calc (H : ℝ) ^ η' ≤ (H : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hH1 (min_le_left _ _)
      _ ≤ orderOf (2 : ZMod q) := hordq
      _ ≤ orderOf (2 : ZMod N) := by exact_mod_cast this
  -- combine
  have hTpow : (orderOf ((2 : ℕ) : ZMod N) : ℝ) ^ (-ε₀) ≤ (H : ℝ) ^ (-(η' * ε₀)) := by
    have hTp : 0 < (H : ℝ) ^ η' := Real.rpow_pos_of_pos hHpos _
    calc (orderOf ((2 : ℕ) : ZMod N) : ℝ) ^ (-ε₀) ≤ ((H : ℝ) ^ η') ^ (-ε₀) :=
          Real.rpow_le_rpow_of_nonpos hTp hT (by linarith)
      _ = (H : ℝ) ^ (-(η' * ε₀)) := by rw [← Real.rpow_mul hHpos.le]; ring_nf
  have hfirst : (H : ℝ) * (orderOf ((2 : ℕ) : ZMod N) : ℝ) ^ (-ε₀) ≤ (H : ℝ) ^ (1 - η' * ε₀) := by
    calc (H : ℝ) * (orderOf ((2 : ℕ) : ZMod N) : ℝ) ^ (-ε₀) ≤ (H : ℝ) * (H : ℝ) ^ (-(η' * ε₀)) :=
          mul_le_mul_of_nonneg_left hTpow hHpos.le
      _ = (H : ℝ) ^ (1 - η' * ε₀) := by
          rw [sub_eq_add_neg, Real.rpow_add hHpos, Real.rpow_one]
  have h0 : (H : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  simp only [one_mul, h0, mul_one] at b1 b2 b4
  calc ‖∑ a ∈ range H, term q q' t t' a‖ ≤ ‖E3.orbitSum N 2 ξ' H‖ + 2 := hshift
    _ ≤ (H : ℝ) * (orderOf ((2 : ℕ) : ZMod N) : ℝ) ^ (-ε₀) + (H : ℝ) ^ (1 - ε₀) +
          (N : ℝ) ^ (η' / 3) + 2 := by linarith
    _ ≤ (H : ℝ) ^ (1 - η' * ε₀) + (H : ℝ) ^ (1 - ε₀) + A ^ (2 / 3 : ℝ) * (H : ℝ) ^ (2 / 3 : ℝ) + 2 :=
          add_le_add (add_le_add (add_le_add hfirst le_rfl) hNδ) le_rfl
    _ ≤ (H : ℝ) ^ (1 - ε) := by linarith

end Erdos10.Q2
