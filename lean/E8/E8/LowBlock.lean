import E5.Fourier
import E5.ArcsBase
import E5.Totient

/-!
# The low binary block (growing.tex, Lemma 6.4)

The high set is supplied as a finite subset of the denominator grid. Its only required
property is the grid-fraction bound from Lemma 6.3(ii). The small-denominator geometric
bound and the complete-grid mean-square bound are independent of that hypothesis.
-/

namespace E8.LowBlock

open Finset ComplexConjugate
open E5 (ee ee_add ee_int ee_mul_nat ee_eq_one_iff norm_ee)

set_option autoImplicit false

/-- The normalized Fourier transform of the uniform law on `0, 2, …, 2(H-1)`. -/
noncomputable def Q₀ (H : ℕ) (α : ℝ) : ℂ := (E5.VN H (2 * α)) / (H : ℂ)

theorem norm_Q₀_le_one (H : ℕ) (α : ℝ) : ‖Q₀ H α‖ ≤ 1 := by
  by_cases hH : H = 0
  · simp [Q₀, hH]
  · rw [Q₀, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    simpa using E5.norm_VN_le_N H (2 * α)

/-- The small-denominator bound, including the perturbation of the rational centre. -/
theorem norm_Q₀_le_of_reduced {H q a : ℕ} (hH : 0 < H) (hq : 2 < q)
    (ha : Nat.Coprime a q) {β : ℝ} (hβ : |β| ≤ 1 / (4 * (q : ℝ))) :
    ‖Q₀ H ((a : ℝ) / q + β)‖ ≤ (q : ℝ) / H := by
  have hqR : (0 : ℝ) < q := by positivity
  have hnd : ¬ (q : ℤ) ∣ (2 * (a : ℤ)) := by
    intro h
    have hd : q ∣ 2 * a := by exact_mod_cast h
    have htwo : q ∣ 2 := ha.symm.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using hd)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) htwo)
  have hrat := E5.cd_rat (2 * (a : ℤ)) q (by omega) hnd
  push_cast at hrat
  have hmove := E5.cd_sub_le (2 * (a : ℝ) / q) (2 * β)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show (2 * (a : ℝ) / q + 2 * β) = 2 * ((a : ℝ) / q + β) by ring] at hmove
  have hhalf : 1 / (2 * (q : ℝ)) ≤ E5.cd (2 * ((a : ℝ) / q + β)) := by
    linarith [show 1 / (q : ℝ) = 4 * (1 / (4 * (q : ℝ))) by field_simp,
      show 1 / (2 * (q : ℝ)) = 2 * (1 / (4 * (q : ℝ))) by field_simp; norm_num]
  have hdist : 0 < E5.cd (2 * ((a : ℝ) / q + β)) := lt_of_lt_of_le (by positivity) hhalf
  rw [Q₀, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (E5.norm_VN_le _ _ hdist).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * (q : ℝ) by positivity)
  have heq : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
  rw [heq] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

/-- Complete-grid additive-character orthogonality, at any integer frequency. -/
theorem sum_ee_grid (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ a ∈ range q, ee ((k : ℝ) * a / q) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  split_ifs with hd
  · obtain ⟨l, rfl⟩ := hd
    calc
      _ = ∑ a ∈ range q, (1 : ℂ) := by
        apply sum_congr rfl
        intro a _
        rw [show (((q : ℤ) * l : ℤ) : ℝ) * a / q = ((l * (a : ℤ) : ℤ) : ℝ) by
          push_cast; field_simp, ee_int]
      _ = q := by simp
  · have hr : ee ((k : ℝ) / q) ≠ 1 := by
      intro h
      obtain ⟨l, hl⟩ := (ee_eq_one_iff _).mp h
      apply hd
      refine ⟨l, ?_⟩
      have he : (k : ℝ) = (q : ℝ) * (l : ℝ) := by field_simp at hl; linear_combination hl
      exact_mod_cast he
    calc
      _ = ∑ a ∈ range q, ee ((k : ℝ) / q) ^ a := by
        apply sum_congr rfl
        intro a _
        rw [← ee_mul_nat]; congr 1; ring
      _ = 0 := by
        rw [geom_sum_eq hr, ← ee_mul_nat,
          show (q : ℝ) * ((k : ℝ) / q) = (k : ℝ) by field_simp, ee_int, sub_self, zero_div]

private lemma conj_ee_local (t : ℝ) : conj (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- The collision count, bounded by injecting a fiber into the quotients of `2*v` by `q`. -/
theorem gridFiber_card_le (H q u : ℕ) (hq : 0 < q) :
    ((range H).filter (fun v : ℕ => (q : ℤ) ∣ 2 * ((u : ℤ) - (v : ℤ)))).card ≤ 2 * H / q + 1 := by
  classical
  rw [← card_range (2 * H / q + 1)]
  apply card_le_card_of_injOn (fun v => 2 * v / q)
  · intro v hv
    have hvH := mem_range.mp (mem_filter.mp hv).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left _ hvH.le)))
  · intro v hv w hw heq
    have hvd := (mem_filter.mp hv).2
    have hwd := (mem_filter.mp hw).2
    have hd : (q : ℤ) ∣ 2 * ((v : ℤ) - (w : ℤ)) := by
      have he : 2 * ((v : ℤ) - (w : ℤ)) =
          2 * ((u : ℤ) - (w : ℤ)) - 2 * ((u : ℤ) - (v : ℤ)) := by ring
      rw [he]
      exact dvd_sub hwd hvd
    obtain ⟨k, hk⟩ := hd
    have hvdecomp : ((2 * v % q : ℕ) : ℤ) + (q : ℤ) * ((2 * v / q : ℕ) : ℤ) = 2 * (v : ℤ) := by
      exact_mod_cast Nat.mod_add_div (2 * v) q
    have hwdecomp : ((2 * w % q : ℕ) : ℤ) + (q : ℤ) * ((2 * w / q : ℕ) : ℤ) = 2 * (w : ℤ) := by
      exact_mod_cast Nat.mod_add_div (2 * w) q
    have hsame : ((2 * v / q : ℕ) : ℤ) = ((2 * w / q : ℕ) : ℤ) := by exact_mod_cast heq
    rw [hsame] at hvdecomp
    have hdiffN : ((2 * v % q : ℕ) : ℤ) - ((2 * w % q : ℕ) : ℤ) = 2 * ((v : ℤ) - (w : ℤ)) := by
      linarith
    have hvlt : ((2 * v % q : ℕ) : ℤ) < q := by exact_mod_cast Nat.mod_lt (2 * v) hq
    have hwlt : ((2 * w % q : ℕ) : ℤ) < q := by exact_mod_cast Nat.mod_lt (2 * w) hq
    have hv0 : 0 ≤ ((2 * v % q : ℕ) : ℤ) := by positivity
    have hw0 : 0 ≤ ((2 * w % q : ℕ) : ℤ) := by positivity
    have hqZ : (0 : ℤ) < q := by positivity
    have hk0 : k = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hmul := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hqZ.le
        linarith
      · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hqZ.le
        linarith
    rw [hk0, mul_zero] at hk
    omega

/-- Exact orthogonality identity before taking absolute values: only collisions survive. -/
theorem grid_sum_sq_identity (H q : ℕ) (hq : 0 < q) (β : ℝ) :
    ∑ a ∈ range q, ((‖E5.VN H (2 * ((a : ℝ) / q + β))‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ u ∈ range H,
        ∑ v ∈ (range H).filter (fun v : ℕ => (q : ℤ) ∣ 2 * ((u : ℤ) - (v : ℤ))),
          ee (2 * ((u : ℝ) - (v : ℝ)) * β) := by
  classical
  have hexpand (a : ℕ) :
      ((‖E5.VN H (2 * ((a : ℝ) / q + β))‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ range H, ∑ v ∈ range H,
          ee (2 * ((u : ℝ) - (v : ℝ)) * β) *
            ee (((2 * ((u : ℤ) - (v : ℤ)) : ℤ) : ℝ) * a / q) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', E5.VN, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [conj_ee_local, ← ee_add, ← ee_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_comm, mul_sum, sum_filter]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum, sum_ee_grid _ hq]
  split_ifs <;> simp [mul_comm]

/-- Complete-grid mean square `≤ H⁻¹ + 2/q`, uniformly in the translation. -/
theorem grid_mean_sq_le (H q : ℕ) (hH : 0 < H) (hq : 0 < q) (β : ℝ) :
    (∑ a ∈ range q, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ) ≤
      1 / (H : ℝ) + 2 / (q : ℝ) := by
  classical
  have hHR : (0 : ℝ) < H := by positivity
  have hqR : (0 : ℝ) < q := by positivity
  have hcount (u : ℕ) :
      ‖∑ v ∈ (range H).filter (fun v : ℕ => (q : ℤ) ∣ 2 * ((u : ℤ) - (v : ℤ))),
          ee (2 * ((u : ℝ) - (v : ℝ)) * β)‖ ≤ (2 * (H : ℝ)) / (q : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ee, sum_const, nsmul_eq_mul, mul_one]
    have hc : (((range H).filter (fun v : ℕ => (q : ℤ) ∣ 2 * ((u : ℤ) - (v : ℤ)))).card : ℝ) ≤
        ((2 * H / q : ℕ) : ℝ) + 1 := by exact_mod_cast gridFiber_card_le H q u hq
    refine hc.trans (add_le_add_left ?_ 1)
    rw [le_div_iff₀ hqR]
    exact_mod_cast Nat.div_mul_le_self (2 * H) q
  have hraw : (∑ a ∈ range q, ‖E5.VN H (2 * ((a : ℝ) / q + β))‖ ^ 2) ≤
      (q : ℝ) * ((H : ℝ) * (2 * (H : ℝ) / (q : ℝ) + 1)) := by
    have key := congrArg norm (grid_sum_sq_identity H q hq β)
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)), norm_mul, Complex.norm_natCast] at key
    rw [key]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hqR.le
    simpa only [sum_const, nsmul_eq_mul, card_range] using
      (sum_le_sum (s := range H) (fun u _ => hcount u))
  simp_rw [Q₀, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
  rw [div_le_iff₀ hqR, div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 2)]
  convert hraw using 1
  field_simp
  ring

/-- Lemma 6.4. Use the reduced-residue bound and the full-grid bound in the two
size ranges, then interpolate with the high-set grid fraction. -/
theorem lowBlock_bound {H q d : ℕ} (hH : 0 < H) (hq : 2 < q) {β τ C : ℝ}
    (hβ : |β| ≤ 1 / (4 * (q : ℝ))) (hd : 0 < d) (hC : 0 ≤ C)
    (S : Finset ℕ) (hS : S ⊆ range q) (hred : ∀ a ∈ S, Nat.Coprime a q)
    (hfraction : (S.card : ℝ) / (q : ℝ) ≤ C * (d : ℝ) ^ (-(1 - τ))) :
    (∑ a ∈ S, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ) ≤
      Real.sqrt (3 * C) * (H : ℝ) ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (-(1 - τ) / 2) := by
  have hHR : (0 : ℝ) < H := by positivity
  have hqR : (0 : ℝ) < q := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 hHR
  have hrootSq := Real.sq_sqrt hHR.le
  have hHone : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hrootone : 1 ≤ Real.sqrt (H : ℝ) := by
    simpa using Real.sqrt_le_sqrt hHone
  have hrootH : Real.sqrt (H : ℝ) ≤ H := by nlinarith
  have hcard : (S.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast (card_le_card hS).trans_eq (card_range q)
  let M : ℝ := (∑ a ∈ S, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMcard : M ≤ (S.card : ℝ) / (q : ℝ) := by
    apply div_le_div_of_nonneg_right _ hqR.le
    calc
      _ ≤ ∑ _a ∈ S, (1 : ℝ) ^ 2 := by
        exact sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_Q₀_le_one _ _) _)
      _ = _ := by simp
  have hMcoarse : M ≤ 3 / Real.sqrt (H : ℝ) := by
    by_cases hsmall : (q : ℝ) ≤ Real.sqrt (H : ℝ)
    · have hsmallSq : ((q : ℝ) / (H : ℝ)) ^ 2 ≤ 1 / (H : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 2)]
        calc
          (q : ℝ) ^ 2 ≤ (Real.sqrt (H : ℝ)) ^ 2 := pow_le_pow_left₀ hqR.le hsmall _
          _ = _ := by rw [hrootSq]; field_simp
      have hsum : (∑ a ∈ S, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) ≤ (S.card : ℝ) * (1 / (H : ℝ)) := by
        calc
          _ ≤ ∑ _a ∈ S, (1 / (H : ℝ)) := by
            apply sum_le_sum
            intro a ha
            exact (pow_le_pow_left₀ (norm_nonneg _) (norm_Q₀_le_of_reduced hH hq (hred a ha) hβ) _).trans hsmallSq
          _ = _ := by simp [nsmul_eq_mul]
      calc
        M ≤ 1 / (H : ℝ) := by
          apply (div_le_iff₀ hqR).mpr
          exact hsum.trans (by rw [mul_comm (1 / (H : ℝ))]; gcongr)
        _ ≤ 1 / Real.sqrt (H : ℝ) := one_div_le_one_div_of_le hroot hrootH
        _ ≤ _ := by gcongr; norm_num
    · have hsub : M ≤ (∑ a ∈ range q, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)) hqR.le
      calc
        M ≤ 1 / (H : ℝ) + 2 / (q : ℝ) := hsub.trans (grid_mean_sq_le H q hH (by omega) β)
        _ ≤ 1 / Real.sqrt (H : ℝ) + 2 / Real.sqrt (H : ℝ) := by
          apply add_le_add (one_div_le_one_div_of_le hroot hrootH)
          exact div_le_div_of_nonneg_left (by norm_num) hroot (le_of_not_ge hsmall)
        _ = _ := by ring
  have hproduct : M ^ 2 ≤ (3 / Real.sqrt (H : ℝ)) * (C * (d : ℝ) ^ (-(1 - τ))) := by
    rw [pow_two]
    exact mul_le_mul hMcoarse (hMcard.trans hfraction) hM0 (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hproduct
  rw [Real.sqrt_sq hM0] at hsqrt
  have heq : (3 / Real.sqrt (H : ℝ)) * (C * (d : ℝ) ^ (-(1 - τ))) =
      (3 * C) * ((H : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 - τ))) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hHR.le]
    ring
  rw [heq, Real.sqrt_mul (x := 3 * C) (by positivity),
    Real.sqrt_mul (x := (H : ℝ) ^ (-(1 / 2 : ℝ))) (by positivity),
    Real.sqrt_eq_rpow ((H : ℝ) ^ (-(1 / 2 : ℝ))),
    Real.sqrt_eq_rpow ((d : ℝ) ^ (-(1 - τ))),
    ← Real.rpow_mul hHR.le, ← Real.rpow_mul hdR.le] at hsqrt
  change (∑ a ∈ S, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ) ≤ _ at hsqrt
  rw [show (-(1 / 2) * (1 / 2) : ℝ) = -(1 / 4) by norm_num,
    show (-(1 - τ) * (1 / 2) : ℝ) = -(1 - τ) / 2 by ring, ← mul_assoc] at hsqrt
  exact hsqrt

/-- The odd part of a denominator. -/
abbrev oddPart (q : ℕ) : ℕ := ordCompl[2] q

/-- A squarefree denominator has at most one factor of two. -/
theorem le_two_mul_oddPart {n : ℕ} (hn : Squarefree n) : n ≤ 2 * oddPart n := by
  have hf := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn 2
  have hp : ordProj[2] n ≤ 2 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hf
  calc
    n = ordProj[2] n * oddPart n := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
    _ ≤ _ := Nat.mul_le_mul_right (oddPart n) hp

private lemma rpow_inv_phi : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
    (n : ℝ) / (Nat.totient n : ℝ) ≤ A * (n : ℝ) ^ (1 / 32 : ℝ) := by
  obtain ⟨c, hc, htot⟩ := Erdos10.Totient.totient_ge (1 / 32 : ℝ) (by norm_num)
  refine ⟨c⁻¹, by positivity, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by positivity
  have hphi : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [div_le_iff₀ hphi]
  calc
    (n : ℝ) = c⁻¹ * (n : ℝ) ^ (1 / 32 : ℝ) * (c * (n : ℝ) ^ (1 - 1 / 32 : ℝ)) := by
      calc
        (n : ℝ) = (n : ℝ) ^ (1 / 32 + (1 - 1 / 32) : ℝ) := by ring_nf; simp
        _ = _ := by rw [Real.rpow_add hnR]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (htot n hn) (by positivity)

/-- The nonnegative principal-conductor weight, supported on positive squarefree denominators. -/
noncomputable def principalWeight (s : ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ Squarefree n then (n : ℝ) / (Nat.totient n : ℝ) ^ 2 * (oddPart n : ℝ) ^ (-s)
  else 0

theorem principalWeight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ principalWeight s n := by
  unfold principalWeight
  split <;> positivity

/-- The principal weights in lines 111–115 are summable. -/
theorem principalWeight_summable {s : ℝ} (hs : 3 / 8 ≤ s) :
    Summable (principalWeight s) := by
  obtain ⟨A, hA, hratio⟩ := rpow_inv_phi
  apply Summable.of_nonneg_of_le (principalWeight_nonneg s) _
    (((Real.summable_nat_rpow.mpr (show (-21 / 16 : ℝ) < -1 by norm_num))).mul_left
      (A ^ 2 * (2 : ℝ) ^ s))
  intro n
  unfold principalWeight
  split_ifs with h
  · obtain ⟨hn, hsf⟩ := h
    have hnR : (0 : ℝ) < n := by positivity
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : (0 : ℝ) < oddPart n := by exact_mod_cast Nat.ordCompl_pos (p := 2) hn.ne'
    have hphi : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
    have ho : (n : ℝ) / 2 ≤ (oddPart n : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact_mod_cast le_two_mul_oddPart hsf
    have hodd : (oddPart n : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (n : ℝ) ^ (-s) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) ho (by linarith)).trans_eq ?_
      rw [Real.div_rpow hnR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have hsq : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤ A ^ 2 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      calc
        _ ≤ (A * (n : ℝ) ^ (1 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (hratio n hn) _
        _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast hnR.le]
          norm_num
    calc
      _ = ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 * ((n : ℝ) ^ (-1 : ℝ) * (oddPart n : ℝ) ^ (-s)) := by
        rw [Real.rpow_neg_one]; field_simp
      _ ≤ (A ^ 2 * (n : ℝ) ^ (1 / 16 : ℝ)) * ((n : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ s * (n : ℝ) ^ (-s))) := by
        gcongr
      _ = (A ^ 2 * (2 : ℝ) ^ s) * (n : ℝ) ^ (1 / 16 - 1 - s : ℝ) := by
        have he : (n : ℝ) ^ (1 / 16 - 1 - s : ℝ) =
            (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-s) := by
          rw [show (1 / 16 - 1 - s : ℝ) = (1 / 16 + -1) + -s by ring,
            Real.rpow_add hnR, Real.rpow_add hnR]
        rw [he]; ring
      _ ≤ _ := by
        gcongr
        linarith
  · positivity

/-- Lemma 6.4 on the actual major arcs. Lemma 6.3(ii) is required only when the
odd part exceeds one; for a power of two the fraction is at most one. -/
theorem lowBlock_majorArc {H q : ℕ} (hH : 0 < H) (hq : 2 < q) {P Y β τ C : ℝ}
    (hY : 0 < Y) (hPY : 8 * P ≤ Y) (hβ : |β| ≤ 2 * P / ((q : ℝ) * Y)) (hC : 1 ≤ C)
    (S : Finset ℕ) (hS : S ⊆ range q) (hred : ∀ a ∈ S, Nat.Coprime a q)
    (hfraction : 1 < oddPart q → (S.card : ℝ) / (q : ℝ) ≤ C * (oddPart q : ℝ) ^ (-(1 - τ))) :
    (∑ a ∈ S, ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2) / (q : ℝ) ≤
      Real.sqrt (3 * C) * (H : ℝ) ^ (-(1 / 4 : ℝ)) * (oddPart q : ℝ) ^ (-(1 - τ) / 2) := by
  have hqR : (0 : ℝ) < q := by positivity
  have hd : 0 < oddPart q := Nat.ordCompl_pos (p := 2) (by omega)
  refine lowBlock_bound hH hq ?_ hd (by linarith) S hS hred ?_
  · apply hβ.trans
    rw [div_le_div_iff₀ (mul_pos hqR hY) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hPY hqR.le]
  · by_cases h : 1 < oddPart q
    · exact hfraction h
    · have he : oddPart q = 1 := by omega
      rw [he, Nat.cast_one, Real.one_rpow, mul_one]
      refine (div_le_iff₀ hqR).2 ?_
      have hc : (S.card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (card_le_card hS).trans_eq (card_range q)
      exact hc.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hqR.le)

private theorem ratio_le_two_oddPart {r : ℕ} (hr : 0 < r) :
    (r : ℝ) / (Nat.totient r : ℝ) ≤ 2 * ((oddPart r : ℝ) / (Nat.totient (oddPart r) : ℝ)) := by
  let k := r.factorization 2
  have hcop : (2 ^ k).Coprime (oddPart r) :=
    (Nat.coprime_ordCompl Nat.prime_two hr.ne').pow_left k
  have hrprod : 2 ^ k * oddPart r = r := Nat.ordProj_mul_ordCompl_eq_self r 2
  have hphi : Nat.totient r = Nat.totient (2 ^ k) * Nat.totient (oddPart r) := by
    rw [← Nat.totient_mul hcop, hrprod]
  have hrR : ((2 : ℝ) ^ k) * (oddPart r : ℝ) = (r : ℝ) := by exact_mod_cast hrprod
  have hratio : ((2 ^ k : ℕ) : ℝ) / (Nat.totient (2 ^ k) : ℝ) ≤ 2 := by
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two k]
      norm_num [pow_succ]
  calc
    _ = (((2 ^ k : ℕ) : ℝ) / (Nat.totient (2 ^ k) : ℝ)) *
        ((oddPart r : ℝ) / (Nat.totient (oddPart r) : ℝ)) := by
      rw [hphi, ← mul_div_mul_comm]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hrR]
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Weight of the `m`-th arc family for a retained zero of conductor `r`, with
coprimality and the restriction `r*m > 2` dropped in the majorant. -/
noncomputable def zeroWeight (s : ℝ) (r m : ℕ) : ℝ :=
  ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 * (oddPart r : ℝ) ^ (-s) * principalWeight s m

theorem zeroWeight_summable {s : ℝ} (hs : 3 / 8 ≤ s) (r : ℕ) :
    Summable (zeroWeight s r) := (principalWeight_summable hs).mul_left _

/-- Identity for the squared Gauss coefficient times the denominator and odd-part
weight, in the nonvanishing case `q = r*m`, with `(r,m)=1` and `m` squarefree. -/
theorem zeroWeight_eq {s : ℝ} {r m : ℕ} (hm : Squarefree m) (hcop : r.Coprime m) :
    zeroWeight s r m = (r : ℝ) * (r * m : ℕ) / (Nat.totient (r * m) : ℝ) ^ 2 *
      (oddPart (r * m) : ℝ) ^ (-s) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hmultip : oddPart (r * m) = oddPart r * oddPart m := Nat.ordCompl_mul r m 2
  rw [zeroWeight, principalWeight, ite_eq_left ⟨hm0, hm⟩, Nat.totient_mul hcop, hmultip]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

/-- Uniform in the conductor: the whole nonnegative zero-weight series is bounded. -/
theorem zeroWeight_tsum_le_uniform {s : ℝ} (hs : 3 / 8 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, 0 < r → ∑' m, zeroWeight s r m ≤ B := by
  obtain ⟨A, hA, hratio⟩ := rpow_inv_phi
  have hsum0 : 0 ≤ ∑' m, principalWeight s m := tsum_nonneg (principalWeight_nonneg s)
  refine ⟨(2 * A) ^ 2 * ∑' m, principalWeight s m, by positivity, fun r hr => ?_⟩
  have hd : (0 : ℝ) < oddPart r := by exact_mod_cast Nat.ordCompl_pos (p := 2) hr.ne'
  have hd1 : (1 : ℝ) ≤ oddPart r := by exact_mod_cast Nat.ordCompl_pos (p := 2) hr.ne'
  have hpower : ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 ≤ (2 * A) ^ 2 * (oddPart r : ℝ) ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ (2 * (A * (oddPart r : ℝ) ^ (1 / 32 : ℝ))) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ _
        exact (ratio_le_two_oddPart hr).trans (mul_le_mul_of_nonneg_left (hratio _ (Nat.ordCompl_pos (p := 2) hr.ne')) (by norm_num))
      _ = _ := by
        rw [← mul_assoc, mul_pow, ← Real.rpow_mul_natCast hd.le]
        norm_num
  have hbound : ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 * (oddPart r : ℝ) ^ (-s) ≤ (2 * A) ^ 2 := by
    calc
      _ ≤ ((2 * A) ^ 2 * (oddPart r : ℝ) ^ (1 / 16 : ℝ)) * (oddPart r : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right hpower (by positivity)
      _ = (2 * A) ^ 2 * (oddPart r : ℝ) ^ (1 / 16 - s : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add hd]; ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith : 1 / 16 - s ≤ 0)) (sq_nonneg (2 * A))
  unfold zeroWeight
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_right hbound hsum0

/-- Finite principal-conductor sums are bounded by the convergent majorant. -/
theorem principal_conductor_sum_le {s : ℝ} (hs : 3 / 8 ≤ s)
    (F : Finset ℕ) (hF : ∀ q ∈ F, Squarefree q) :
    (∑ q ∈ F, (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-s)) ≤
      ∑' q, principalWeight s q := by
  have he (q : ℕ) (hq : q ∈ F) : principalWeight s q =
      (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-s) := by
    have h := hF q hq
    rw [principalWeight, ite_eq_left ⟨Nat.pos_of_ne_zero h.ne_zero, h⟩]
  rw [← sum_congr rfl he]
  exact (principalWeight_summable hs).sum_le_tsum F (fun q _ => principalWeight_nonneg s q)

/-- The arithmetic factor of the squared-norm estimate in lines 117–121 is
uniformly bounded for every finite family of the nonvanishing `q = r*m` arcs. -/
theorem zero_conductor_sum_le_uniform {s : ℝ} (hs : 3 / 8 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ), 0 < r → ∀ (F : Finset ℕ),
      (∀ m ∈ F, Squarefree m ∧ r.Coprime m) →
      (∑ m ∈ F, (r : ℝ) * (r * m : ℕ) / (Nat.totient (r * m) : ℝ) ^ 2 *
        (oddPart (r * m) : ℝ) ^ (-s)) ≤ B := by
  obtain ⟨B, hB, hunif⟩ := zeroWeight_tsum_le_uniform hs
  refine ⟨B, hB, fun r hr F hF => ?_⟩
  have he (m : ℕ) (hm : m ∈ F) := zeroWeight_eq (s := s) (hF m hm).1 (hF m hm).2
  rw [← sum_congr rfl he]
  refine ((zeroWeight_summable hs r).sum_le_tsum F (fun m _ => ?_)).trans (hunif r hr)
  unfold zeroWeight
  exact mul_nonneg (by positivity) (principalWeight_nonneg s m)

end E8.LowBlock
