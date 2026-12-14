import E6.Variance

/-!
# Theorem 8.11 (`thm:fixed-variance`), the "moreover" part: the `e`-term bound

`c_e Σ_{supp ξ = e} |φ_e(ξ)|^{2K} ≤ w(e) η_e^{2K-2} / T_e` with `η_e = max_{supp ξ = e} |φ_e(ξ)| ≤ 1`,
for odd squarefree `e` and `K ≥ 1`. Proof: Parseval `Σ_{ξ mod e} |φ_e(ξ)|² = e/T_e` and
`c_e e = ∏_{q | e} q/(q-1)² ≤ w(e)`.
-/

open Finset
open scoped Classical

namespace Erdos10.Variance

lemma norm_ee {e : ℕ} [NeZero e] (x : ZMod e) : ‖ee e x‖ = 1 := by
  rw [ee_eq_stdAddChar]; exact AddChar.norm_apply _ _

lemma isUnit_two {e : ℕ} (he : Odd e) : IsUnit (2 : ZMod e) := by
  rw [show (2 : ZMod e) = ((2 : ℕ) : ZMod e) by norm_cast, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_left).2 he

lemma ordTwo_pos {e : ℕ} (he : Odd e) : 0 < ordTwo e := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hu := isUnit_two he
  have h : orderOf ((hu.unit : (ZMod e)ˣ) : ZMod e) = orderOf hu.unit := orderOf_units
  rw [IsUnit.unit_spec] at h
  rw [ordTwo, h]; exact orderOf_pos _

lemma norm_phi_le_one {e : ℕ} (he : Odd e) (ξ : ZMod e) : ‖phi e ξ‖ ≤ 1 := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hT := ordTwo_pos he
  unfold phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have : ‖∑ j ∈ range (ordTwo e), ee e (ξ * 2 ^ j)‖ ≤ ordTwo e := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ee]
  have hT' : (0 : ℝ) < ordTwo e := by exact_mod_cast hT
  rw [inv_mul_le_iff₀ hT', mul_one]; exact this

lemma sum_ee_mul (e : ℕ) [NeZero e] (y : ZMod e) :
    ∑ ξ : ZMod e, ee e (ξ * y) = if y = 0 then (e : ℂ) else 0 := by
  simp only [ee_eq_stdAddChar]
  rw [AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar e)]
  split_ifs <;> simp [ZMod.card]

/-- **Parseval.** `Σ_{ξ mod e} |φ_e(ξ)|² = e / T_e` for odd `e`. -/
theorem parseval_phi {e : ℕ} [NeZero e] (he : Odd e) :
    ∑ ξ : ZMod e, ‖phi e ξ‖ ^ 2 = (e : ℝ) / ordTwo e := by
  have hT := ordTwo_pos he
  set T := ordTwo e
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ ξ : ZMod e, ((‖phi e ξ‖ ^ 2 : ℝ) : ℂ) =
      ((T : ℂ)⁻¹) ^ 2 * ∑ j ∈ range T, ∑ j' ∈ range T, ee e (ξ * (2 ^ j - 2 ^ j')) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [phi, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    rw [show ∀ a b c : ℂ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun a b c => by ring,
      Finset.sum_mul_sum]
    simp only [ee_mul_sub]
    rfl
  push_cast at hsq
  simp only [hsq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (univ : Finset (ZMod e))) (t := range T)]
  have hin : ∀ j ∈ range T, ∀ j' ∈ range T,
      ∑ ξ : ZMod e, ee e (ξ * (2 ^ j - 2 ^ j')) = if j = j' then (e : ℂ) else 0 := by
    intro j hj j' hj'
    rw [sum_ee_mul]
    have hinj := pow_injOn_Iio_orderOf (x := (2 : ZMod e))
    congr 1
    apply propext
    rw [sub_eq_zero]
    constructor
    · intro h
      exact hinj (by simpa [T, ordTwo] using hj) (by simpa [T, ordTwo] using hj') h
    · rintro rfl; rfl
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun j' hj' => hin j hj j' hj'))]
  simp only [Finset.sum_ite_eq, mem_range]
  rw [Finset.sum_congr rfl (fun j hj => if_pos (mem_range.1 hj)), sum_const, card_range, nsmul_eq_mul]
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- `η_e = max_{supp ξ = e} |φ_e(ξ)|` (`0` if there is no such `ξ`). -/
noncomputable def etaE (e : ℕ) : ℝ :=
  if h : ((range e).filter (fun m => Nat.Coprime m e)).Nonempty then
    ((range e).filter (fun m => Nat.Coprime m e)).sup' h (fun m => ‖phi e (m : ZMod e)‖)
  else 0

lemma etaE_le_one {e : ℕ} (he : Odd e) : etaE e ≤ 1 := by
  unfold etaE
  split_ifs with h
  · exact Finset.sup'_le _ _ (fun m _ => norm_phi_le_one he _)
  · norm_num

lemma le_etaE {e : ℕ} {m : ℕ} (hm : m ∈ (range e).filter (fun m => Nat.Coprime m e)) :
    ‖phi e (m : ZMod e)‖ ≤ etaE e := by
  unfold etaE
  rw [dif_pos ⟨m, hm⟩]
  exact Finset.le_sup' (fun m : ℕ => ‖phi e (m : ZMod e)‖) hm

lemma cc_mul_le_ww {e : ℕ} (he : Odd e) (hsq : Squarefree e) : cc e * e ≤ ww e := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have he' : (e : ℝ) = ∏ q ∈ e.primeFactors, (q : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [he', cc, ww, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro q hq
    have hq2 : 2 < q := by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have : q ≠ 2 := by
        rintro rfl; exact (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 hqd)
      have := hqp.two_le; omega
    have : (2 : ℝ) < q := by exact_mod_cast hq2
    positivity
  · intro q hq
    have hq2 : 2 < q := by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have : q ≠ 2 := by
        rintro rfl; exact (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 hqd)
      have := hqp.two_le; omega
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq2
    rw [inv_pow, ← div_eq_inv_mul]
    rw [div_le_iff₀ (by nlinarith), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- **Theorem 8.11, "moreover", first part.** For odd squarefree `e` and `K ≥ 1`, the `e`-term
`c_e Σ_{supp ξ = e} |φ_e(ξ)|^{2K}` is at most `w(e) η_e^{2K-2} / T_e`, with `η_e ≤ 1`. -/
theorem eterm_le {e : ℕ} (he : Odd e) (hsq : Squarefree e) (K : ℕ) (hK : 1 ≤ K) :
    cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) ≤
      ww e * etaE e ^ (2 * K - 2) / ordTwo e := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have hT : (0 : ℝ) < ordTwo e := by exact_mod_cast ordTwo_pos he
  have hcc : 0 ≤ cc e := by
    unfold cc; apply Finset.prod_nonneg; intro q _; positivity
  have hη0 : 0 ≤ etaE e := by
    by_cases h : ((range e).filter (fun m => Nat.Coprime m e)).Nonempty
    · obtain ⟨m, hm⟩ := h; exact (norm_nonneg _).trans (le_etaE hm)
    · unfold etaE; rw [dif_neg h]
  -- step 1: pull out η^{2K-2}
  have h1 : ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) ≤
      etaE e ^ (2 * K - 2) * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have : ‖phi e (m : ZMod e)‖ ^ (2 * K) = ‖phi e (m : ZMod e)‖ ^ (2 * K - 2) * ‖phi e (m : ZMod e)‖ ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_etaE hm) _) (sq_nonneg _)
  -- step 2: subset of all residues, Parseval
  have h2 : ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ 2 ≤ (e : ℝ) / ordTwo e := by
    rw [← parseval_phi he]
    have hinj : Set.InjOn (fun m : ℕ => (m : ZMod e)) ((range e).filter (fun m => Nat.Coprime m e) : Set ℕ) := by
      intro a ha b hb h
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    rw [← Finset.sum_image (f := fun ξ : ZMod e => ‖phi e ξ‖ ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h3 := cc_mul_le_ww he hsq
  calc cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K)
      ≤ cc e * (etaE e ^ (2 * K - 2) * ((e : ℝ) / ordTwo e)) := by
        apply mul_le_mul_of_nonneg_left _ hcc
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hη0 _))
    _ = (cc e * e) * etaE e ^ (2 * K - 2) / ordTwo e := by ring
    _ ≤ ww e * etaE e ^ (2 * K - 2) / ordTwo e := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hη0 _)

end Erdos10.Variance
