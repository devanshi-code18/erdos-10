import E3.TRSieve
import E3.MSnatRefMertens

/-!
# Theorem R: `TailSieveR`, helper lemmas
-/

namespace E3

namespace R

open Finset Real

open Classical in
/-- The primes of `P` hit by `j`. -/
noncomputable def hitSet {K : ℕ} (P : Finset ℕ) (n M : ℕ) (β j : Fin K → ℕ) : Finset ℕ :=
  P.filter (fun p => hitR p n M β j)

open Classical in
lemma hitSet_sub {K : ℕ} (P : Finset ℕ) (n M : ℕ) (β j : Fin K → ℕ) : hitSet P n M β j ⊆ P :=
  filter_subset _ _

lemma probJ_eq_sum {K : ℕ} (J : ℕ) (ev : (Fin K → ℕ) → Prop) [DecidablePred ev] :
    probJ J ev = ∑ j ∈ box K J, (if ev j then 1 / (J : ℝ) ^ K else 0) := by
  unfold probJ
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  ring

open Classical in
lemma probJ_sub {K : ℕ} (P S : Finset ℕ) (hS : S ⊆ P) (J n M : ℕ) (β : Fin K → ℕ) :
    probJ J (fun j => ∀ p ∈ S, hitR p n M β j)
      = ∑ j ∈ box K J, (if S ⊆ hitSet P n M β j then 1 / (J : ℝ) ^ K else 0) := by
  rw [probJ_eq_sum]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1
  apply propext
  constructor
  · intro h p hp; exact mem_filter.2 ⟨hS hp, h p hp⟩
  · intro h p hp; exact (mem_filter.1 (h hp)).2

open Classical in
lemma probJ_avoid {K : ℕ} (P : Finset ℕ) (J n M : ℕ) (β : Fin K → ℕ) :
    probJ J (fun j => ∀ p ∈ P, ¬ hitR p n M β j)
      = ∑ j ∈ box K J, (if hitSet P n M β j = ∅ then 1 / (J : ℝ) ^ K else 0) := by
  rw [probJ_eq_sum]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1
  apply propext
  rw [hitSet, filter_eq_empty_iff]

/-- Each conductor term is at most `Y^{1-t}`, and there are at most `2^{|S|}` of them. -/
lemma node_err_le (S : Finset ℕ) (Y t : ℝ) (hY : 1 ≤ Y) (ht : 1 ≤ t) (hS : ∀ p ∈ S, Y < p) :
    ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - t)
      ≤ 2 ^ S.card * Y ^ (1 - t) := by
  have hterm : ∀ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - t) ≤ Y ^ (1 - t) := by
    intro A hA
    have hAS := mem_powerset.1 (mem_filter.1 hA).1
    obtain ⟨a, ha⟩ := (mem_filter.1 hA).2
    have hpos : ∀ q ∈ A, 0 < q := fun q hq => by
      have := hS q (hAS hq); exact_mod_cast (show (0 : ℝ) < q by linarith)
    have h1 : (a : ℝ) ≤ ((∏ q ∈ A, q : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Finset.prod_pos hpos) (Finset.dvd_prod_of_mem _ ha)
    have h2 : Y ≤ ((∏ q ∈ A, q : ℕ) : ℝ) := le_trans (hS a (hAS ha)).le h1
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
  calc _ ≤ ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), Y ^ (1 - t) := sum_le_sum hterm
    _ = ((S.powerset.filter (fun A => A.Nonempty)).card : ℝ) * Y ^ (1 - t) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ S.card * Y ^ (1 - t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (S.powerset.filter (fun A => A.Nonempty)).card ≤ 2 ^ S.card := by
          rw [← card_powerset]; exact card_filter_le _ _
        exact_mod_cast this

lemma Ypar_ge (E : ℕ) (hE : 20 ≤ Real.log E) : Real.log E / 5 ≤ (Ypar E : ℝ) := by
  unfold Ypar
  have h1 := Nat.lt_floor_add_one (Real.log E / 4)
  linarith

lemma two_pow_smax_le (E : ℕ) (hE : 1 ≤ Real.log E) :
    (2 : ℝ) ^ smaxR E ≤ 2 * Real.log E ^ (6 : ℝ) := by
  unfold smaxR
  have hl0 : 0 < Real.log E := by linarith
  have hll : 0 ≤ Real.log (Real.log E) := Real.log_nonneg hE
  have hs : (⌈Real.exp 2 * Real.log (Real.log E)⌉₊ : ℝ) ≤ Real.exp 2 * Real.log (Real.log E) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (2 : ℝ) ^ ⌈Real.exp 2 * Real.log (Real.log E)⌉₊ ≤ (2 : ℝ) ^ (Real.exp 2 * Real.log (Real.log E) + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  have he2 : Real.exp 2 * Real.log 2 ≤ 6 := by
    have h1 : Real.exp 2 < 7.39 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have h3 := Real.log_two_lt_d9
    have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith [Real.exp_pos 2]
  have h2 : (2 : ℝ) ^ (Real.exp 2 * Real.log (Real.log E) + 1)
      = 2 * Real.log E ^ (Real.exp 2 * Real.log 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hl0]
    congr 1; ring
  rw [h2] at h1
  refine h1.trans ?_
  have : Real.log E ^ (Real.exp 2 * Real.log 2) ≤ Real.log E ^ (6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hE he2
  linarith

/-- The uniform per-node level error is `o((log E)^{-2})`. -/
lemma eta_small (K : ℕ) (δ : ℝ) (hδK : 10 ≤ δ * K) (η : ℝ) (hη : 0 < η) :
    ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
      (2 : ℝ) ^ K * (2 ^ smaxR E * (Ypar E : ℝ) ^ (1 - δ * K)) ≤ η * Real.log E ^ (-(2 : ℝ)) := by
  set C : ℝ := (2 : ℝ) ^ K * 2 * 5 ^ (9 : ℝ) with hC
  refine ⟨Real.exp (max 20 (C / η)) + 1, fun E hE => ?_⟩
  have hE0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) hE
  have hlog : max 20 (C / η) ≤ Real.log E := by
    rw [Real.le_log_iff_exp_le hE0]; linarith
  have hl20 : 20 ≤ Real.log E := le_trans (le_max_left _ _) hlog
  have hlC : C / η ≤ Real.log E := le_trans (le_max_right _ _) hlog
  have hl0 : 0 < Real.log E := by linarith
  have hY := Ypar_ge E hl20
  have hY1 : (1 : ℝ) ≤ Ypar E := by linarith
  have h2s := two_pow_smax_le E (by linarith)
  have hYp : (Ypar E : ℝ) ^ (1 - δ * K) ≤ (Real.log E / 5) ^ (-(9 : ℝ)) := by
    calc (Ypar E : ℝ) ^ (1 - δ * K) ≤ (Ypar E : ℝ) ^ (-(9 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ ≤ (Real.log E / 5) ^ (-(9 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hY (by norm_num)
  have h5 : (Real.log E / 5) ^ (-(9 : ℝ)) = 5 ^ (9 : ℝ) * Real.log E ^ (-(9 : ℝ)) := by
    rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5), div_eq_mul_inv, inv_inv]
    ring
  have hprod : (2 : ℝ) ^ K * (2 ^ smaxR E * (Ypar E : ℝ) ^ (1 - δ * K))
      ≤ (2 : ℝ) ^ K * (2 * Real.log E ^ (6 : ℝ) * (5 ^ (9 : ℝ) * Real.log E ^ (-(9 : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← h5]
    exact mul_le_mul h2s hYp (by positivity) (by positivity)
  refine hprod.trans ?_
  have e1 : (2 : ℝ) ^ K * (2 * Real.log E ^ (6 : ℝ) * (5 ^ (9 : ℝ) * Real.log E ^ (-(9 : ℝ))))
      = C * Real.log E ^ (-(3 : ℝ)) := by
    rw [hC]
    have : Real.log E ^ (6 : ℝ) * Real.log E ^ (-(9 : ℝ)) = Real.log E ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hl0]; norm_num
    rw [← this]; ring
  rw [e1]
  have e2 : Real.log E ^ (-(3 : ℝ)) = Real.log E ^ (-(2 : ℝ)) * (Real.log E)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hl0]; norm_num
  rw [e2]
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hinv : C * (Real.log E)⁻¹ ≤ η := by
    rw [← div_eq_mul_inv, div_le_iff₀ hl0]
    rw [div_le_iff₀ hη] at hlC; linarith
  have hp : 0 ≤ Real.log E ^ (-(2 : ℝ)) := by positivity
  nlinarith

end R

end E3
