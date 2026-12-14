import E3.MSnatMain

/-!
# `PowMass`: total reference mass of the supports
-/

namespace E3

namespace MS

open Finset Real

lemma sum_powerset_prod (Q : Finset ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ Q.powerset, ∏ q ∈ S, f q = ∏ q ∈ Q, (1 + f q) := by
  rw [show (∏ q ∈ Q, (1 + f q)) = ∏ q ∈ Q, (f q + 1) by
    exact Finset.prod_congr rfl (fun q _ => add_comm _ _), Finset.prod_add f (fun _ => (1 : ℝ)) Q]
  refine sum_congr rfl (fun S _ => ?_)
  simp

theorem powMass_proof : PowMass := by
  intro c' b η hc' hc'3 hb hη hη1
  obtain ⟨B', hB', hMU⟩ := HU.mertensUpper_proof
  have hbη : 0 < b * η := by positivity
  set Cst := 2 * Real.exp (3 / 2 * B') * (b * η) ^ (3 / 2 : ℝ) with hCst
  have hCst0 : 0 < Cst := by positivity
  set L₀ := max (max 1 (Cst ^ 2)) (2 / (b * η)) with hL₀
  refine ⟨Real.exp L₀, fun H hH Q hQ => ?_⟩
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hH
  set L := Real.log H with hL
  have hLL₀ : L₀ ≤ L := by rw [hL, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hH
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hLC : Cst ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hL2 : 2 / (b * η) ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpos : 0 < L := by linarith
  set X := (H : ℝ) ^ (b * η) with hX
  have hlogX : Real.log X = b * η * L := by rw [hX, Real.log_rpow hHpos]
  have hX3 : 3 ≤ X := by
    rw [← Real.exp_log (show 0 < X by positivity), hlogX]
    have h1 : 2 ≤ b * η * L := by rw [div_le_iff₀ hbη] at hL2; linarith
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    exact le_trans h2 (Real.exp_le_exp.2 h1)
  have hQX : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ X := by
    intro q hq
    obtain ⟨hqp, -, -, hdH, hqd⟩ := hQ q hq
    refine ⟨hqp, le_of_lt (lt_of_lt_of_le hqd ?_)⟩
    have hd0 : (0 : ℝ) ≤ ord2 q := by positivity
    calc (ord2 q : ℝ) ^ b ≤ ((H : ℝ) ^ η) ^ b := Real.rpow_le_rpow hd0 hdH.le (by linarith)
      _ = X := by rw [hX, ← Real.rpow_mul hHpos.le, mul_comm]
  have hsum := hMU X Q hX3 hQX
  rw [hlogX] at hsum
  -- termwise bound
  have hterm : ∀ S ∈ Q.powerset, pS S * (1 + S.card) ≤ 2 * ∏ q ∈ S, (3 / 2 * (1 / (q : ℝ))) := by
    intro S _
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hB := one_add_le_pow_of_two_add_nonneg (show (0 : ℝ) ≤ 2 + 1 / 2 by norm_num) S.card
    have hp0 := pS_nonneg S
    unfold pS at hp0 ⊢
    have e : (1 + (1 : ℝ) / 2) = 3 / 2 := by norm_num
    rw [e] at hB
    have h1 : (1 + (S.card : ℝ)) ≤ 2 * (3 / 2) ^ S.card := by linarith
    calc (∏ q ∈ S, (1 : ℝ) / q) * (1 + S.card) ≤ (∏ q ∈ S, (1 : ℝ) / q) * (2 * (3 / 2) ^ S.card) :=
          mul_le_mul_of_nonneg_left h1 hp0
      _ = 2 * ((3 / 2) ^ S.card * ∏ q ∈ S, (1 : ℝ) / q) := by ring
  calc ∑ S ∈ Q.powerset, pS S * (1 + S.card) ≤ ∑ S ∈ Q.powerset, 2 * ∏ q ∈ S, (3 / 2 * (1 / (q : ℝ))) :=
        sum_le_sum hterm
    _ = 2 * ∏ q ∈ Q, (1 + 3 / 2 * (1 / (q : ℝ))) := by rw [← Finset.mul_sum, sum_powerset_prod]
    _ ≤ 2 * Real.exp (3 / 2 * ∑ q ∈ Q, (1 : ℝ) / q) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q _ => by
          have := Real.add_one_le_exp (3 / 2 * (1 / (q : ℝ))); linarith)
    _ ≤ 2 * Real.exp (3 / 2 * (Real.log (b * η * L) + B')) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.2 (by linarith)
    _ = Cst * L ^ (3 / 2 : ℝ) := by
        rw [hCst, show 3 / 2 * (Real.log (b * η * L) + B') = Real.log (b * η * L) * (3 / 2) + 3 / 2 * B' by ring,
          Real.exp_add, ← Real.rpow_def_of_pos (by positivity), Real.mul_rpow hbη.le hLpos.le]
        ring
    _ ≤ L ^ 2 := by
        have h1 : Cst ≤ L ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show Cst = Real.sqrt (Cst ^ 2) by rw [Real.sqrt_sq hCst0.le]]
          exact Real.sqrt_le_sqrt hLC
        have h2 : L ^ (2 : ℝ) = L ^ (3 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hLpos]; norm_num
        rw [show (L ^ 2 : ℝ) = L ^ (2 : ℝ) by norm_cast, h2, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

end MS

end E3
