import E7.FL2Final
import E7.FL2L2
import E7.MaskC7

/-!
# E7 / masked primes (b), part 1: the Section-8 baseline for `Λ`

`baseline_RR` (named input `PNT_AP`): for `k ≥ 1`, every `z` and `θ > 0`, eventually in `X`,
`Σ_{n∈(X,2X]} R(n)² ≥ 2 X N² (1 + Δ_k^{(z)} − θ)`, `N = L^k`, `Δ_k^{(z)} = E D_z² − 1` (`DeltaFin k (Q_z)`).
Proof: `Σ(R − R_z)² ≥ 0`, the cross term from Siegel–Walfisz modulo `P_z` (`B_ge`), the local term (`C_le`) and
`R_z(n) ≥ 2N (D_z(n) − η_L)` for odd `n` (`Rz_lower`), with odd `n` equidistributed modulo `P_z`.
-/

open Finset Filter Real
open Erdos10.Variance ArithmeticFunction

namespace E7.MaskB

open E7.FL2

/-- odd `n ∈ (X, 2X]` in a class modulo `P` -/
lemma count_odd_class (P X : ℕ) (hP : Odd P) (r : ZMod P) :
    |(((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r)).card : ℝ) - (X : ℝ) / (2 * P)| ≤ 2 := by
  have hP0 : 0 < P := hP.pos
  have e : (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r) =
      (Ico (X + 1) (2 * X + 1)).filter (fun n => n % (2 * P) = oddLift P r % (2 * P)) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_Ico]
    rw [← Nat.ModEq, modEq_oddLift_iff P hP r n]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [e]
  have h := E7.Mask.class_count (2 * P) (X + 1) (2 * X + 1) (oddLift P r) (by omega) (by omega)
  have e2 : ((2 * X + 1 : ℕ) : ℝ) - ((X + 1 : ℕ) : ℝ) = X := by push_cast; ring
  rw [e2] at h; push_cast at h; exact h

/-- sums of class functions over odd `n ∈ (X, 2X]` -/
lemma sum_odd_class (P X : ℕ) [NeZero P] (hP : Odd P) (f : ZMod P → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ((X : ℝ) / (2 * P) - 2) * ∑ r, f r ≤ ∑ n ∈ (Ioc X (2 * X)).filter Odd, f (n : ZMod P) ∧
    ∑ n ∈ (Ioc X (2 * X)).filter Odd, f (n : ZMod P) ≤ ((X : ℝ) / (2 * P) + 2) * ∑ r, f r := by
  classical
  have hfib : ∑ n ∈ (Ioc X (2 * X)).filter Odd, f (n : ZMod P) =
      ∑ r, f r * (((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r)).card : ℝ) := by
    rw [← sum_fiberwise ((Ioc X (2 * X)).filter Odd) (fun n => (n : ZMod P))]
    apply sum_congr rfl; intro r _
    rw [filter_filter]
    rw [sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2.2])]
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hfib]
  constructor
  · rw [mul_sum]; apply sum_le_sum; intro r _
    have := (abs_le.mp (count_odd_class P X hP r)).1
    nlinarith [hf r]
  · rw [mul_sum]; apply sum_le_sum; intro r _
    have := (abs_le.mp (count_odd_class P X hP r)).2
    nlinarith [hf r]

lemma dens_nonneg (z k : ℕ) (r : ZMod (PP (Qz z))) : 0 ≤ Dens (Qz z) k (ordTwo (PP (Qz z))) r := by
  unfold Dens; have := (Vz_pos z).le; positivity

lemma moments (k z : ℕ) :
    ((PP (Qz z) : ℝ))⁻¹ * ∑ r, Dens (Qz z) k (ordTwo (PP (Qz z))) r = 1 ∧
    ((PP (Qz z) : ℝ))⁻¹ * ∑ r, Dens (Qz z) k (ordTwo (PP (Qz z))) r ^ 2 = 1 + DeltaFin k (Qz z) := by
  constructor
  · exact (thm_fixed_variance (Qz z) (Qe_odd z) k _
      (ordTwo_pos (odd_PP (Qz z) (Qe_odd z))) (pow_orderOf_eq_one (2 : ZMod (PP (Qz z))))).1
  · have := moment2_eq k z
    rw [moment2_fin] at this
    exact this

set_option maxHeartbeats 1000000 in
/-- **the baseline** -/
theorem baseline_RR (hPNT : PNT_AP) (k : ℕ) (hk : 1 ≤ k) (z : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, 2 * X * (((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2) * (1 + DeltaFin k (Qz z) - θ) ≤
      ∑ n ∈ Ioc X (2 * X), RR k (Erdos10.E1.exponentBoxLength k X) n ^ 2 := by
  set P := PP (Qz z)
  set V := VV (Qz z)
  set T := ordTwo P
  set Δ := DeltaFin k (Qz z)
  have hV : 0 < V := Vz_pos z
  have hPodd : Odd P := Pz_odd z
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hPodd.pos
  obtain ⟨hm1, hm2⟩ := moments k z
  have hΔ : 0 ≤ Δ := sum_nonneg (fun e _ => deltaTerm_nonneg k e)
  -- choice of parameters
  set δ := θ / 4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hMr⟩ := exists_nat_gt (16 * k * T / (V * (θ / 16)))
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (16 * (1 + Δ) * P / θ + 16 * P / (V ^ 2 * θ) + 16 * P)
  filter_upwards [B_ge hPNT z δ hδ, box_ge k hk M, eventually_ge_atTop (4 * k),
    eventually_ge_atTop X₀] with X hB hLM hX4 hXb
  set L := Erdos10.E1.exponentBoxLength k X
  set sh := Erdos10.E1.fixedShift k L
  set N := (L : ℝ) ^ k
  have hXr : (16 * (1 + Δ) * P / θ + 16 * P / (V ^ 2 * θ) + 16 * P : ℝ) < X :=
    lt_of_lt_of_le hX₀ (by exact_mod_cast hXb)
  have hX0 : (0 : ℝ) < X := lt_of_le_of_lt (by positivity) hXr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hT0 : (0 : ℝ) < T := by exact_mod_cast ordTz_pos z
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hMr
    exact_mod_cast this
  have hL0 : 0 < L := lt_of_lt_of_le hMpos hLM
  have hs4 : ∀ a, 4 * sh a ≤ X := fun a => le_trans (Nat.mul_le_mul_left 4 (fixedShift_le k L a)) (box_le k X hk hX4)
  have hse : ∀ a, Even (sh a) := fun a => fixedShift_even k L a
  have hcardN : ((univ : Finset ((Fin k → Fin L) × (Fin k → Fin L))).card : ℝ) = N ^ 2 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  -- expansions
  have hRRz : ∑ n ∈ Ioc X (2 * X), RR k L n * Rz k z L n =
      ∑ aa : (Fin k → Fin L) × (Fin k → Fin L), ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - sh aa.1) * Lz z (n - sh aa.2) := by
    rw [sum_comm]; apply sum_congr rfl; intro n _
    unfold RR Rz; rw [sum_mul_sum, ← Finset.sum_product']; rfl
  have hRz2 : ∑ n ∈ Ioc X (2 * X), Rz k z L n ^ 2 =
      ∑ aa : (Fin k → Fin L) × (Fin k → Fin L), ∑ n ∈ Ioc X (2 * X), Lz z (n - sh aa.1) * Lz z (n - sh aa.2) := by
    rw [sum_comm]; apply sum_congr rfl; intro n _
    unfold Rz; rw [sq, sum_mul_sum, ← Finset.sum_product']; rfl
  set S := ∑ aa : (Fin k → Fin L) × (Fin k → Fin L), ld (Qz z) ((sh aa.2 : ℤ) - sh aa.1)
  have hB' : X * S - N ^ 2 * (δ * X) ≤ ∑ n ∈ Ioc X (2 * X), RR k L n * Rz k z L n := by
    have e : (X : ℝ) * S - N ^ 2 * (δ * X) = ∑ aa : (Fin k → Fin L) × (Fin k → Fin L),
        ((X : ℝ) * ld (Qz z) ((sh aa.2 : ℤ) - sh aa.1) - δ * X) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcardN, mul_sum]
    rw [e, hRRz]
    apply sum_le_sum; intro aa _
    exact hB (sh aa.1) (sh aa.2) (hs4 aa.1) (hs4 aa.2) (hse aa.1) (hse aa.2)
  have hC' : ∑ n ∈ Ioc X (2 * X), Rz k z L n ^ 2 ≤ X * S + N ^ 2 * (4 * P / V ^ 2) := by
    have e : (X : ℝ) * S + N ^ 2 * (4 * P / V ^ 2) = ∑ aa : (Fin k → Fin L) × (Fin k → Fin L),
        ((X : ℝ) * ld (Qz z) ((sh aa.2 : ℤ) - sh aa.1) + 4 * P / V ^ 2) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcardN, mul_sum]
    rw [e, hRz2]
    apply sum_le_sum; intro aa _
    exact C_le z X (sh aa.1) (sh aa.2) (by have := hs4 aa.1; omega) (by have := hs4 aa.2; omega) (hse aa.1) (hse aa.2)
  have hsq : 2 * ∑ n ∈ Ioc X (2 * X), RR k L n * Rz k z L n - ∑ n ∈ Ioc X (2 * X), Rz k z L n ^ 2 ≤
      ∑ n ∈ Ioc X (2 * X), RR k L n ^ 2 := by
    have : 0 ≤ ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have e : ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2 = ∑ n ∈ Ioc X (2 * X), RR k L n ^ 2 -
        2 * ∑ n ∈ Ioc X (2 * X), RR k L n * Rz k z L n + ∑ n ∈ Ioc X (2 * X), Rz k z L n ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro n _; ring
    linarith
  -- lower bound for `Σ R_z²`
  set η := V⁻¹ * (k * T / L)
  have hη0 : 0 ≤ η := by positivity
  have hRzl : ∀ n ∈ (Ioc X (2 * X)).filter Odd,
      4 * N ^ 2 * (Dens (Qz z) k T (n : ZMod P) ^ 2 - 2 * η * Dens (Qz z) k T (n : ZMod P)) ≤ Rz k z L n ^ 2 := by
    intro n hn
    rw [mem_filter, mem_Ioc] at hn
    have hXn : X < n := hn.1.1
    have hl := Rz_lower k z L n hk hL0 hn.2
      (fun a => le_of_lt (lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (hs4 a)) hXn))
    have hN0 : 0 < 2 * N := by positivity
    rw [le_div_iff₀ hN0] at hl
    have hD0 := dens_nonneg z k (n : ZMod P)
    have hRz0 : 0 ≤ Rz k z L n := sum_nonneg (fun _ _ => Lz_nonneg _ _)
    set d := Dens (Qz z) k T (n : ZMod P)
    by_cases hdη : η ≤ d
    · have h1 : 0 ≤ (d - η) * (2 * N) := by nlinarith
      have h2 : ((d - η) * (2 * N)) ^ 2 ≤ Rz k z L n ^ 2 := pow_le_pow_left₀ h1 hl 2
      have e : ((d - η) * (2 * N)) ^ 2 - 4 * N ^ 2 * (d ^ 2 - 2 * η * d) = 4 * N ^ 2 * η ^ 2 := by ring
      have : 0 ≤ 4 * N ^ 2 * η ^ 2 := by positivity
      linarith
    · push_neg at hdη
      have : d ^ 2 - 2 * η * d ≤ 0 := by nlinarith
      calc 4 * N ^ 2 * (d ^ 2 - 2 * η * d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        _ ≤ _ := sq_nonneg _
  have hRzsum : 4 * N ^ 2 * (((X : ℝ) / (2 * P) - 2) * (P * (1 + Δ)) - 2 * η * (((X : ℝ) / (2 * P) + 2) * P)) ≤
      ∑ n ∈ Ioc X (2 * X), Rz k z L n ^ 2 := by
    have h1 := (sum_odd_class P X hPodd (fun r => Dens (Qz z) k T r ^ 2) (fun r => sq_nonneg _)).1
    have h2 := (sum_odd_class P X hPodd (fun r => Dens (Qz z) k T r) (fun r => dens_nonneg z k r)).2
    have e1 : ∑ r, Dens (Qz z) k T r ^ 2 = P * (1 + Δ) := by
      rw [← hm2, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
    have e2 : ∑ r, Dens (Qz z) k T r = P := by
      have := hm1; rw [inv_mul_eq_div, div_eq_one_iff_eq hP0.ne'] at this; exact this
    rw [e1] at h1; rw [e2] at h2
    beta_reduce at h1 h2
    have hsum : ∑ n ∈ (Ioc X (2 * X)).filter Odd,
        4 * N ^ 2 * (Dens (Qz z) k T (n : ZMod P) ^ 2 - 2 * η * Dens (Qz z) k T (n : ZMod P)) =
        4 * N ^ 2 * (∑ n ∈ (Ioc X (2 * X)).filter Odd, Dens (Qz z) k T (n : ZMod P) ^ 2 -
          2 * η * ∑ n ∈ (Ioc X (2 * X)).filter Odd, Dens (Qz z) k T (n : ZMod P)) := by
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro n _; ring
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * η)
    calc _ ≤ ∑ n ∈ (Ioc X (2 * X)).filter Odd,
          4 * N ^ 2 * (Dens (Qz z) k T (n : ZMod P) ^ 2 - 2 * η * Dens (Qz z) k T (n : ZMod P)) := by
          rw [hsum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ ∑ n ∈ (Ioc X (2 * X)).filter Odd, Rz k z L n ^ 2 := sum_le_sum hRzl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- `η ≤ θ/16`
  have hη : η ≤ θ / 16 := by
    have hLr : (M : ℝ) ≤ L := by exact_mod_cast hLM
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL0
    have hηe : η = k * T / (V * L) := by simp only [η]; field_simp
    rw [hηe, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hMr
    have hT0 : (0 : ℝ) ≤ k * T := by positivity
    have := mul_le_mul_of_nonneg_left hLr (show (0 : ℝ) ≤ V * (θ / 16) by positivity)
    linarith
  -- combine
  have hP4 : 4 * (1 + Δ) * P / X ≤ θ / 4 := by
    rw [div_le_iff₀ hX0]; have : 16 * (1 + Δ) * P / θ ≤ X := by
      have : (0 : ℝ) ≤ 16 * P / (V ^ 2 * θ) := by positivity
      linarith
    rw [div_le_iff₀ hθ] at this; linarith
  have hPV : 4 * P / (V ^ 2 * X) ≤ θ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 16 * P / (V ^ 2 * θ) ≤ X := by
      have : (0 : ℝ) ≤ 16 * (1 + Δ) * P / θ := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hPX : 4 * (P : ℝ) / X ≤ 1 := by
    rw [div_le_iff₀ hX0]; have : (0 : ℝ) ≤ 16 * (1 + Δ) * P / θ + 16 * P / (V ^ 2 * θ) := by positivity
    linarith
  have hN0 : 0 ≤ N ^ 2 := sq_nonneg N
  have key : 2 * X * N ^ 2 * (1 + Δ - θ) ≤ 2 * X * N ^ 2 *
      ((1 + Δ) * (1 - 4 * P / X) - 2 * η * (1 + 4 * P / X) - δ - 4 * P / (V ^ 2 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e1 : (1 + Δ) * (1 - 4 * P / X) = (1 + Δ) - 4 * (1 + Δ) * P / X := by ring
    have h5 : η * (4 * P / X) ≤ η * 1 := mul_le_mul_of_nonneg_left hPX hη0
    have e2 : 2 * η * (1 + 4 * P / X) = 2 * η + 2 * (η * (4 * P / X)) := by ring
    linarith
  have expand : 2 * X * N ^ 2 * ((1 + Δ) * (1 - 4 * P / X) - 2 * η * (1 + 4 * P / X) - δ - 4 * P / (V ^ 2 * X)) =
      4 * N ^ 2 * (((X : ℝ) / (2 * P) - 2) * (P * (1 + Δ)) - 2 * η * (((X : ℝ) / (2 * P) + 2) * P)) -
        N ^ 2 * (4 * P / V ^ 2) - N ^ 2 * (δ * X) * 2 - N ^ 2 * (4 * P / V ^ 2) := by
    field_simp; ring
  linarith

end E7.MaskB
