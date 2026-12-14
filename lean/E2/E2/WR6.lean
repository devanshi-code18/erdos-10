import E2.WR5
import E2.Local

/-!
# Proposition 6.16(i), part 4: the Cauchy–Schwarz point

Parseval over the characters modulo `2^K` (`parseval_w`): `Σ_χ |μ̂(χ)|² = φ(2^K) Σ_x μ(x)²` for `μ`
supported on units; with Cauchy–Schwarz, `A(μ) ≤ φ(2^K) (Σ μ²)^{1/2}` (`amass_cs`). The uniform
measure on the ball has `Σ μ² = 1/|B|`, and `|B| ≥ C(K−1, ⌊βK⌋−1)` (`ball_card_ge`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

variable {K : ℕ}

theorem parseval_w (μ : ZMod (2 ^ K) → ℝ) (hsupp : ∀ a, ¬ IsUnit a → μ a = 0) :
    ∑ χ : DirichletCharacter ℂ (2 ^ K), ‖fhat (fun a => (μ a : ℂ)) χ‖ ^ 2 =
      ((2 ^ K).totient : ℝ) * ∑ x, μ x ^ 2 := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have key : ∀ χ : DirichletCharacter ℂ (2 ^ K), ((‖fhat (fun a => (μ a : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (μ x : ℂ) * μ y * (χ x⁻¹ * χ y) := by
    intro χ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fhat, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    by_cases hx : IsUnit x
    · rw [conj_chi χ x hx]; ring
    · rw [hsupp x hx]; simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  push_cast
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  by_cases hx : IsUnit x
  · rw [Finset.sum_eq_single x]
    · have : ∑ χ : DirichletCharacter ℂ (2 ^ K), (μ x : ℂ) * μ x * (χ x⁻¹ * χ x) =
          (μ x : ℂ) * μ x * ∑ χ : DirichletCharacter ℂ (2 ^ K), χ x⁻¹ * χ x := by rw [Finset.mul_sum]
      rw [this, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx x, if_pos rfl]; ring
    · intro y _ hyx
      have : ∑ χ : DirichletCharacter ℂ (2 ^ K), (μ x : ℂ) * μ y * (χ x⁻¹ * χ y) =
          (μ x : ℂ) * μ y * ∑ χ : DirichletCharacter ℂ (2 ^ K), χ x⁻¹ * χ y := by rw [Finset.mul_sum]
      rw [this, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y, if_neg (Ne.symm hyx), mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [hsupp x hx]; simp

theorem amass_cs (μ : ZMod (2 ^ K) → ℝ) (hsupp : ∀ a, ¬ IsUnit a → μ a = 0) :
    Amass μ ^ 2 ≤ ((2 ^ K).totient : ℝ) ^ 2 * ∑ x, μ x ^ 2 := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hcard : (Fintype.card (DirichletCharacter ℂ (2 ^ K)) : ℝ) = (2 ^ K).totient := by
    have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (2 ^ K)
    rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ (2 ^ K)))
    (fun χ => ‖fhat (fun a => (μ a : ℂ)) χ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  rw [hcard, parseval_w μ hsupp] at hcs
  unfold Amass
  have e : ∀ χ : DirichletCharacter ℂ (2 ^ K), ‖∑ a, (μ a : ℂ) * (starRingEnd ℂ) (χ a)‖ =
      ‖fhat (fun a => (μ a : ℂ)) χ‖ := fun χ => rfl
  simp_rw [e]
  nlinarith [hcs]

/-- The uniform measure on the ball. -/
noncomputable def unifB (n : ℕ) (β : ℝ) (x : ZMod (2 ^ K)) : ℝ :=
  if x ∈ ballZ n β then 1 / ((ballZ (K := K) n β).card : ℝ) else 0

theorem unifB_props (n : ℕ) (β : ℝ) (hne : (ballZ (K := K) n β).Nonempty) :
    (∀ a, 0 ≤ unifB (K := K) n β a) ∧ ∑ a, unifB (K := K) n β a = 1 ∧
      (∀ a, unifB (K := K) n β a ≠ 0 → a ∈ ballZ (K := K) n β) ∧
      ∑ a, unifB (K := K) n β a ^ 2 = 1 / (ballZ (K := K) n β).card := by
  have hc : (0 : ℝ) < (ballZ (K := K) n β).card := by exact_mod_cast hne.card_pos
  refine ⟨fun a => by unfold unifB; split_ifs <;> positivity, ?_, fun a ha => ?_, ?_⟩
  · unfold unifB; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; field_simp
  · unfold unifB at ha; by_contra h; exact ha (if_neg h)
  · unfold unifB; simp_rw [ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; field_simp

theorem ball_card_ge (n : ℕ) (β : ℝ) (k : ℕ) (hK : 1 ≤ K) (hk : ((k : ℝ) + 1) ≤ β * K) :
    (K - 1).choose k ≤ (ballZ (K := K) n β).card := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  set b₀ := (n + 1) % 2
  rw [← Erdos10.E2.Local.wtSet_card]
  have hK' : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  apply Finset.card_le_card_of_injOn (fun s => (n : ZMod (2 ^ K)) - ((b₀ + 2 * s : ℕ) : ZMod (2 ^ K)))
  · intro s hs
    have hs' := Erdos10.E2.Local.wtSet_mem (K - 1) k s hs
    simp only [ballZ, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    have hb : b₀ < 2 := Nat.mod_lt _ (by norm_num)
    have ht : b₀ + 2 * s < 2 ^ K := by omega
    constructor
    · -- `n − t` is odd
      have hodd : ¬ 2 ∣ ((n : ℤ) - ((b₀ + 2 * s : ℕ) : ℤ)) := by
        push_cast; omega
      have := isUnit_odd (K := K) _ hodd
      push_cast at this ⊢; exact this
    · rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
      have hw : wt (b₀ + 2 * s) = b₀ + wt s := by
        rw [wt_eq (b₀ + 2 * s)]
        have e1 : (b₀ + 2 * s) % 2 = b₀ := by omega
        have e2 : (b₀ + 2 * s) / 2 = s := by omega
        rw [e1, e2]
      rw [hw, hs'.2]; push_cast
      have : (b₀ : ℝ) ≤ 1 := by exact_mod_cast (show b₀ ≤ 1 by omega)
      linarith
  · intro s hs s' hs' h
    have h1 := Erdos10.E2.Local.wtSet_mem (K - 1) k s hs
    have h2 := Erdos10.E2.Local.wtSet_mem (K - 1) k s' hs'
    simp only [sub_right_inj] at h
    have h3 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega

end Erdos10.E2.WG
