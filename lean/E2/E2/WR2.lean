import E2.WR1

/-!
# Proposition 6.16(i), part 2: the high bits of `n − p`

For `p ≤ n`, `wt(n − p) = wt((n−p) mod 2^K) + wt(⌊(n−p)/2^K⌋)` (`wt_split`); the residue of `p` lies
in the ball iff the low part is light (`ball_low`). Complement symmetry gives
`#{h < 2^m : wt h > θ m} ≤ 2^{m H2(1−θ)}` for `θ ≥ 1/2` (`heavy_card`), and since each block of
length `2^K` meets each residue once, `Σ_{p ≤ n, high part heavy} μ(p) ≤ #heavy · Σ μ`
(`heavy_weight`). Kernel proofs.
-/

open Finset

namespace Erdos10.E2.WG

open Erdos10.E2.Weight Erdos10.E2.Equiv

theorem wt_split (v K : ℕ) : wt v = wt (v % 2 ^ K) + wt (v / 2 ^ K) := by
  have := wt_add_shift K (v % 2 ^ K) (v / 2 ^ K) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at this; exact this

theorem ball_low {K : ℕ} (n p : ℕ) (hp : p ≤ n) (β : ℝ) (h : (p : ZMod (2 ^ K)) ∈ ballZ n β) :
    (wt ((n - p) % 2 ^ K) : ℝ) ≤ β * K := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  simp only [ballZ, mem_filter, mem_univ, true_and] at h
  have e : ((n : ZMod (2 ^ K)) - (p : ZMod (2 ^ K))).val = (n - p) % 2 ^ K := by
    rw [← Nat.cast_sub hp, ZMod.val_natCast]
  rw [e] at h; exact h.2

theorem wt_compl : ∀ (m h : ℕ), h < 2 ^ m → wt (2 ^ m - 1 - h) = m - wt h
  | 0, h, hh => by simp at hh; subst hh; simp
  | m + 1, h, hh => by
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have ih := wt_compl m (h / 2) (by omega)
    have hwh : wt (h / 2) ≤ m := by
      have := wt_le_K (K := m) (h / 2) (by omega); exact this
    rw [wt_eq (2 ^ (m + 1) - 1 - h), wt_eq h]
    have e1 : (2 ^ (m + 1) - 1 - h) % 2 = 1 - h % 2 := by omega
    have e2 : (2 ^ (m + 1) - 1 - h) / 2 = 2 ^ m - 1 - h / 2 := by omega
    rw [e1, e2, ih]
    have := Nat.mod_two_eq_zero_or_one h
    omega

/-- **Heavy high parts are rare.** -/
theorem heavy_card (m : ℕ) (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    (((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card : ℝ) ≤ (2 : ℝ) ^ (m * H2 (1 - θ)) := by
  refine le_trans ?_ (strings_le m (1 - θ) (by linarith) (by linarith))
  have : ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card ≤
      ((range (2 ^ m)).filter (fun v => (wt v : ℝ) ≤ (1 - θ) * m)).card := by
    apply Finset.card_le_card_of_injOn (fun h => 2 ^ m - 1 - h)
    · intro h hh
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hh ⊢
      refine ⟨by omega, ?_⟩
      rw [wt_compl m h hh.1]
      have hle : wt h ≤ m := wt_le_K (K := m) h hh.1
      push_cast [hle]
      linarith [hh.2]
    · intro a ha b hb hab
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
      simp only at hab; omega
  exact_mod_cast this

/-- **The weight of the primes with a heavy high part.** -/
theorem heavy_weight {K : ℕ} (μ : ZMod (2 ^ K) → ℝ) (hμ : ∀ a, 0 ≤ μ a) (n m : ℕ) (hn : n < 2 ^ (K + m))
    (θ : ℝ) :
    ∑ p ∈ (range (n + 1)).filter (fun p => θ * m < (wt ((n - p) / 2 ^ K) : ℝ)), μ (p : ZMod (2 ^ K)) ≤
      ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card * ∑ a, μ a := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => (n - p) / 2 ^ K)
    (t := (range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ)))]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro h _
    -- the residue map is injective on a block
    have hinj : Set.InjOn (fun p : ℕ => (p : ZMod (2 ^ K)))
        (((range (n + 1)).filter (fun p => θ * m < (wt ((n - p) / 2 ^ K) : ℝ))).filter
          (fun p => (n - p) / 2 ^ K = h) : Set ℕ) := by
      intro a ha b hb hab
      simp only [coe_filter, Finset.mem_filter, mem_range, Set.mem_setOf_eq, Finset.mem_coe] at ha hb
      simp only at hab
      have hale : a ≤ n := by have := ha.1.1; omega
      have hble : b ≤ n := by have := hb.1.1; omega
      have h1 : (n - a) % 2 ^ K = (n - b) % 2 ^ K := by
        rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sub hale, Nat.cast_sub hble, hab]
      have e3 := Nat.mod_add_div (n - a) (2 ^ K)
      have e4 := Nat.mod_add_div (n - b) (2 ^ K)
      rw [h1, ha.2] at e3
      rw [hb.2] at e4
      omega
    rw [← Finset.sum_image (f := fun z => μ z) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hμ a)
  · intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; omega

end Erdos10.E2.WG
