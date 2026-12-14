import E7.TailC
import E7.Vendor.Mertens2Proof

/-!
# E7 / Theorem 10.6 and Corollary 10.7 with Mertens II proved

`Erdos10.mertens2_proof` (E0, artifact [internal], vendored verbatim as
`E7/Vendor/Mertens2Proof.lean`, Mathlib only) gives `Mertens2`; so 10.6 and 10.7 depend only on
`ShparlinskiL3`.
-/

open Finset Filter Topology

namespace E7.Tail

theorem mertens2_holds : Mertens2 := by
  obtain ⟨B, C, h⟩ := Erdos10.mertens2_proof
  refine ⟨B, ?_⟩
  have hlog : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_nhds] at hlog ⊢
  intro ε hε
  filter_upwards [hlog ε hε, eventually_ge_atTop 2] with x hx hx2
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have e : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext p; rw [mem_filter, mem_range, Nat.mem_primesLE]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have := h x hx2
  rw [e] at this
  exact lt_of_le_of_lt this (lt_of_le_of_lt (le_abs_self _) hx)

/-- **Theorem 10.6**, modulo `ShparlinskiL3` only -/
theorem tail_cover' (hSV : E7.Capacity.ShparlinskiL3) (k : ℕ) (hk : 3 ≤ k) (C θ : ℝ) (hC : 0 < C)
    (hθ : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H → ∀ r : ℕ → ℤ,
      ((univ.filter (fun t : Fin k → Fin H => ∃ q ∈ W.primeFactors, (H : ℝ) ^ θ ≤ E7.Korobov.ordT q ∧
          (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q)).card : ℝ) ≤ (Real.log (1 / θ) + ε) * (H : ℝ) ^ k :=
  tail_cover mertens2_holds hSV k hk C θ hC hθ hθ1 ε hε

/-- **Corollary 10.7** (with `u_Λ` as hypothesis), modulo `ShparlinskiL3` only -/
theorem heads_tail' (hSV : E7.Capacity.ShparlinskiL3) (Λ : ℕ) (hΛ : 0 < Λ) (head : Finset ℕ)
    (hhead : ∀ q ∈ head, E7.Korobov.ordT q ∣ Λ) (u : ℝ)
    (hu : ∀ ρ : ℕ → ℤ, u * (Λ : ℝ) ^ 3 ≤ ((univ.filter (fun a : Fin 3 → Fin Λ =>
      ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card : ℝ))
    (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < u) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ head ∨ (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) → ∀ r : ℕ → ℤ,
      ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail mertens2_holds hSV Λ hΛ head hhead u hu C θ hC hθ hθ1 hθu

end E7.Tail
