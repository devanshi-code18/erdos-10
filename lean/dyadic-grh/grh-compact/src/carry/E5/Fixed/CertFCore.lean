import E5.Cert
import E5.Fourier
import E5.Build

/-!
# The transfer sums for a general periodic weight

`BvarF`, `BvarF_nonneg`, `prod_splitF`, `BvarF_succ`: copied verbatim from `E5.CertF` (lines 12–45), which
imports the tilt stack; the level-set certificates of `E5.Fixed` need only these.
-/

namespace E5

open Real Finset

noncomputable def BvarF (F : ℝ → ℝ) (b : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ b), ∏ i ∈ range b, F ((k + u k) / 2 ^ (i + 1))

lemma BvarF_nonneg (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) (b : ℕ) (u : ℕ → ℝ) : 0 ≤ BvarF F b u := by
  unfold BvarF; apply sum_nonneg; intro k _; apply prod_nonneg; intro i _; exact hF _

lemma prod_splitF (F : ℝ → ℝ) (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b k : ℕ) (c v x : ℝ)
    (hx : x = 2 * k + c + v) :
    ∏ i ∈ range (b + 1), F (x / 2 ^ (i + 1)) =
      (∏ i ∈ range b, F (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1))) * F ((c + v) / 2) := by
  subst hx
  rw [prod_range_succ']
  have h0 : ((2 * k : ℝ) + c + v) / 2 ^ (0 + 1) = (c + v) / 2 + k := by ring
  rw [h0, hper]
  have hp : ∏ i ∈ range b, F ((2 * (k : ℝ) + c + v) / 2 ^ (i + 1 + 1)) =
      ∏ i ∈ range b, F (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1)) :=
    prod_congr rfl (fun i _ => by rw [arg_eq])
  rw [hp]

theorem BvarF_succ (F : ℝ → ℝ) (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b : ℕ) (u : ℕ → ℝ) :
    BvarF F (b + 1) u =
      ∑ k ∈ range (2 ^ b), F (u (2 * k) / 2) * ∏ i ∈ range b, F ((k + u (2 * k) / 2) / 2 ^ (i + 1)) +
      ∑ k ∈ range (2 ^ b), F ((1 + u (2 * k + 1)) / 2) *
        ∏ i ∈ range b, F ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (i + 1)) := by
  unfold BvarF
  rw [show 2 ^ (b + 1) = 2 * 2 ^ b by ring, sum_range_two_mul]
  congr 1
  · apply sum_congr rfl; intro k _
    rw [prod_splitF F hper b k 0 (u (2 * k)) _ (by push_cast; ring), zero_add, mul_comm]
  · apply sum_congr rfl; intro k _
    rw [prod_splitF F hper b k 1 (u (2 * k + 1)) _ (by push_cast; ring), mul_comm]

end E5
