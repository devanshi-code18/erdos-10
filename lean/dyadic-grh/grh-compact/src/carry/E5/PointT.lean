import E5.TwistB

/-!
# Theorem 6.14 for complex tilts: pointwise decay of the twisted transform
-/

namespace E5

open Real Finset

lemma whatT_succ (q ψ : ℝ) (L : ℕ) (θ : ℝ) : whatT q ψ (L + 1) θ = g q (θ + ψ) * whatT q ψ L (2 * θ) := by
  unfold whatT
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, one_mul]
  have : ∏ j ∈ range L, g q (2 ^ (j + 1) * θ + ψ) = ∏ j ∈ range L, g q (2 ^ j * (2 * θ) + ψ) :=
    prod_congr rfl (fun j _ => by rw [pow_succ, mul_assoc, mul_comm 2 θ])
  rw [this]

lemma whatT_le_good (ψ : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (L : ℕ) (θ : ℝ) :
    ‖whatT q ψ L θ‖ ≤ (rho4 q + 2 * π * |ψ|) ^ ((range L).filter (fun j => Good (2 ^ j * θ))).card := by
  classical
  rw [norm_whatT]
  calc ∏ j ∈ range L, ‖g q (2 ^ j * θ + ψ)‖ ≤
        ∏ j ∈ range L, (if Good (2 ^ j * θ) then rho4 q + 2 * π * |ψ| else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        split_ifs with h
        · have := norm_g_shift q ψ (2 ^ j * θ) h0 h1
          have := norm_g_good h0 h1 _ h
          linarith
        · exact norm_g_le_one h0 h1 _
    _ = (rho4 q + 2 * π * |ψ|) ^ ((range L).filter (fun j => Good (2 ^ j * θ))).card := by
        rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma norm_whatT_le {q : ℝ} (ψ : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (L b : ℕ) (hb : b ≤ L) (θ : ℝ) :
    ‖whatT q ψ L θ‖ ≤ ∏ j ∈ range b, ‖g q (2 ^ j * θ + ψ)‖ := by
  rw [norm_whatT, ← prod_range_mul_prod_Ico _ hb]
  have : ∏ j ∈ Ico b L, ‖g q (2 ^ j * θ + ψ)‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_g_le_one h0 h1 _)
  have h2 : 0 ≤ ∏ j ∈ range b, ‖g q (2 ^ j * θ + ψ)‖ := prod_nonneg fun _ _ => norm_nonneg _
  nlinarith

theorem whatT_pointwise {q : ℝ} (ψ : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hrho : rho4 q + 2 * π * |ψ| ≤ 1) (b r : ℕ) (hr : 3 ≤ r) (hsf : Squarefree r)
    (hb : Nat.Coprime b r) (K : ℕ) (hK1 : 1 ≤ K) (hK : r ≤ 2 ^ K) (L : ℕ) :
    ‖whatT q ψ L (b / r)‖ ≤ (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / K) := by
  have hr0 : 0 ≤ rho4 q + 2 * π * |ψ| := by have := Real.sqrt_nonneg (1 - 2 * q * (1 - q)); unfold rho4; positivity
  have hr1 := hrho
  by_cases hodd : 2 ∣ r
  · -- r = 2 r_o
    obtain ⟨ro, rfl⟩ := hodd
    have hro : ¬ 2 ∣ ro := by
      intro h2; obtain ⟨c, rfl⟩ := h2
      have := hsf 2 ⟨c, by ring⟩
      exact absurd this (by decide)
    have hro3 : 3 ≤ ro := by
      by_contra h; push Not at h
      interval_cases ro <;> simp_all
    have hbo : Nat.Coprime b ro := Nat.Coprime.coprime_mul_left_right hb
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp [whatT]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have e : whatT q ψ (L' + 1) (b / (2 * ro : ℕ)) = g q (b / (2 * ro : ℕ) + ψ) * whatT q ψ L' (b / ro) := by
      rw [whatT_succ]
      have : (2 : ℝ) * (b / (2 * ro : ℕ)) = b / ro := by
        have : (ro : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [this]
    rw [e, norm_mul]
    have hg := norm_g_le_one h0 h1 (b / (2 * ro : ℕ) + ψ)
    have hw := whatT_le_good ψ h0 h1 L' (b / ro)
    have hc := card_good b ro hro3 hro hbo K hK1 (le_trans (by omega) hK) L'
    simp only [Nat.add_sub_cancel]
    calc ‖g q (b / (2 * ro : ℕ) + ψ)‖ * ‖whatT q ψ L' (b / ro)‖ ≤ 1 * ‖whatT q ψ L' (b / ro)‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      _ ≤ (rho4 q + 2 * π * |ψ|) ^ ((range L').filter (fun j => Good (2 ^ j * (b / ro : ℝ)))).card := by
          rw [one_mul]; exact hw
      _ ≤ (rho4 q + 2 * π * |ψ|) ^ (L' / K) := pow_le_pow_of_le_one hr0 hr1 hc
  · have hw := whatT_le_good ψ h0 h1 L (b / r)
    have hc := card_good b r hr hodd hb K hK1 hK L
    calc ‖whatT q ψ L (b / r)‖ ≤ (rho4 q + 2 * π * |ψ|) ^ ((range L).filter (fun j => Good (2 ^ j * (b / r : ℝ)))).card := hw
      _ ≤ (rho4 q + 2 * π * |ψ|) ^ (L / K) := pow_le_pow_of_le_one hr0 hr1 hc
      _ ≤ (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / K) := pow_le_pow_of_le_one hr0 hr1 (Nat.div_le_div_right (by omega))

end E5
