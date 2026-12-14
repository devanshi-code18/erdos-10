import E6.Variance
import E6.VarianceBound

/-!
# Averaging over the doubling orbit

For odd `e` and any block length `b ≥ 1`, `φ_e(ξ)` is the average of
`V_b(ξ 2^i) = b⁻¹ ∑_{j<b} e(ξ 2^{i+j}/e)` over `i` modulo `ord_e(2)`. By convexity of `x ↦ x^{2K}` and
because multiplication by `2^i` permutes the units modulo `e`,
`∑_{ξ unit} |φ_e(ξ)|^{2K} ≤ ∑_{ξ unit} |V_b(ξ)|^{2K}`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- `V_b(ξ) = b⁻¹ ∑_{j < b} e(ξ 2^j / e)`. -/
noncomputable def Vb (e b : ℕ) (ξ : ZMod e) : ℂ := (b : ℂ)⁻¹ * ∑ j ∈ range b, ee e (ξ * 2 ^ j)

/-- Rotation invariance of a sum over a full period. -/
lemma sum_range_rotate (f : ℕ → ℂ) (T : ℕ) (hf : ∀ i, f (i + T) = f i) (j : ℕ) :
    ∑ i ∈ range T, f (i + j) = ∑ i ∈ range T, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ' (fun i => f (i + j)) T
    have h2 := Finset.sum_range_succ (fun i => f (i + j)) T
    have h3 : f (T + j) = f (0 + j) := by rw [zero_add, add_comm, hf]
    have e : ∀ i, f (i + (j + 1)) = f (i + 1 + j) := fun i => by rw [add_assoc, add_comm 1 j]
    simp only [e]
    rw [← ih]
    have := h1.symm.trans h2
    linear_combination this + h3

lemma phi_mul_two_pow {e : ℕ} [NeZero e] (ξ : ZMod e) (j : ℕ) :
    phi e (ξ * 2 ^ j) = phi e ξ := by
  have hper : ∀ i, ee e (ξ * 2 ^ (i + ordTwo e)) = ee e (ξ * 2 ^ i) := by
    intro i; rw [pow_add, ordTwo, pow_orderOf_eq_one, mul_one]
  have key : ∑ i ∈ range (ordTwo e), ee e (ξ * 2 ^ j * 2 ^ i)
      = ∑ i ∈ range (ordTwo e), ee e (ξ * 2 ^ i) := by
    have := sum_range_rotate (fun i => ee e (ξ * 2 ^ i)) (ordTwo e) hper j
    rw [← this]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_assoc, ← pow_add, add_comm j i]
  rw [phi, phi, key]

/-- `φ_e(ξ) = ord_e(2)⁻¹ ∑_{i < ord_e(2)} V_b(ξ 2^i)` for every `b ≥ 1`. -/
lemma phi_eq_avg_Vb {e : ℕ} [NeZero e] (he : Odd e) {b : ℕ} (hb : 0 < b) (ξ : ZMod e) :
    phi e ξ = (ordTwo e : ℂ)⁻¹ * ∑ i ∈ range (ordTwo e), Vb e b (ξ * 2 ^ i) := by
  have hT := ordTwo_pos he
  have h2 : (2 : ZMod e) ^ ordTwo e = 1 := pow_orderOf_eq_one _
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold Vb
  rw [← mul_sum, sum_comm]
  have : ∀ j ∈ range b, ∑ i ∈ range (ordTwo e), ee e (ξ * 2 ^ i * 2 ^ j)
      = (ordTwo e : ℂ) * phi e ξ := by
    intro j _
    have := avg_eq_phi (ordTwo e) hT h2 (ξ * 2 ^ j)
    rw [phi_mul_two_pow] at this
    have hT0 : (ordTwo e : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [← this, mul_inv_cancel_left₀ hT0]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_right_comm]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have hT0 : (ordTwo e : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- Sums over residues coprime to `e` are sums over the units of `ℤ/eℤ`. -/
lemma sum_coprime_eq_units (e : ℕ) [NeZero e] (f : ZMod e → ℝ) :
    ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), f (m : ZMod e)
      = ∑ ξ ∈ univ.filter (fun ξ : ZMod e => IsUnit ξ), f ξ := by
  refine Finset.sum_bij (fun m _ => (m : ZMod e)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_range] at hm
    simp only [mem_filter, mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime m e).2 hm.2
  · intro m hm m' hm' h
    simp only [mem_filter, mem_range] at hm hm'
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm.1, Nat.mod_eq_of_lt hm'.1] at this
  · intro ξ hξ
    refine ⟨ξ.val, ?_, ZMod.natCast_zmod_val ξ⟩
    simp only [mem_filter, mem_univ, true_and] at hξ
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt ξ, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hξ
  · intro m _; rfl

/-- Multiplication by a unit permutes the units. -/
lemma sum_units_mul (e : ℕ) [NeZero e] (u : (ZMod e)ˣ) (f : ZMod e → ℝ) :
    ∑ ξ ∈ univ.filter (fun ξ : ZMod e => IsUnit ξ), f (ξ * u)
      = ∑ ξ ∈ univ.filter (fun ξ : ZMod e => IsUnit ξ), f ξ := by
  refine Finset.sum_nbij' (fun ξ => ξ * u) (fun ξ => ξ * (u⁻¹ : (ZMod e)ˣ)) ?_ ?_ ?_ ?_ ?_
  · intro ξ hξ
    simp only [mem_filter, mem_univ, true_and] at hξ ⊢
    exact hξ.mul u.isUnit
  · intro ξ hξ
    simp only [mem_filter, mem_univ, true_and] at hξ ⊢
    exact hξ.mul (u⁻¹).isUnit
  · intro ξ _; simp [mul_assoc]
  · intro ξ _; simp [mul_assoc]
  · intro ξ _; rfl

/-- The power-mean inequality `(T⁻¹ ∑ a_i)^{n+1} ≤ T⁻¹ ∑ a_i^{n+1}` for `T = |range T| > 0`. -/
lemma pow_avg_le (T n : ℕ) (hT : 0 < T) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((T : ℝ)⁻¹ * ∑ i ∈ range T, a i) ^ (n + 1) ≤ (T : ℝ)⁻¹ * ∑ i ∈ range T, a i ^ (n + 1) := by
  have h2 := pow_sum_div_card_le_sum_pow (s := range T) (f := a) (fun i _ => ha i) n
  rw [card_range] at h2
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have e : ((T : ℝ)⁻¹ * ∑ i ∈ range T, a i) ^ (n + 1)
      = (T : ℝ)⁻¹ * ((∑ i ∈ range T, a i) ^ (n + 1) / (T : ℝ) ^ n) := by
    rw [mul_pow, inv_pow, pow_succ]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Jensen on the doubling orbit.** For odd `e`, `b ≥ 1` and every `K`,
`∑_{ξ unit} |φ_e(ξ)|^{2K} ≤ ∑_{ξ unit} |V_b(ξ)|^{2K}`. -/
theorem sum_phi_pow_le_sum_Vb_pow {e : ℕ} (he : Odd e) {b : ℕ} (hb : 0 < b) (K : ℕ) :
    ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K)
      ≤ ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖Vb e b (m : ZMod e)‖ ^ (2 * K) := by
  have : NeZero e := ⟨by rintro rfl; exact absurd he (by decide)⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  obtain ⟨n, hn⟩ : ∃ n, 2 * K = n + 1 := ⟨2 * K - 1, by omega⟩
  rw [sum_coprime_eq_units e (fun ξ => ‖phi e ξ‖ ^ (2 * K)),
    sum_coprime_eq_units e (fun ξ => ‖Vb e b ξ‖ ^ (2 * K)), hn]
  obtain ⟨T, hTdef⟩ : ∃ T, T = ordTwo e := ⟨_, rfl⟩
  have hT : 0 < T := hTdef ▸ ordTwo_pos he
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨u, hu⟩ : ∃ u : (ZMod e)ˣ, (u : ZMod e) = 2 := ⟨(isUnit_two he).unit, rfl⟩
  set U := univ.filter (fun ξ : ZMod e => IsUnit ξ)
  -- pointwise: `|φ(ξ)|^{n+1} ≤ T⁻¹ ∑_i |V_b(ξ 2^i)|^{n+1}`
  have hpt : ∀ ξ : ZMod e, ‖phi e ξ‖ ^ (n + 1)
      ≤ (T : ℝ)⁻¹ * ∑ i ∈ range T, ‖Vb e b (ξ * 2 ^ i)‖ ^ (n + 1) := by
    intro ξ
    have h1 : ‖phi e ξ‖ ≤ (T : ℝ)⁻¹ * ∑ i ∈ range T, ‖Vb e b (ξ * 2 ^ i)‖ := by
      rw [phi_eq_avg_Vb he hb ξ, norm_mul, norm_inv, Complex.norm_natCast, ← hTdef]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans
      (pow_avg_le T n hT (fun i => ‖Vb e b (ξ * 2 ^ i)‖) (fun i => norm_nonneg _))
  have hperm : ∀ i, ∑ ξ ∈ U, ‖Vb e b (ξ * 2 ^ i)‖ ^ (n + 1) = ∑ ξ ∈ U, ‖Vb e b ξ‖ ^ (n + 1) := by
    intro i
    have := sum_units_mul e (u ^ i) (fun ξ => ‖Vb e b ξ‖ ^ (n + 1))
    have hc : ((u ^ i : (ZMod e)ˣ) : ZMod e) = 2 ^ i := by rw [Units.val_pow_eq_pow_val, hu]
    rw [hc] at this
    exact this
  calc ∑ ξ ∈ U, ‖phi e ξ‖ ^ (n + 1)
      ≤ ∑ ξ ∈ U, (T : ℝ)⁻¹ * ∑ i ∈ range T, ‖Vb e b (ξ * 2 ^ i)‖ ^ (n + 1) :=
        sum_le_sum (fun ξ _ => hpt ξ)
    _ = (T : ℝ)⁻¹ * ∑ i ∈ range T, ∑ ξ ∈ U, ‖Vb e b (ξ * 2 ^ i)‖ ^ (n + 1) := by
        rw [← mul_sum, sum_comm]
    _ = (T : ℝ)⁻¹ * ∑ i ∈ range T, ∑ ξ ∈ U, ‖Vb e b ξ‖ ^ (n + 1) := by
        rw [sum_congr rfl (fun i _ => hperm i)]
    _ = ∑ ξ ∈ U, ‖Vb e b ξ‖ ^ (n + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hTR.ne', one_mul]

end Erdos10.Delta10
