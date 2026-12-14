import E2.Kernels
import E2.RealThreshold

/-!
# Proposition 10.24 (ii), real relaxation: sufficiency for `k ≤ 14`, hence the exact thresholds

For odd `k = 2r − 1` and `μ ≥ r`: Gauss quadrature of the Poisson functional `L_μ` with `r` nodes
(the roots of its degree-`r` orthogonal polynomial). The nodes are `≥ 1` because
`L_μ((X − 1) q²) ≥ 0` for `deg q < r` (`L1_nonneg`, from the kernel basis `K_0, …, K_{r−1}` with
norms `N_j ≥ 0`). For even `k = 2r` and `μ > r`: Gauss–Radau. Gauss quadrature of
`L₁ = L_μ((X − 1)·)` (positive definite by `L1_pos`) gives nodes `y > 1`, and the node `1` gets
weight `L_μ(P²)/P(1)² > 0`.
`threshold_odd`/`threshold_even`: `Feasible (2r−1) μ ↔ r ≤ μ` and `Feasible (2r) μ ↔ r < μ` for
`1 ≤ r ≤ 7`. Kernel proofs.
-/

open Polynomial Finset

set_option linter.unusedSimpArgs false

namespace Erdos10.E2.Quadrature

theorem G_table (μ : ℝ) (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) :
    Lp μ ((X - C 1) * (Kp i μ * Kp j μ)) = if i = j then Nn j μ else 0 := by
  interval_cases i <;> interval_cases j
  · rw [G_0_0]; simp [Nn]
  · rw [G_0_1]; simp
  · rw [G_0_2]; simp
  · rw [G_0_3]; simp
  · rw [G_0_4]; simp
  · rw [G_0_5]; simp
  · rw [G_0_6]; simp
  · rw [mul_comm (Kp 1 μ), G_0_1]; simp
  · rw [G_1_1]; simp [Nn, Nat.factorial]; ring
  · rw [G_1_2]; simp
  · rw [G_1_3]; simp
  · rw [G_1_4]; simp
  · rw [G_1_5]; simp
  · rw [G_1_6]; simp
  · rw [mul_comm (Kp 2 μ), G_0_2]; simp
  · rw [mul_comm (Kp 2 μ), G_1_2]; simp
  · rw [G_2_2]; simp [Nn, Nat.factorial]; ring
  · rw [G_2_3]; simp
  · rw [G_2_4]; simp
  · rw [G_2_5]; simp
  · rw [G_2_6]; simp
  · rw [mul_comm (Kp 3 μ), G_0_3]; simp
  · rw [mul_comm (Kp 3 μ), G_1_3]; simp
  · rw [mul_comm (Kp 3 μ), G_2_3]; simp
  · rw [G_3_3]; simp [Nn, Nat.factorial]; ring
  · rw [G_3_4]; simp
  · rw [G_3_5]; simp
  · rw [G_3_6]; simp
  · rw [mul_comm (Kp 4 μ), G_0_4]; simp
  · rw [mul_comm (Kp 4 μ), G_1_4]; simp
  · rw [mul_comm (Kp 4 μ), G_2_4]; simp
  · rw [mul_comm (Kp 4 μ), G_3_4]; simp
  · rw [G_4_4]; simp [Nn, Nat.factorial]; ring
  · rw [G_4_5]; simp
  · rw [G_4_6]; simp
  · rw [mul_comm (Kp 5 μ), G_0_5]; simp
  · rw [mul_comm (Kp 5 μ), G_1_5]; simp
  · rw [mul_comm (Kp 5 μ), G_2_5]; simp
  · rw [mul_comm (Kp 5 μ), G_3_5]; simp
  · rw [mul_comm (Kp 5 μ), G_4_5]; simp
  · rw [G_5_5]; simp [Nn, Nat.factorial]; ring
  · rw [G_5_6]; simp
  · rw [mul_comm (Kp 6 μ), G_0_6]; simp
  · rw [mul_comm (Kp 6 μ), G_1_6]; simp
  · rw [mul_comm (Kp 6 μ), G_2_6]; simp
  · rw [mul_comm (Kp 6 μ), G_3_6]; simp
  · rw [mul_comm (Kp 6 μ), G_4_6]; simp
  · rw [mul_comm (Kp 6 μ), G_5_6]; simp
  · rw [G_6_6]; simp [Nn, Nat.factorial]; ring

theorem Kp_nf_1 (μ : ℝ) : Kp 1 μ = C (-μ^2) * X ^ 0 + C (μ - 1) * X ^ 1 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_1 (μ : ℝ) (h : μ ≠ 1) : (Kp 1 μ).natDegree = 1 := by
  rw [Kp_nf_1]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_nf_2 (μ : ℝ) : Kp 2 μ = C (-μ^3) * X ^ 0 + C (2*μ^2 - μ - 4) * X ^ 1 + C (2 - μ) * X ^ 2 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_2 (μ : ℝ) (h : μ ≠ 2) : (Kp 2 μ).natDegree = 2 := by
  rw [Kp_nf_2]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_nf_3 (μ : ℝ) : Kp 3 μ = C (-μ^4) * X ^ 0 + C (3*μ^3 - 10*μ - 18) * X ^ 1 + C (-3*μ^2 + 3*μ + 15) * X ^ 2 + C (μ - 3) * X ^ 3 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_3 (μ : ℝ) (h : μ ≠ 3) : (Kp 3 μ).natDegree = 3 := by
  rw [Kp_nf_3]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_nf_4 (μ : ℝ) : Kp 4 μ = C (-μ^5) * X ^ 0 + C (4*μ^4 + 2*μ^3 - 16*μ^2 - 66*μ - 96) * X ^ 1 + C (-6*μ^3 + 49*μ + 104) * X ^ 2 + C (4*μ^2 - 6*μ - 36) * X ^ 3 + C (4 - μ) * X ^ 4 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_4 (μ : ℝ) (h : μ ≠ 4) : (Kp 4 μ).natDegree = 4 := by
  rw [Kp_nf_4]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_nf_5 (μ : ℝ) : Kp 5 μ = C (-μ^6) * X ^ 0 + C (5*μ^5 + 5*μ^4 - 20*μ^3 - 150*μ^2 - 456*μ - 600) * X ^ 1 + C (-10*μ^4 - 10*μ^3 + 95*μ^2 + 470*μ + 770) * X ^ 2 + C (10*μ^3 - 145*μ - 355) * X ^ 3 + C (-5*μ^2 + 10*μ + 70) * X ^ 4 + C (μ - 5) * X ^ 5 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_5 (μ : ℝ) (h : μ ≠ 5) : (Kp 5 μ).natDegree = 5 := by
  rw [Kp_nf_5]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_nf_6 (μ : ℝ) : Kp 6 μ = C (-μ^7) * X ^ 0 + C (6*μ^6 + 9*μ^5 - 20*μ^4 - 270*μ^3 - 1296*μ^2 - 3480*μ - 4320) * X ^ 1 + C (-15*μ^5 - 30*μ^4 + 135*μ^3 + 1260*μ^2 + 4346*μ + 6264) * X ^ 2 + C (20*μ^4 + 30*μ^3 - 330*μ^2 - 1905*μ - 3480) * X ^ 3 + C (-15*μ^3 + 335*μ + 930) * X ^ 4 + C (6*μ^2 - 15*μ - 120) * X ^ 5 + C (6 - μ) * X ^ 6 := by
  unfold Kp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, C_ofNat]
  ring

theorem Kp_natDegree_6 (μ : ℝ) (h : μ ≠ 6) : (Kp 6 μ).natDegree = 6 := by
  rw [Kp_nf_6]
  compute_degree!
  intro h'
  apply h
  linarith

theorem Kp_natDegree (μ : ℝ) (j : ℕ) (hj : j ≤ 6) (h : (j : ℝ) < μ) : (Kp j μ).natDegree = j := by
  have hne : ∀ k : ℕ, (k : ℝ) < μ → μ ≠ k := fun k hk => (ne_of_lt hk).symm
  interval_cases j
  · simp [Kp]
  · exact Kp_natDegree_1 μ (by have := hne 1 h; simpa using this)
  · exact Kp_natDegree_2 μ (by have := hne 2 h; simpa using this)
  · exact Kp_natDegree_3 μ (by have := hne 3 h; simpa using this)
  · exact Kp_natDegree_4 μ (by have := hne 4 h; simpa using this)
  · exact Kp_natDegree_5 μ (by have := hne 5 h; simpa using this)
  · exact Kp_natDegree_6 μ (by have := hne 6 h; simpa using this)

theorem Kp_lc (μ : ℝ) (j : ℕ) (hj : j ≤ 6) (h : (j : ℝ) < μ) : (Kp j μ).leadingCoeff ≠ 0 := by
  rw [Ne, leadingCoeff_eq_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp [Kp]
  · intro h0
    have := Kp_natDegree μ j hj h
    rw [h0, natDegree_zero] at this
    omega

/-- `L₁(q²) = Σ_j c_j² N_j` for `q = Σ_{j<r} c_j K_j`. -/
theorem L1_quad (μ : ℝ) (r : ℕ) (hr : r ≤ 7) (c : ℕ → ℝ) :
    Lp μ ((X - C 1) * ((∑ j ∈ range r, C (c j) * Kp j μ) * (∑ j ∈ range r, C (c j) * Kp j μ))) =
      ∑ j ∈ range r, c j ^ 2 * Nn j μ := by
  rw [Finset.sum_mul_sum, Finset.mul_sum, map_sum]
  have h1 : ∀ i ∈ range r, Lp μ ((X - C 1) * ∑ j ∈ range r, C (c i) * Kp i μ * (C (c j) * Kp j μ)) =
      c i ^ 2 * Nn i μ := by
    intro i hi
    rw [Finset.mul_sum, map_sum]
    have h2 : ∀ j ∈ range r, Lp μ ((X - C 1) * (C (c i) * Kp i μ * (C (c j) * Kp j μ))) =
        c i * c j * (if i = j then Nn j μ else 0) := by
      intro j hj
      rw [show (X - C 1) * (C (c i) * Kp i μ * (C (c j) * Kp j μ)) =
        (c i * c j) • ((X - C 1) * (Kp i μ * Kp j μ)) by rw [smul_eq_C_mul, C_mul]; ring]
      rw [map_smul, smul_eq_mul, G_table μ i j (by have := Finset.mem_range.mp hi; omega)
        (by have := Finset.mem_range.mp hj; omega)]
    rw [Finset.sum_congr rfl h2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hi]
    ring
  rw [Finset.sum_congr rfl h1]

theorem Nn_nonneg (μ : ℝ) (j : ℕ) (h : (j : ℝ) + 1 ≤ μ) : 0 ≤ Nn j μ := by
  unfold Nn
  split_ifs with hj
  · subst hj; simp at h; linarith
  · have h0 : (0 : ℝ) < μ := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    have h1 : 0 ≤ μ - j := by linarith
    have h2 : 0 ≤ μ - j - 1 := by linarith
    positivity

theorem Nn_pos (μ : ℝ) (j : ℕ) (h : (j : ℝ) + 1 < μ) : 0 < Nn j μ := by
  unfold Nn
  split_ifs with hj
  · subst hj; simp at h; linarith
  · have h0 : (0 : ℝ) < μ := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    have h1 : 0 < μ - j := by linarith
    have h2 : 0 < μ - j - 1 := by linarith
    have h3 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    positivity

theorem span_K (μ : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (hμ : (r : ℝ) ≤ μ) (q : ℝ[X])
    (hq : q.degree < r) : ∃ c : ℕ → ℝ, q = ∑ j ∈ range r, C (c j) * Kp j μ := by
  have hqn : q.natDegree ≤ r - 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [degree_eq_natDegree hq0] at hq
      have : q.natDegree < r := by exact_mod_cast hq
      omega
  have := span_family (fun j => Kp j μ) (r - 1)
    (fun j hj => Kp_natDegree μ j (by omega) (by
      have : (j : ℝ) ≤ r - 1 := by
        have h' : j ≤ r - 1 := hj
        have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
        calc (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h'
          _ = r - 1 := this
      linarith))
    (fun j hj => Kp_lc μ j (by omega) (by
      have : (j : ℝ) ≤ r - 1 := by
        have h' : j ≤ r - 1 := hj
        have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
        calc (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h'
          _ = r - 1 := this
      linarith)) q hqn
  rwa [Nat.sub_add_cancel hr1] at this

/-- `L_μ((X − 1) q²) ≥ 0` for `deg q < r ≤ 7`, `μ ≥ r`. -/
theorem L1_nonneg (μ : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (hμ : (r : ℝ) ≤ μ) (q : ℝ[X])
    (hq : q.degree < r) : 0 ≤ Lp μ ((X - C 1) * (q * q)) := by
  obtain ⟨c, hc⟩ := span_K μ r hr1 hr hμ q hq
  rw [hc, L1_quad μ r hr c]
  apply Finset.sum_nonneg
  intro j hj
  have hj' : j < r := Finset.mem_range.mp hj
  have : (j : ℝ) + 1 ≤ μ := by
    have : ((j + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hj'
    push_cast at this; linarith
  exact mul_nonneg (sq_nonneg _) (Nn_nonneg μ j this)

/-- `L_μ((X − 1) q²) > 0` for `q ≠ 0`, `deg q < r ≤ 7`, `μ > r`. -/
theorem L1_pos (μ : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (hμ : (r : ℝ) < μ) (q : ℝ[X])
    (hq0 : q ≠ 0) (hq : q.degree < r) : 0 < Lp μ ((X - C 1) * (q * q)) := by
  obtain ⟨c, hc⟩ := span_K μ r hr1 hr hμ.le q hq
  rw [hc, L1_quad μ r hr c]
  have hex : ∃ j ∈ range r, c j ≠ 0 := by
    by_contra h
    push Not at h
    apply hq0
    rw [hc]
    exact Finset.sum_eq_zero (fun j hj => by rw [h j hj, C_0, zero_mul])
  obtain ⟨j, hj, hcj⟩ := hex
  have hpos : ∀ i ∈ range r, 0 < Nn i μ := by
    intro i hi
    have hi' : i < r := Finset.mem_range.mp hi
    have : ((i + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hi'
    push_cast at this
    exact Nn_pos μ i (by linarith)
  apply Finset.sum_pos' (fun i hi => mul_nonneg (sq_nonneg _) (hpos i hi).le)
  exact ⟨j, hj, mul_pos (by positivity) (hpos j hj)⟩

open Erdos10.E2.RealThreshold in
/-- A finite atomic law given by a `Finset` of nodes. -/
theorem feasible_of_finset {k : ℕ} {μ : ℝ} (s : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hsum : ∑ x ∈ s, w x = 1) (hx : ∀ x ∈ s, 1 ≤ x)
    (hmom : ∀ j ≤ k, ∑ x ∈ s, w x * ff j x = μ ^ j) : Feasible k μ := by
  let e := s.equivFin
  have hconv : ∀ g : ℝ → ℝ, ∑ i : Fin s.card, g (e.symm i).1 = ∑ x ∈ s, g x := by
    intro g
    rw [← Finset.sum_coe_sort s g]
    exact Equiv.sum_comp e.symm (fun x : s => g x.1)
  apply feasible_of_atoms (m := s.card) (fun i => (e.symm i).1) (fun i => w (e.symm i).1)
  · intro i; exact hw _ (e.symm i).2
  · rw [hconv w]; exact hsum
  · intro i; exact hx _ (e.symm i).2
  · intro j hj
    rw [hconv (fun x => w x * ff j x)]
    exact hmom j hj

theorem ff_eq_FF (j : ℕ) (x : ℝ) : RealThreshold.ff j x = (FF j).eval x := by
  rw [FF_eval]; rfl

theorem FF_degree_lt (j n : ℕ) (h : j < n) : (FF j).degree < n := by
  rw [degree_eq_natDegree (FF_monic j).ne_zero, FF_natDegree]; exact_mod_cast h

open Erdos10.E2.RealThreshold in
/-- **Sufficiency, odd `k = 2r − 1 ≤ 13`:** feasible for every `μ ≥ r` (Gauss quadrature). -/
theorem suff_odd (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) (hμ : (r : ℝ) ≤ μ) :
    Feasible (2 * r - 1) μ := by
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hμ0 : 0 < μ := by linarith
  have hpd : PD (Lp μ) r := fun q hq _ => Lp_pd μ hμ0 q hq
  obtain ⟨P, hmon, hdeg, horth⟩ := exists_orth (Lp μ) r hpd
  obtain ⟨_, hroot, hexact, hwpos⟩ := gauss hpd hmon hdeg horth
  apply feasible_of_finset P.roots.toFinset (fun x => Lp μ (Lagrange.basis P.roots.toFinset id x))
  · intro x hx; exact (hwpos x hx).le
  · have := hexact 1 (by rw [degree_one]; exact_mod_cast (by omega : 0 < 2 * r))
    rw [Lp_one] at this
    simpa using this.symm
  · intro x hx
    exact root_ge hpd hmon hdeg horth 1 (fun q hq => L1_nonneg μ r hr1 hr hμ q hq) x (hroot x hx)
  · intro j hj
    have := hexact (FF j) (FF_degree_lt j (2 * r) (by omega))
    rw [Lp_FF] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro x _
    rw [ff_eq_FF]

open Erdos10.E2.RealThreshold in
/-- **Sufficiency, even `k = 2r ≤ 14`:** feasible for every `μ > r` (Gauss–Radau quadrature). -/
theorem suff_even (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) (hμ : (r : ℝ) < μ) :
    Feasible (2 * r) μ := by
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hμ0 : 0 < μ := by linarith
  set L1 : ℝ[X] →ₗ[ℝ] ℝ := (Lp μ).comp (LinearMap.mulLeft ℝ (X - C 1)) with hL1
  have hL1a : ∀ q, L1 q = Lp μ ((X - C 1) * q) := fun q => rfl
  have hpd1 : PD L1 r := fun q hq hqd => by rw [hL1a]; exact L1_pos μ r hr1 hr hμ q hq hqd
  obtain ⟨P, hmon, hdeg, horth⟩ := exists_orth L1 r hpd1
  obtain ⟨_, hroot, hexact, hwpos⟩ := gauss hpd1 hmon hdeg horth
  set s := P.roots.toFinset with hs
  have hgt : ∀ y ∈ s, 1 < y := by
    intro y hy
    apply root_gt hpd1 hmon hdeg horth 1 _ y (hroot y hy)
    intro q hq0 _
    rw [hL1a, show (X - C 1) * ((X - C 1) * (q * q)) = ((X - C 1) * q) * ((X - C 1) * q) by ring]
    exact Lp_pd μ hμ0 _ (mul_ne_zero (X_sub_C_ne_zero 1) hq0)
  set lam : ℝ → ℝ := fun y => L1 (Lagrange.basis s id y) with hlam
  set w0 : ℝ := 1 - ∑ y ∈ s, lam y / (y - 1) with hw0
  have hex2 : ∀ p : ℝ[X], p.natDegree ≤ 2 * r →
      Lp μ p = w0 * p.eval 1 + ∑ y ∈ s, lam y / (y - 1) * p.eval y := by
    intro p hp
    set p1 := p - C (p.eval 1) with hp1
    have hr1root : p1.IsRoot 1 := by simp [p1]
    set pt := p1 /ₘ (X - C 1) with hpt
    have hfac : (X - C 1) * pt = p1 := mul_divByMonic_eq_iff_isRoot.mpr hr1root
    have hptdeg : pt.degree < 2 * r := by
      by_cases hpt0 : pt = 0
      · rw [hpt0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hpt0]
        have h1 : pt.natDegree = p1.natDegree - 1 := by
          rw [hpt, natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C]
        have h2 : p1.natDegree ≤ p.natDegree := by
          rw [hp1]; exact (natDegree_sub_le _ _).trans (by simp)
        have h3 : 1 ≤ p1.natDegree := by
          by_contra h0
          push Not at h0
          apply hpt0
          rw [hpt, divByMonic_eq_zero_iff (monic_X_sub_C 1), degree_X_sub_C]
          exact (degree_le_natDegree).trans_lt (by exact_mod_cast h0)
        exact_mod_cast (by omega : pt.natDegree < 2 * r)
    have hLp : Lp μ p = p.eval 1 + ∑ y ∈ s, lam y * pt.eval y := by
      have : p = (p.eval 1) • (1 : ℝ[X]) + (X - C 1) * pt := by
        rw [hfac, hp1, smul_eq_C_mul, mul_one]; ring
      conv_lhs => rw [this]
      rw [map_add, map_smul, Lp_one, smul_eq_mul, mul_one, ← hL1a, hexact pt hptdeg]
    rw [hLp]
    have hpty : ∀ y ∈ s, pt.eval y = (p.eval y - p.eval 1) / (y - 1) := by
      intro y hy
      have hy1 : y - 1 ≠ 0 := by have := hgt y hy; linarith
      have := congrArg (eval y) hfac
      rw [eval_mul, eval_sub, eval_X, eval_C, hp1, eval_sub, eval_C] at this
      field_simp
      linarith
    rw [Finset.sum_congr rfl (fun y hy => by rw [hpty y hy])]
    rw [hw0, sub_mul, one_mul, Finset.sum_mul]
    have : ∀ y ∈ s, lam y * ((p.eval y - p.eval 1) / (y - 1)) =
        lam y / (y - 1) * p.eval y - lam y / (y - 1) * p.eval 1 := by
      intro y _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    ring
  have h1s : (1 : ℝ) ∉ s := fun h => lt_irrefl _ (hgt 1 h)
  have hP1 : P.eval 1 ≠ 0 := by
    intro h0
    apply h1s
    rw [hs, Multiset.mem_toFinset, mem_roots hmon.ne_zero]
    exact h0
  have hw0pos : 0 < w0 := by
    have := hex2 (P * P) (by
      calc (P * P).natDegree ≤ P.natDegree + P.natDegree := natDegree_mul_le
        _ = 2 * r := by rw [hdeg]; ring)
    have hz : ∑ y ∈ s, lam y / (y - 1) * (P * P).eval y = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      rw [eval_mul, hroot y hy]; ring
    rw [hz, add_zero, eval_mul] at this
    have hpos := Lp_pd μ hμ0 P hmon.ne_zero
    have hsq : 0 < P.eval 1 * P.eval 1 := mul_self_pos.mpr hP1
    rw [this] at hpos
    by_contra hle
    push Not at hle
    nlinarith
  set w : ℝ → ℝ := fun t => if t = 1 then w0 else lam t / (t - 1) with hw
  have hsumw : ∀ g : ℝ → ℝ, ∑ t ∈ insert 1 s, w t * g t =
      w0 * g 1 + ∑ y ∈ s, lam y / (y - 1) * g y := by
    intro g
    rw [Finset.sum_insert h1s]
    congr 1
    · simp [w]
    · apply Finset.sum_congr rfl
      intro y hy
      have : y ≠ 1 := fun h => h1s (h ▸ hy)
      simp [w, this]
  apply feasible_of_finset (insert 1 s) w
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hy
    · simp [w, hw0pos.le]
    · have hy1 : t ≠ 1 := fun h => h1s (h ▸ hy)
      simp only [w, if_neg hy1]
      exact div_nonneg (hwpos t hy).le (by have := hgt t hy; linarith)
  · have := hsumw (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    have h1 := hex2 1 (by simp)
    rw [Lp_one] at h1
    simpa using h1.symm
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hy
    · exact le_rfl
    · exact (hgt t hy).le
  · intro j hj
    rw [show (fun t => w t * ff j t) = fun t => w t * (FF j).eval t from by
      funext t; rw [ff_eq_FF]]
    rw [hsumw (fun t => (FF j).eval t), ← hex2 (FF j) (by rw [FF_natDegree]; exact hj), Lp_FF]

open Erdos10.E2.RealThreshold in
/-- **Proposition 10.24 (ii), real relaxation, odd `k = 2r − 1 ≤ 13`:**
`Feasible (2r − 1) μ ↔ μ ≥ r`. -/
theorem threshold_odd (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) :
    Feasible (2 * r - 1) μ ↔ (r : ℝ) ≤ μ := by
  constructor
  · intro h
    have := necessity_odd r hr1 hr μ h
    have hk : ((2 * r - 1 : ℕ) + 1 : ℝ) / 2 = r := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rwa [hk] at this
  · exact suff_odd r hr1 hr μ

open Erdos10.E2.RealThreshold in
/-- **Proposition 10.24 (ii), real relaxation, even `k = 2r ≤ 14`:**
`Feasible (2r) μ ↔ μ > r`. -/
theorem threshold_even (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) :
    Feasible (2 * r) μ ↔ (r : ℝ) < μ := by
  constructor
  · intro h
    have := necessity_even r hr1 hr μ h
    have hk : ((2 * r : ℕ) : ℝ) / 2 = r := by push_cast; ring
    rwa [hk] at this
  · exact suff_even r hr1 hr μ

open Erdos10.E2.RealThreshold in
/-- **The real threshold for every `k ≤ 14`:** `Feasible k μ ↔ μ ≥ (k+1)/2` for odd `k` and
`Feasible k μ ↔ μ > k/2` for even `k`. -/
theorem real_threshold (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 14) (μ : ℝ) :
    Feasible k μ ↔ (if k % 2 = 1 then ((k : ℝ) + 1) / 2 ≤ μ else (k : ℝ) / 2 < μ) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk2 : k % 2 = 0 := by omega
    rw [if_neg (by omega)]
    have h := threshold_even r (by omega) (by omega) μ
    rw [show 2 * r = k by omega] at h
    rw [h, show (k : ℝ) / 2 = r by rw [hr]; push_cast; ring]
  · rw [if_pos (by omega)]
    have h := threshold_odd (r + 1) (by omega) (by omega) μ
    rw [show 2 * (r + 1) - 1 = k by omega] at h
    rw [h, show ((k : ℝ) + 1) / 2 = ((r + 1 : ℕ) : ℝ) by rw [hr]; push_cast; ring]

end Erdos10.E2.Quadrature
