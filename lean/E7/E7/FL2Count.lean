import E7.FL2Asymp

/-!
# E7 / 8.3 conjunct 2, piece P6: counting the failures (Chebyshev step)

For odd failures `n ∈ F_k(X)`:
* if `D_z(n mod P) < 3η`, `n` lies in a "small" class: `|F_small| ≤ |S_small|(X/(2P) + 1)`;
* otherwise `R_z(n) ≥ 4ηN` (box equidistribution), while `R(n)` sees only higher prime powers;
  so either `R(n) > 2ηN` (at most `Σ_F R/(2ηN) ≤ H(2X)/(2η)` such `n`) or `(R − R_z)(n)² ≥ 4η²N²`
  (at most `Var/(4η²N²)` such `n`).
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

lemma RR_nonneg (k L n : ℕ) : 0 ≤ RR k L n := sum_nonneg (fun _ _ => vonMangoldt_nonneg)

lemma sum_failures_RR (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) :
    ∑ n ∈ Erdos10.E1.oddFailures k X, RR k (Erdos10.E1.exponentBoxLength k X) n ≤
      ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) * ∑ m ∈ Icc 1 (2 * X), hp m := by
  set L := Erdos10.E1.exponentBoxLength k X
  have hs4 : ∀ a, 4 * Erdos10.E1.fixedShift k L a ≤ X := fun a =>
    le_trans (Nat.mul_le_mul_left 4 (fixedShift_le k L a)) (box_le k X hk hX)
  have hF : ∀ n ∈ Erdos10.E1.oddFailures k X, X < n ∧ n ≤ 2 * X ∧ Odd n ∧ ¬ Erdos10.E1.oddPrimeRepresented k n := by
    intro n hn
    simp only [Erdos10.E1.oddFailures, mem_filter, mem_Ioc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1, hn.2.2⟩
  calc ∑ n ∈ Erdos10.E1.oddFailures k X, RR k L n
      = ∑ n ∈ Erdos10.E1.oddFailures k X, ∑ a : Fin k → Fin L, hp (n - Erdos10.E1.fixedShift k L a) := by
        apply sum_congr rfl; intro n hn
        obtain ⟨h1, _, h3, h4⟩ := hF n hn
        exact RR_failure_le k L n h4 h3 (fun a => by have := hs4 a; omega)
    _ = ∑ a : Fin k → Fin L, ∑ n ∈ Erdos10.E1.oddFailures k X, hp (n - Erdos10.E1.fixedShift k L a) := sum_comm
    _ ≤ ∑ _a : Fin k → Fin L, ∑ m ∈ Icc 1 (2 * X), hp m := by
        apply sum_le_sum; intro a _
        rw [← sum_image (s := Erdos10.E1.oddFailures k X) (g := fun n => n - Erdos10.E1.fixedShift k L a) (f := hp)
          (fun x hx y hy h => by
            have := hF x hx; have := hF y hy; have := hs4 a; simp only at h; omega)]
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [mem_image] at hm
          obtain ⟨n, hn, rfl⟩ := hm
          have := hF n hn; have := hs4 a
          simp only [mem_Icc]; omega
        · intro m _ _; exact hp_nonneg m
    _ = ((L : ℝ) ^ k) * ∑ m ∈ Icc 1 (2 * X), hp m := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem count_failures (k z X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) (hL : 1 ≤ Erdos10.E1.exponentBoxLength k X)
    (η : ℝ) (hη : 0 < η)
    (hLη : (VV (Qz z))⁻¹ * (k * ordTwo (PP (Qz z)) / Erdos10.E1.exponentBoxLength k X) ≤ η) :
    ((Erdos10.E1.oddFailures k X).card : ℝ) ≤
      ((univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)).card : ℝ) *
          ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) +
        (∑ n ∈ Ioc X (2 * X), (RR k (Erdos10.E1.exponentBoxLength k X) n -
          Rz k z (Erdos10.E1.exponentBoxLength k X) n) ^ 2) /
          (4 * η ^ 2 * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2) +
        (∑ m ∈ Icc 1 (2 * X), hp m) / (2 * η) := by
  set L := Erdos10.E1.exponentBoxLength k X
  set F := Erdos10.E1.oddFailures k X
  set D : ℕ → ℝ := fun n => Dens (Qz z) k (ordTwo (PP (Qz z))) (n : ZMod (PP (Qz z)))
  set N : ℝ := (L : ℝ) ^ k
  have hN : 0 < N := by positivity
  have hs4 : ∀ a, 4 * Erdos10.E1.fixedShift k L a ≤ X := fun a =>
    le_trans (Nat.mul_le_mul_left 4 (fixedShift_le k L a)) (box_le k X hk hX)
  have hF : ∀ n ∈ F, n ∈ Ioc X (2 * X) ∧ Odd n ∧ ¬ Erdos10.E1.oddPrimeRepresented k n := by
    intro n hn
    simp only [F, Erdos10.E1.oddFailures, mem_filter] at hn
    exact ⟨hn.1, hn.2.1, hn.2.2⟩
  set Fs := F.filter (fun n => D n < 3 * η)
  set Fb := F.filter (fun n => ¬ D n < 3 * η)
  set G1 := Fb.filter (fun n => RR k L n ≤ 2 * η * N)
  set G2 := F.filter (fun n => 2 * η * N < RR k L n)
  have hsplit : (F.card : ℝ) = Fs.card + Fb.card := by
    rw [← card_filter_add_card_filter_not (s := F) (p := fun n => D n < 3 * η)]; push_cast; rfl
  -- small classes
  have hFs : (Fs.card : ℝ) ≤
      ((univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)).card : ℝ) *
        ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) := by
    refine le_trans ?_ (count_odd_upper (PP (Qz z)) (Pz_odd z) _ X)
    have : Fs ⊆ (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod (PP (Qz z))) ∈
        univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)) := by
      intro n hn
      simp only [Fs, mem_filter] at hn
      obtain ⟨h1, h2, _⟩ := hF n hn.1
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h1, h2, hn.2⟩
    exact_mod_cast card_le_card this
  -- big classes
  have hFb : Fb ⊆ G1 ∪ G2 := by
    intro n hn
    simp only [mem_union, G1, G2, mem_filter]
    by_cases h : RR k L n ≤ 2 * η * N
    · left; exact ⟨hn, h⟩
    · right; exact ⟨(mem_filter.mp hn).1, lt_of_not_ge h⟩
  have hG2 : (G2.card : ℝ) ≤ (∑ m ∈ Icc 1 (2 * X), hp m) / (2 * η) := by
    have h1 : (G2.card : ℝ) * (2 * η * N) ≤ ∑ n ∈ G2, RR k L n := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro n hn; exact (mem_filter.mp hn).2.le
    have h2 : ∑ n ∈ G2, RR k L n ≤ ∑ n ∈ F, RR k L n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => RR_nonneg k L n)
    have h3 := sum_failures_RR k X hk hX
    rw [le_div_iff₀ (by positivity)]
    have : (G2.card : ℝ) * (2 * η) * N ≤ N * ∑ m ∈ Icc 1 (2 * X), hp m := by nlinarith
    nlinarith
  have hG1 : (G1.card : ℝ) ≤ (∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2) / (4 * η ^ 2 * N ^ 2) := by
    have hpt : ∀ n ∈ G1, 4 * η ^ 2 * N ^ 2 ≤ (RR k L n - Rz k z L n) ^ 2 := by
      intro n hn
      simp only [G1, Fb, mem_filter] at hn
      obtain ⟨⟨hnF, hD⟩, hRR⟩ := hn
      obtain ⟨hI, hodd, _⟩ := hF n hnF
      have hns : ∀ a, Erdos10.E1.fixedShift k L a ≤ n := fun a => by
        have := hs4 a; have := (mem_Ioc.mp hI).1; omega
      have hlow := Rz_lower k z L n hk hL hodd hns
      have hD' : 3 * η ≤ D n := le_of_not_gt hD
      have hRz : 4 * η * N ≤ Rz k z L n := by
        have : 2 * η ≤ Rz k z L n / (2 * N) := by simp only [D] at hD'; linarith
        rw [le_div_iff₀ (by positivity)] at this; linarith
      have hdiff : 2 * η * N ≤ Rz k z L n - RR k L n := by linarith
      have h0 : 0 ≤ 2 * η * N := by positivity
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc (G1.card : ℝ) * (4 * η ^ 2 * N ^ 2) = ∑ _n ∈ G1, 4 * η ^ 2 * N ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ G1, (RR k L n - Rz k z L n) ^ 2 := sum_le_sum hpt
      _ ≤ ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [G1, Fb, mem_filter] at hn
            exact (hF n hn.1.1).1
          · intro _ _ _; positivity
  have hb : (Fb.card : ℝ) ≤ G1.card + G2.card := by
    have := (card_le_card hFb).trans (card_union_le G1 G2)
    exact_mod_cast this
  linarith

end E7.FL2
