import E7.FL2Var2
import E7.Collision

/-!
# E7 / 8.3 conjunct 2, piece P4c: the variance expansion

`Σ_{n∈(X,2X]} (R(n) − R_z(n))² ≤ X Σ_{s≠s'} (𝔖 − ld)(s − s') + ε' X Σ_{s≠s'} 𝔖(s − s')
  + N²(2δX + 4P/V²) + R_k N (log(2X) ψ(2X) + 4X/V²)`,
given the averaged Hardy–Littlewood bound (with slack `ε'`) and the `B`-term lower bound.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

lemma ld_neg (Q : Finset ℕ) (x : ℤ) : ld Q (-x) = ld Q x := by
  unfold ld cpair; simp only [Int.dvd_neg]

/-- the per-shift weight `w_a(n) = Λ(n − s) − Λ_z(n − s)` -/
noncomputable def wt (z s n : ℕ) : ℝ := vonMangoldt (n - s) - Lz z (n - s)

theorem var_le (k z X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) (δ ε' : ℝ) (hδ : 0 ≤ δ)
    (hB : ∀ s s' : ℕ, 4 * s ≤ X → 4 * s' ≤ X → Even s → Even s' →
      (X : ℝ) * ld (Qz z) ((s' : ℤ) - s) - δ * X ≤ ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - s) * Lz z (n - s'))
    (hA : (∑ aa ∈ Erdos10.E1.distinctPairs k (Erdos10.E1.exponentBoxLength k X), ∑ n ∈ Ioc X (2 * X),
        vonMangoldt (n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.1) *
          vonMangoldt (n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.2)) ≤
      (1 + ε') * (X : ℝ) * ∑ aa ∈ Erdos10.E1.distinctPairs k (Erdos10.E1.exponentBoxLength k X),
        Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.1 : ℤ) -
          (Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.2 : ℤ)))
    (R : ℕ) (hR : ∀ v, (E7.Collision.repSet k v).card ≤ R) :
    ∑ n ∈ Ioc X (2 * X), (RR k (Erdos10.E1.exponentBoxLength k X) n - Rz k z (Erdos10.E1.exponentBoxLength k X) n) ^ 2 ≤
      X * ∑ aa ∈ Erdos10.E1.distinctPairs k (Erdos10.E1.exponentBoxLength k X),
          (Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.1 : ℤ) -
            (Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.2 : ℤ)) -
           ld (Qz z) ((Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.1 : ℤ) -
            (Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.2 : ℤ))) +
        ε' * X * ∑ aa ∈ Erdos10.E1.distinctPairs k (Erdos10.E1.exponentBoxLength k X),
          Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.1 : ℤ) -
            (Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) aa.2 : ℤ)) +
        ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 * (2 * δ * X + 4 * (PP (Qz z) : ℝ) / VV (Qz z) ^ 2) +
        R * (Erdos10.E1.exponentBoxLength k X : ℝ) ^ k *
          (Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m + X * (2 / VV (Qz z)) ^ 2) := by
  set L := Erdos10.E1.exponentBoxLength k X
  set sh := Erdos10.E1.fixedShift k L
  have hV : 0 < VV (Qz z) := Vz_pos z
  have hs4 : ∀ a, 4 * sh a ≤ X := fun a => le_trans (Nat.mul_le_mul_left 4 (fixedShift_le k L a)) (box_le k X hk hX)
  have hse : ∀ a, Even (sh a) := fun a => fixedShift_even k L a
  -- expand the square
  have hexp : ∀ n, (RR k L n - Rz k z L n) ^ 2 = ∑ aa : (Fin k → Fin L) × (Fin k → Fin L),
      wt z (sh aa.1) n * wt z (sh aa.2) n := by
    intro n
    unfold RR Rz
    rw [← sum_sub_distrib, sq, sum_mul_sum, ← Finset.sum_product']
    rfl
  simp_rw [hexp]
  rw [sum_comm]
  -- split into the diagonal and the distinct pairs
  rw [← sum_filter_add_sum_filter_not univ (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2)]
  have hdp : univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => ¬ sh aa.1 = sh aa.2) =
      Erdos10.E1.distinctPairs k L := rfl
  rw [hdp]
  -- diagonal part
  set Dbd := Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m + X * (2 / VV (Qz z)) ^ 2
  have hdiag : ∑ aa ∈ univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2),
      ∑ n ∈ Ioc X (2 * X), wt z (sh aa.1) n * wt z (sh aa.2) n ≤ R * (L : ℝ) ^ k * Dbd := by
    have h1 : ∀ aa ∈ univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2),
        ∑ n ∈ Ioc X (2 * X), wt z (sh aa.1) n * wt z (sh aa.2) n ≤ Dbd := by
      intro aa haa
      rw [(mem_filter.mp haa).2]
      have := diag_le z X (sh aa.2) (hs4 aa.2) (hse aa.2)
      calc _ = ∑ n ∈ Ioc X (2 * X), (vonMangoldt (n - sh aa.2) - Lz z (n - sh aa.2)) ^ 2 := by
            apply sum_congr rfl; intro n _; unfold wt; ring
        _ ≤ Dbd := this
    have hcard : ((univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2)).card : ℝ) ≤
        R * (L : ℝ) ^ k := by
      have : (univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2)).card ≤ R * L ^ k := by
        rw [card_eq_sum_card_fiberwise (f := fun aa : (Fin k → Fin L) × (Fin k → Fin L) => aa.1) (t := univ)
          (fun _ _ => mem_coe.mpr (mem_univ _))]
        calc ∑ a ∈ (univ : Finset (Fin k → Fin L)),
              ((univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2)).filter
                (fun aa => aa.1 = a)).card
            ≤ ∑ _a ∈ (univ : Finset (Fin k → Fin L)), R := by
              apply sum_le_sum; intro a _
              refine le_trans ?_ (hR (sh a))
              apply card_le_card_of_injOn (fun aa => fun i => ((aa.2 i : ℕ) + 1))
              · intro aa haa
                rw [mem_coe, mem_filter, mem_filter] at haa
                apply mem_coe.mpr
                apply E7.Collision.mem_repSet
                rw [← haa.2, haa.1.2]; rfl
              · intro aa haa bb hbb h
                rw [mem_coe, mem_filter, mem_filter] at haa hbb
                apply Prod.ext (haa.2.trans hbb.2.symm)
                funext i
                have := congrFun h i
                simp only at this
                exact Fin.ext (by omega)
          _ = R * L ^ k := by simp [mul_comm]
      exact_mod_cast this
    have hD0 : 0 ≤ Dbd := by
      have h0 : 0 ≤ ∑ m ∈ Icc 1 (2 * X), vonMangoldt m := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
      have hl : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by
        have : (4:ℝ) ≤ X := by exact_mod_cast (show 4 ≤ X by omega)
        linarith)
      positivity
    calc _ ≤ ∑ _aa ∈ univ.filter (fun aa : (Fin k → Fin L) × (Fin k → Fin L) => sh aa.1 = sh aa.2), Dbd := sum_le_sum h1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ R * (L : ℝ) ^ k * Dbd := mul_le_mul_of_nonneg_right hcard hD0
  -- distinct pairs
  set E := 2 * δ * X + 4 * (PP (Qz z) : ℝ) / VV (Qz z) ^ 2
  have hE0 : 0 ≤ E := by positivity
  have hpair : ∀ aa ∈ Erdos10.E1.distinctPairs k L, ∑ n ∈ Ioc X (2 * X), wt z (sh aa.1) n * wt z (sh aa.2) n ≤
      ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - sh aa.1) * vonMangoldt (n - sh aa.2) -
        X * ld (Qz z) ((sh aa.1 : ℤ) - sh aa.2) + E := by
    intro aa _
    have hexp2 : ∑ n ∈ Ioc X (2 * X), wt z (sh aa.1) n * wt z (sh aa.2) n =
        ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - sh aa.1) * vonMangoldt (n - sh aa.2) -
        ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - sh aa.1) * Lz z (n - sh aa.2) -
        ∑ n ∈ Ioc X (2 * X), vonMangoldt (n - sh aa.2) * Lz z (n - sh aa.1) +
        ∑ n ∈ Ioc X (2 * X), Lz z (n - sh aa.1) * Lz z (n - sh aa.2) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro n _; unfold wt; ring
    rw [hexp2]
    have h1 := hB (sh aa.1) (sh aa.2) (hs4 aa.1) (hs4 aa.2) (hse aa.1) (hse aa.2)
    have h2 := hB (sh aa.2) (sh aa.1) (hs4 aa.2) (hs4 aa.1) (hse aa.2) (hse aa.1)
    have h3 := C_le z X (sh aa.1) (sh aa.2) (by have := hs4 aa.1; omega) (by have := hs4 aa.2; omega)
      (hse aa.1) (hse aa.2)
    have hsym : ld (Qz z) ((sh aa.2 : ℤ) - sh aa.1) = ld (Qz z) ((sh aa.1 : ℤ) - sh aa.2) := by
      rw [← ld_neg]; ring_nf
    rw [hsym] at h1 h3
    simp only [E]
    linarith
  have hdist : ∑ aa ∈ Erdos10.E1.distinctPairs k L, ∑ n ∈ Ioc X (2 * X), wt z (sh aa.1) n * wt z (sh aa.2) n ≤
      (1 + ε') * (X : ℝ) * ∑ aa ∈ Erdos10.E1.distinctPairs k L,
        Erdos10.E1.fixedSingularSeries ((sh aa.1 : ℤ) - (sh aa.2 : ℤ)) -
      X * ∑ aa ∈ Erdos10.E1.distinctPairs k L, ld (Qz z) ((sh aa.1 : ℤ) - sh aa.2) +
      ((L : ℝ) ^ k) ^ 2 * E := by
    refine (sum_le_sum hpair).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hcd : ((Erdos10.E1.distinctPairs k L).card : ℝ) ≤ ((L : ℝ) ^ k) ^ 2 := by
      have : (Erdos10.E1.distinctPairs k L).card ≤ (L ^ k) ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sq]
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hcd hE0
    linarith
  rw [sum_sub_distrib]
  linarith

end E7.FL2
