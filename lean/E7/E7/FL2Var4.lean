import E7.FL2Var3
import E7.CollisionCons

/-!
# E7 / 8.3 conjunct 2, piece P4d: the averaged singular series and its tail

Bridge from E1's box `(Fin k → Fin L)` to E7's tuples `[1, L]^k` (`E7.Collision.tup`), then
* `sum_sing_le` (input `GMean`): `Σ_{s≠s'} 𝔖(s − s') ≤ C₁ N²`;
* `sum_tail_le` (input `GMean`): `Σ_{s≠s'} Σ_{d ∣ s−s', d ∤ P_z} w(d) ≤ C τ N²` for `z ≥ z₀(τ)`.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance

/-- `ι a = (a_i + 1)_i` -/
def iota {k L : ℕ} (a : Fin k → Fin L) : Fin k → ℕ := fun i => (a i : ℕ) + 1

lemma sh_iota {k L : ℕ} (a : Fin k → Fin L) : E7.Collision.sh (iota a) = Erdos10.E1.fixedShift k L a := rfl

lemma iota_mem {k L : ℕ} (a : Fin k → Fin L) : iota a ∈ E7.Collision.tup k (Ico 1 (L + 1)) := by
  simp only [Fintype.mem_piFinset, mem_Ico, iota]; intro i; have := (a i).isLt; omega

lemma iota_inj {k L : ℕ} : Function.Injective (@iota k L) := by
  intro a b h; funext i; have := congrFun h i; simp only [iota] at this; exact Fin.ext (by omega)

lemma sum_bridge (k L : ℕ) (f : ℤ → ℝ) :
    ∑ aa ∈ Erdos10.E1.distinctPairs k L,
        f ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ)) =
      ∑ p ∈ (E7.Collision.tup k (Ico 1 (L + 1)) ×ˢ E7.Collision.tup k (Ico 1 (L + 1))).filter
        (fun p => E7.Collision.sh p.1 ≠ E7.Collision.sh p.2),
        f ((E7.Collision.sh p.1 : ℤ) - E7.Collision.sh p.2) := by
  apply sum_bij (fun aa _ => (iota aa.1, iota aa.2))
  · intro aa haa
    simp only [Erdos10.E1.distinctPairs, mem_filter, mem_univ, true_and] at haa
    simp only [mem_filter, mem_product, sh_iota]
    exact ⟨⟨iota_mem _, iota_mem _⟩, haa⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (iota_inj h.1) (iota_inj h.2)
  · intro p hp
    simp only [mem_filter, mem_product, Fintype.mem_piFinset, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨(fun i => ⟨p.1 i - 1, by have := h1 i; omega⟩, fun i => ⟨p.2 i - 1, by have := h2 i; omega⟩), ?_, ?_⟩
    · have e1 : iota (fun i => (⟨p.1 i - 1, by have := h1 i; omega⟩ : Fin L)) = p.1 := by
        funext i; simp only [iota]; have := h1 i; omega
      have e2 : iota (fun i => (⟨p.2 i - 1, by have := h2 i; omega⟩ : Fin L)) = p.2 := by
        funext i; simp only [iota]; have := h2 i; omega
      simp only [Erdos10.E1.distinctPairs, mem_filter, mem_univ, true_and]
      rw [← sh_iota, ← sh_iota, e1, e2]; exact h3
    · refine Prod.ext ?_ ?_ <;> funext i <;> simp only [iota]
      · have := h1 i; omega
      · have := h2 i; omega
  · intro aa _; rfl

lemma sing_eq_S0 (h : ℤ) :
    Erdos10.E1.fixedSingularSeries h = 2 * Erdos10.E1.twinConstant * E7.CollisionCons.S0 h.natAbs := by
  unfold Erdos10.E1.fixedSingularSeries E7.CollisionCons.S0 E7.CollisionCons.F
  rw [sum_filter]
  congr 1
  apply sum_congr rfl; intro q _
  unfold E7.CollisionCons.oddSqfree E7.CollisionCons.g ww
  split_ifs
  · apply prod_congr rfl; intro p _; rw [one_div]
  · rfl

lemma sing_nonneg (h : ℤ) : 0 ≤ Erdos10.E1.fixedSingularSeries h := by
  unfold Erdos10.E1.fixedSingularSeries
  apply mul_nonneg (mul_nonneg (by norm_num) twin_nonneg)
  exact sum_nonneg (fun q hq => ww_nonneg' (mem_filter.mp hq).2.1)

/-- **`Σ 𝔖 ≤ C₁ N²`** -/
theorem sum_sing_le (hG : E7.CollisionCons.DyadicMass) (k : ℕ) (hk : 2 ≤ k) : ∃ C₁ : ℝ, ∀ L : ℕ, 1 ≤ L →
    ∑ aa ∈ Erdos10.E1.distinctPairs k L,
      Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ))
      ≤ C₁ * ((L : ℝ) ^ k) ^ 2 := by
  obtain ⟨C', hC'⟩ := E7.CollisionCons.expect_bound hG k hk
  refine ⟨2 * Erdos10.E1.twinConstant * C', fun L hL => ?_⟩
  rw [sum_bridge k L (fun h => Erdos10.E1.fixedSingularSeries h)]
  simp_rw [sing_eq_S0]
  rw [← mul_sum]
  have h1 := hC' L hL
  have hLr : (0:ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  rw [div_le_iff₀ hLr] at h1
  have e : ((L : ℝ) ^ k) ^ 2 = (L : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  calc 2 * Erdos10.E1.twinConstant * ∑ p ∈ (E7.Collision.tup k (Ico 1 (L + 1)) ×ˢ E7.Collision.tup k (Ico 1 (L + 1))).filter
        (fun p => E7.Collision.sh p.1 ≠ E7.Collision.sh p.2), E7.CollisionCons.S0 ((E7.Collision.sh p.1 : ℤ) - E7.Collision.sh p.2).natAbs
      ≤ 2 * Erdos10.E1.twinConstant * (C' * (L : ℝ) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) twin_nonneg)
    _ = _ := by rw [e]; ring

/-- the tail of the singular series beyond `P` -/
noncomputable def Tail (Q : Finset ℕ) (h : ℤ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d => (Odd d ∧ Squarefree d) ∧ ¬ d ∣ PP Q), ww d

lemma Pplus_gt (z d : ℕ) (hd : Odd d ∧ Squarefree d) (hP : ¬ d ∣ PP (Qz z)) : z < E7.CollisionCons.Pplus d := by
  by_contra hle
  push_neg at hle
  apply hP
  rw [← Nat.prod_primeFactors_of_squarefree hd.2]
  unfold PP
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hd.1) (even_iff_two_dvd.2 hpd)
  have hpz : p ≤ z := le_trans (Finset.le_sup (f := id) hp) hle
  simp only [Qz, Erdos10.E1.oddPrimesLE, mem_erase, Nat.primesLE, Nat.primesBelow, mem_filter, mem_range]
  exact ⟨hp2, by omega, hpp⟩

/-- **the tail is small on average** -/
theorem sum_tail_le (hG : E7.CollisionCons.DyadicMass) (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
    ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z → ∀ L : ℕ, 1 ≤ L →
      ∑ aa ∈ Erdos10.E1.distinctPairs k L,
        Tail (Qz z) ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ))
        ≤ C * τ * ((L : ℝ) ^ k) ^ 2 := by
  obtain ⟨C, hC⟩ := E7.Collision.collision k (by omega)
  set Cp := max C 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  refine ⟨Cp, hCp, fun τ hτ => ?_⟩
  obtain ⟨z₀, hz₀⟩ := E7.CollisionCons.tau_tendsto hG k hk τ hτ
  refine ⟨z₀, fun z hz L hL => ?_⟩
  rw [sum_bridge k L (fun h => Tail (Qz z) h)]
  set E := Ico 1 (L + 1)
  set P := (E7.Collision.tup k E ×ˢ E7.Collision.tup k E).filter (fun p => E7.Collision.sh p.1 ≠ E7.Collision.sh p.2)
  set K := k * 2 ^ L
  set hh : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun p => ((E7.Collision.sh p.1 : ℤ) - E7.Collision.sh p.2).natAbs
  set W := (Icc 1 K).filter (fun q => E7.CollisionCons.oddSqfree q ∧ z < E7.CollisionCons.Pplus q)
  have hLr : (0:ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hhK : ∀ p ∈ P, hh p ≠ 0 ∧ hh p ≤ K := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    have h1 := E7.CollisionCons.sh_le hp.1.1
    have h2 := E7.CollisionCons.sh_le hp.1.2
    refine ⟨by simp only [hh]; omega, by simp only [hh]; omega⟩
  -- Tail ≤ Σ_{q ∈ W, q ∣ hh} g q
  have hwg : ∀ d, ww d = E7.CollisionCons.g d := by
    intro d; unfold ww E7.CollisionCons.g; apply prod_congr rfl; intro p _; rw [one_div]
  have hT : ∀ p ∈ P, Tail (Qz z) ((E7.Collision.sh p.1 : ℤ) - E7.Collision.sh p.2) ≤
      ∑ q ∈ W, if q ∣ hh p then E7.CollisionCons.g q else 0 := by
    intro p hp
    obtain ⟨h0, hK⟩ := hhK p hp
    unfold Tail
    simp_rw [hwg]
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      simp only [W, mem_filter, mem_Icc]
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero h0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd.1.1).trans hK⟩, hd.2.1, Pplus_gt z d hd.2.1 hd.2.2⟩, hd.1.1⟩
    · intro q hq _
      simp only [W, mem_filter] at hq
      exact E7.CollisionCons.g_nonneg_of_odd hq.1.2.1.1
  have hswap : ∑ p ∈ P, (∑ q ∈ W, if q ∣ hh p then E7.CollisionCons.g q else 0) =
      ∑ q ∈ W, E7.CollisionCons.g q * ((P.filter (fun p => q ∣ hh p)).card : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl; intro q _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hq3 : ∀ q ∈ W, Odd q ∧ 3 ≤ q := by
    intro q hq
    simp only [W, mem_filter, mem_Icc] at hq
    refine ⟨hq.2.1.1, ?_⟩
    by_contra h
    have : q = 1 := by have := hq.2.1.1; obtain ⟨m, hm⟩ := this; omega
    subst this
    have : E7.CollisionCons.Pplus 1 = 0 := by simp [E7.CollisionCons.Pplus]
    omega
  have hpropq : ∀ q ∈ W, ((P.filter (fun p => q ∣ hh p)).card : ℝ) ≤
      Cp / (min (L : ℝ) (Real.log q)) ^ k * (L : ℝ) ^ (2 * k) := by
    intro q hq
    obtain ⟨hqo, hq3'⟩ := hq3 q hq
    have hsub : (P.filter (fun p => q ∣ hh p)).card ≤ E7.Collision.coll q k E := by
      unfold E7.Collision.coll
      apply card_le_card
      intro p hp
      simp only [P, mem_filter] at hp ⊢
      exact ⟨hp.1.1, Int.natCast_dvd.mpr hp.2⟩
    have hcq := hC q L hqo hq3' hL
    rw [div_le_iff₀ hLr] at hcq
    have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hm0 : 0 < min (L : ℝ) (Real.log q) := lt_min (by exact_mod_cast hL) hlogq
    have hmm : min (L : ℝ) (Real.log q) ≤ min (L : ℝ) (Real.logb 2 q) := by
      apply min_le_min le_rfl
      rw [Real.logb]
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith
    have hsubr : ((P.filter (fun p => q ∣ hh p)).card : ℝ) ≤ E7.Collision.coll q k E := by exact_mod_cast hsub
    calc ((P.filter (fun p => q ∣ hh p)).card : ℝ) ≤ E7.Collision.coll q k E := hsubr
      _ ≤ C / (min (L : ℝ) (Real.logb 2 q)) ^ k * (L : ℝ) ^ (2 * k) := hcq
      _ ≤ Cp / (min (L : ℝ) (Real.log q)) ^ k * (L : ℝ) ^ (2 * k) := by
          apply mul_le_mul_of_nonneg_right _ hLr.le
          calc C / (min (L : ℝ) (Real.logb 2 q)) ^ k ≤ Cp / (min (L : ℝ) (Real.logb 2 q)) ^ k :=
                div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_trans hm0.le hmm) k)
            _ ≤ Cp / (min (L : ℝ) (Real.log q)) ^ k :=
                div_le_div_of_nonneg_left hCp (by positivity) (pow_le_pow_left₀ hm0.le hmm k)
  have htau := hz₀ z hz L hL
  calc ∑ p ∈ P, Tail (Qz z) ((E7.Collision.sh p.1 : ℤ) - E7.Collision.sh p.2)
      ≤ ∑ p ∈ P, (∑ q ∈ W, if q ∣ hh p then E7.CollisionCons.g q else 0) := sum_le_sum hT
    _ = ∑ q ∈ W, E7.CollisionCons.g q * ((P.filter (fun p => q ∣ hh p)).card : ℝ) := hswap
    _ ≤ ∑ q ∈ W, E7.CollisionCons.g q * (Cp / (min (L : ℝ) (Real.log q)) ^ k * (L : ℝ) ^ (2 * k)) := by
        apply sum_le_sum; intro q hq
        exact mul_le_mul_of_nonneg_left (hpropq q hq) (E7.CollisionCons.g_nonneg_of_odd (hq3 q hq).1)
    _ = Cp * (L : ℝ) ^ (2 * k) * ∑ q ∈ W, E7.CollisionCons.g q / (min (L : ℝ) (Real.log q)) ^ k := by
        rw [mul_sum]; apply sum_congr rfl; intro q _; ring
    _ ≤ Cp * (L : ℝ) ^ (2 * k) * τ := mul_le_mul_of_nonneg_left htau (mul_nonneg hCp hLr.le)
    _ = Cp * τ * ((L : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2]; ring

end E7.FL2
