import E3.MSnatFinal
import E3.TheoremNC

/-!
# Theorem S′ / S″: auxiliary lemmas
-/

namespace E3

open Finset Real

/-- Large primes of order at least `N`: at most `N^{K-1}` hits each, and few of them. -/
lemma sprime_cost_R3 (K N : ℕ) (hK : 1 ≤ K) (r : ℕ → ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (A : ℝ) (hN : 2 ≤ N) (hprod : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * N)) :
    ∑ q ∈ P.filter (fun p : ℕ => (N : ℝ) ^ (4 : ℕ) < p ∧ N ≤ ord2 p), (((box K N).filter (hit q r)).card : ℝ)
      ≤ A * Real.log 2 / (4 * Real.log N) * (N : ℝ) ^ K := by
  set R := P.filter (fun p : ℕ => (N : ℝ) ^ (4 : ℕ) < p ∧ N ≤ ord2 p) with hR
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hterm : ∀ q ∈ R, (((box (m + 1) N).filter (hit q r)).card : ℝ) ≤ (N : ℝ) ^ m := by
    intro q hq
    have hq' := mem_filter.1 hq
    have hqp := (hP q hq'.1).1
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).2 (Ne.symm (hP q hq'.1).2)
    have := card_box_hit_le_of_ord_ge m N q hcop r hq'.2.2
    exact_mod_cast this
  have hcard : (R.card : ℝ) * (4 * Real.log N) ≤ A * N * Real.log 2 := by
    have h1 : ∏ q ∈ R, (q : ℝ) ≤ 2 ^ (A * N) := by
      refine le_trans ?_ hprod
      rw [← Finset.prod_sdiff (show R ⊆ P from filter_subset _ _)]
      have h0 : 0 ≤ ∏ q ∈ R, (q : ℝ) := Finset.prod_nonneg (fun _ _ => by positivity)
      have h1' : 1 ≤ ∏ q ∈ P \ R, (q : ℝ) := by
        have h2 : ∏ _q ∈ P \ R, (1 : ℝ) ≤ ∏ q ∈ P \ R, (q : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun (q : ℕ) hq => by exact_mod_cast (hP q (mem_sdiff.1 hq).1).1.one_lt.le)
        rwa [Finset.prod_const_one] at h2
      nlinarith
    have h2 : ((N : ℝ) ^ (4 : ℕ)) ^ R.card ≤ ∏ q ∈ R, (q : ℝ) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun q hq => (mem_filter.1 hq).2.1.le)
    have h3 := le_trans h2 h1
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)] at h4
    push_cast at h4
    nlinarith
  calc ∑ q ∈ R, (((box (m + 1) N).filter (hit q r)).card : ℝ) ≤ ∑ _q ∈ R, (N : ℝ) ^ m := sum_le_sum hterm
    _ = (R.card : ℝ) * (N : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A * N * Real.log 2 / (4 * Real.log N)) * (N : ℝ) ^ m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ (by positivity)]; exact hcard
    _ = A * Real.log 2 / (4 * Real.log N) * (N : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Heads with orders at most `Z ≥ 4`: `V(S) ≥ e^{-(B+|C|+3)}/(3 log Z)`. -/
lemma heads_Vprod_ge (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - Bm|
        ≤ Cm / Real.log x)
    (S : Finset ℕ) (Z : ℝ) (hZ : 4 ≤ Z) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Z) :
    Real.exp (-(Bm + |Cm| + 3)) / (3 * Real.log Z) ≤ Vprod S := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  set X := Z ^ 3 with hX
  have hX3 : 3 ≤ X := by
    have h1 : 1 ≤ Z ^ 2 := by nlinarith
    have h2 : Z * 1 ≤ Z * Z ^ 2 := mul_le_mul_of_nonneg_left h1 hZ0.le
    have h3 : Z * Z ^ 2 = Z ^ 3 := by ring
    linarith
  have hbig : ((S.filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ (Z + 1) ^ 2 := by
    have hsub : S.filter (fun p : ℕ => X < (p : ℝ)) ⊆ S.filter (fun p => ord2 p ≤ ⌊Z⌋₊) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, Nat.le_floor (hS p hp.1).2.2⟩
    have h1 := card_le_card hsub
    have h2 := card_ord_le_le S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) ⌊Z⌋₊
    have h3 : ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ≤ Z + 1 := by push_cast; linarith [Nat.floor_le hZ0.le]
    have h4 : ((S.filter (fun p : ℕ => X < (p : ℝ))).card : ℝ) ≤ ((⌊Z⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h1.trans h2
    exact h4.trans (pow_le_pow_left₀ (by positivity) h3 2)
  have h1 := Pi_ge Bm Cm hM S X ((Z + 1) ^ 2) hX3 (fun p hp => (hS p hp).1) hbig
  have hZX : 2 * (Z + 1) ^ 2 / X ≤ 1 := by
    rw [div_le_one (by positivity), hX]; nlinarith
  have hlogX : Real.log X = 3 * Real.log Z := by rw [hX, Real.log_pow]; norm_num
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have h3 : Real.exp (-(Real.log (Real.log X) + Bm + |Cm| + 3)) = Real.exp (-(Bm + |Cm| + 3)) / (3 * Real.log Z) := by
    rw [show -(Real.log (Real.log X) + Bm + |Cm| + 3) = -(Bm + |Cm| + 3) - Real.log (Real.log X) by ring,
      Real.exp_sub, Real.exp_log (by rw [hlogX]; positivity), hlogX]
  rw [← h3]
  refine le_trans (Real.exp_le_exp.2 ?_) h1
  linarith

/-- The trivial weight `w = x_∅ = 1`. -/
noncomputable def oneW : SieveWeight := ⟨{∅}, fun _ => 1⟩

lemma oneW_eval {K : ℕ} (t : ℕ → ℕ) (x : Fin K → ℕ) : oneW.eval t x = 1 := by
  simp [SieveWeight.eval, oneW, xS]

lemma xS_empty' {K : ℕ} (t : ℕ → ℕ) (x : Fin K → ℕ) : xS (∅ : Finset ℕ) t x = 1 := by
  simp [xS]

end E3
