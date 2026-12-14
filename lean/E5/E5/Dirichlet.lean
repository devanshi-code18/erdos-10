import E5.Lower3
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# `DirichletRecip` from Mathlib's L-series lower bound

`ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`: for a unit `a mod q`,
`Σ_{n ≡ a} Λ(n) n^{−x} ≥ φ(q)^{−1}/(x−1) − C` on `(1, 2]`. If the reciprocals of the primes `ℓ ≡ a`
had bounded finite sums, their tail beyond some `K` would be `< φ(q)^{−1}/4`; with
`log n ≤ (2/(x−1)) n^{(x−1)/2}` the L-series would be at most `G + φ(q)^{−1}/(2(x−1))`, a contradiction
as `x → 1⁺`.
-/

namespace E5

open Real Finset ArithmeticFunction

lemma log_div_rpow_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 1 < x) :
    Real.log n / (n : ℝ) ^ x ≤ 2 / (x - 1) * (1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx1 : 0 < x - 1 := by linarith
  set s := (x - 1) / 2
  have hs : 0 < s := by positivity
  have hlog : Real.log n ≤ 2 / (x - 1) * (n : ℝ) ^ s := by
    have h1 := Real.log_le_self (Real.rpow_nonneg hn0.le s)
    rw [Real.log_rpow hn0] at h1
    have : Real.log n = 2 / (x - 1) * (s * Real.log n) := by simp only [s]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpow : (n : ℝ) ^ s / (n : ℝ) ^ x ≤ 1 / (n : ℝ) := by
    rw [← Real.rpow_sub hn0, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by simp only [s]; linarith)
  calc Real.log n / (n : ℝ) ^ x ≤ 2 / (x - 1) * (n : ℝ) ^ s / (n : ℝ) ^ x :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = 2 / (x - 1) * ((n : ℝ) ^ s / (n : ℝ) ^ x) := by ring
    _ ≤ 2 / (x - 1) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Dirichlet's theorem with divergent reciprocal sum**, derived from Mathlib. -/
theorem dirichletRecip : Lower.DirichletRecip := by
  intro q a hq hcop M N
  haveI : NeZero q := ⟨by omega⟩
  set A : ZMod q := (a : ZMod q)
  have hA : IsUnit A := (ZMod.unitOfCoprime a hcop).isUnit
  by_contra hcon
  push Not at hcon
  -- the reciprocal sum beyond `N` is summable
  set f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = A ∧ N < n then 1 / (n : ℝ) else 0
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [f]; split_ifs <;> positivity
  have hmod : ∀ n : ℕ, (n : ZMod q) = A ↔ n % q = a % q := fun n => ZMod.natCast_eq_natCast_iff' n a q
  have hfs : Summable f := by
    refine summable_of_sum_range_le hf0 (c := M) (fun K => ?_)
    set T := (range K).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = A ∧ N < n)
    have h1 := hcon T
    have hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ % q = a % q ∧ N < ℓ := by
      intro ℓ hℓ
      simp only [T, mem_filter] at hℓ
      exact ⟨hℓ.2.1, (hmod ℓ).1 hℓ.2.2.1, hℓ.2.2.2⟩
    have h2 := h1 hT
    have : ∑ n ∈ range K, f n = ∑ ℓ ∈ T, 1 / (ℓ : ℝ) := by
      simp only [f, T]; rw [sum_filter]
    rw [this]; exact h2.le
  -- choose the tail
  set φq : ℝ := (q.totient : ℝ)⁻¹
  have hφq : 0 < φq := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.2 (by omega))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∑' n, f n - ∑ n ∈ range K, f n < φq / 4 := by
    have ht := hfs.hasSum.tendsto_sum_nat
    have := (Metric.tendsto_atTop.1 ht) (φq / 4) (by positivity)
    obtain ⟨K, hK⟩ := this
    refine ⟨K, ?_⟩
    have := hK K le_rfl
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith
  set ft : ℕ → ℝ := fun n => if K ≤ n then f n else 0
  have hft0 : ∀ n, 0 ≤ ft n := fun n => by simp only [ft]; split_ifs <;> simp [hf0]
  have hfin : Summable (fun n => if K ≤ n then 0 else f n) :=
    summable_of_ne_finset_zero (s := range K) (fun n hn => by
      simp only [mem_range, not_lt] at hn; simp [hn])
  have hfts : Summable ft := by
    refine Summable.of_nonneg_of_le hft0 (fun n => ?_) hfs
    simp only [ft]; split_ifs <;> simp [hf0]
  have hftsum : ∑' n, ft n < φq / 4 := by
    have e : ∀ n, f n = ft n + (if K ≤ n then 0 else f n) := fun n => by
      simp only [ft]; split_ifs <;> simp
    have h1 : ∑' n, f n = ∑' n, ft n + ∑' n, (if K ≤ n then 0 else f n) := by
      rw [← Summable.tsum_add hfts hfin]; exact tsum_congr e
    have h2 : ∑' n, (if K ≤ n then 0 else f n) = ∑ n ∈ range K, f n := by
      rw [tsum_eq_sum (s := range K) (fun n hn => by simp only [mem_range, not_lt] at hn; simp [hn])]
      apply sum_congr rfl; intro n hn; simp only [mem_range] at hn; simp [show ¬ K ≤ n by omega]
    linarith
  -- the comparison function
  set P0 := max N K
  set g : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt.residueClass A n) / n +
    (if n ≤ P0 then (vonMangoldt n : ℝ) / n else 0)
  have hgs : Summable g := by
    refine (vonMangoldt.summable_residueClass_non_primes_div A).add ?_
    exact summable_of_ne_finset_zero (s := range (P0 + 1)) (fun n hn => by
      simp only [mem_range, not_lt] at hn; simp [show ¬ n ≤ P0 by omega])
  set G := ∑' n, g n
  obtain ⟨C', hC'⟩ := vonMangoldt.LSeries_residueClass_lower_bound hA
  have hup : ∀ x : ℝ, 1 < x → ∑' n, vonMangoldt.residueClass A n / (n : ℝ) ^ x ≤
      G + 2 / (x - 1) * (φq / 4) := by
    intro x hx
    have hpt : ∀ n, vonMangoldt.residueClass A n / (n : ℝ) ^ x ≤ g n + 2 / (x - 1) * ft n := by
      intro n
      have hr0 := vonMangoldt.residueClass_nonneg A n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [g, ft, f]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnx : (n : ℝ) ≤ (n : ℝ) ^ x := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn' hx.le
      have hdiv : vonMangoldt.residueClass A n / (n : ℝ) ^ x ≤ vonMangoldt.residueClass A n / n :=
        div_le_div_of_nonneg_left hr0 (by positivity) hnx
      have hg1 : 0 ≤ (if n.Prime then 0 else vonMangoldt.residueClass A n) / (n : ℝ) := by
        split_ifs <;> positivity
      have hg2 : 0 ≤ (if n ≤ P0 then (vonMangoldt n : ℝ) / n else 0) := by
        split_ifs
        · exact div_nonneg vonMangoldt_nonneg (by positivity)
        · exact le_rfl
      have hft := hft0 n
      have hxx : 0 < x - 1 := by linarith
      have hc : 0 ≤ 2 / (x - 1) * ft n := mul_nonneg (by positivity) hft
      by_cases hp : n.Prime
      · by_cases hP : n ≤ P0
        · -- small prime
          have : vonMangoldt.residueClass A n / n ≤ (vonMangoldt n : ℝ) / n :=
            div_le_div_of_nonneg_right (vonMangoldt.residueClass_le A n) (by positivity)
          simp only [g, hP, if_true]
          linarith
        · by_cases hcl : (n : ZMod q) = A
          · -- large prime in the class
            have hres : vonMangoldt.residueClass A n = Real.log n := by
              simp only [vonMangoldt.residueClass, Set.indicator, Set.mem_setOf_eq, hcl, ite_true]
              exact vonMangoldt_apply_prime hp
            have hftn : ft n = 1 / (n : ℝ) := by
              simp only [ft, f]
              rw [if_pos (by omega), if_pos ⟨hp, hcl, by omega⟩]
            rw [hres, hftn]
            have := log_div_rpow_le n hn x hx
            linarith
          · have hres : vonMangoldt.residueClass A n = 0 := by
              simp only [vonMangoldt.residueClass, Set.indicator, Set.mem_setOf_eq, hcl, if_false]
            rw [hres, zero_div]
            linarith
      · simp only [g, hp, if_false]
        linarith
    have hsum2 : Summable (fun n => g n + 2 / (x - 1) * ft n) := hgs.add (hfts.mul_left _)
    calc ∑' n, vonMangoldt.residueClass A n / (n : ℝ) ^ x ≤ ∑' n, (g n + 2 / (x - 1) * ft n) :=
          Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le
            (fun n => div_nonneg (vonMangoldt.residueClass_nonneg A n) (by positivity)) hpt hsum2) hsum2
      _ = G + 2 / (x - 1) * ∑' n, ft n := by rw [Summable.tsum_add hgs (hfts.mul_left _), tsum_mul_left]
      _ ≤ G + 2 / (x - 1) * (φq / 4) := by
          have : 0 < x - 1 := by linarith
          have := mul_le_mul_of_nonneg_left hftsum.le (show (0 : ℝ) ≤ 2 / (x - 1) by positivity)
          linarith
  -- contradiction as `x → 1⁺`
  set B := |G + C'| + 1
  have hB : 0 < B := by positivity
  set x : ℝ := 1 + min 1 (φq / (4 * B))
  have hd : 0 < min 1 (φq / (4 * B)) := lt_min one_pos (by positivity)
  have hx1 : 1 < x := by simp only [x]; linarith
  have hx2 : x ≤ 2 := by simp only [x]; linarith [min_le_left 1 (φq / (4 * B))]
  have hlo := hC' (x := x) ⟨hx1, hx2⟩
  have hhi := hup x hx1
  have hxm : x - 1 = min 1 (φq / (4 * B)) := by simp only [x]; ring
  have key : φq / (2 * (x - 1)) ≤ G + C' := by
    have e : φq / (x - 1) - 2 / (x - 1) * (φq / 4) = φq / (2 * (x - 1)) := by
      field_simp; ring
    linarith
  have hbig : 2 * B ≤ φq / (2 * (x - 1)) := by
    rw [le_div_iff₀ (by positivity), hxm]
    have := min_le_right 1 (φq / (4 * B))
    have h4 : 2 * B * (2 * (φq / (4 * B))) = φq := by field_simp; ring
    nlinarith
  have : G + C' ≤ |G + C'| := le_abs_self _
  linarith

open Classical in
/-- **Proposition 4.8** with only the Brun–Titchmarsh input (Dirichlet now derived). -/
theorem prop_4_8_BT (hBT : Erdos10.BrunTitchmarsh) (b : ℕ) (hb : 4 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      c * (X : ℝ) ^ (1 - 1 / (b : ℝ)) ≤
        (((Icc X (2 * X)).filter (fun n => n % 32 = 31 ∧ ¬ Lower.Rep 2 n)).card : ℝ) :=
  Lower.prop_4_8 hBT dirichletRecip b hb

end E5
