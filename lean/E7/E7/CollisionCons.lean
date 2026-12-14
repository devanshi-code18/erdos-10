import E7.Collision

/-!
# E7 / Lemma 8.1, consequences

Paper v23, Lemma 8.1, second sentence: "Consequently `Ex[1_{s≠s'}𝔖(s−s')] = O(1)` and
`τ_k(z) := Σ_{P⁺(q)>z} g(q) min(L, log q)^{−k} + O(1/z) → 0` as `z → ∞`, uniformly in `L`."
The proof uses `Σ_{q≤Y} g(q) = c log Y + O(1)`, which is a named input here (`GMean`).

Definitions (paper §8): `g(q) = Π_{p∣q}(p−2)^{−1}` on odd squarefree `q`;
`𝔖(h) = 2C₂·Σ_{q∣h, q odd squarefree} g(q)`. We drop the constant factor `2C₂` (it is
irrelevant for `O(1)`) and write `S₀(h) = Σ_{q∣h odd squarefree} g(q)`.

Interpretation of `τ_k(z)`: as in its use (bounding `Ex[1_{s≠s'}(𝔖 − 𝔖_z)(s − s')]`), the sum
runs over the moduli that can divide a nonzero difference `s − s'`, i.e. `q ≤ k·2^L`; without this
range the sum diverges for fixed `L` (`Σ g(q) = ∞`). The paper's `+O(1/z)` is dropped (it tends
to `0` anyway). We prove `sup_L τ_k(L, z) → 0`.
Tier T1 modulo `GMean`.
-/

open Finset Real BigOperators Filter

namespace E7.CollisionCons

open E7.Collision

def oddSqfree (q : ℕ) : Prop := Odd q ∧ Squarefree q

instance : DecidablePred oddSqfree := fun q => by unfold oddSqfree; infer_instance

/-- `g(q) = Π_{p∣q}(p − 2)^{−1}` -/
noncomputable def g (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, 1 / ((p : ℝ) - 2)

/-- `F(q) = g(q)·1_{q odd squarefree}` -/
noncomputable def F (q : ℕ) : ℝ := if oddSqfree q then g q else 0

/-- **Named input** (classical; used in the proof of Lemma 8.1):
`Σ_{q ≤ Y, q odd squarefree} g(q) = c log Y + O(1)`. -/
def GMean : Prop :=
  ∃ c C : ℝ, ∀ Y : ℕ, 1 ≤ Y → |∑ q ∈ Icc 1 Y, F q - c * Real.log Y| ≤ C

lemma g_nonneg_of_odd {q : ℕ} (hq : Odd q) : 0 ≤ g q := by
  unfold g
  apply prod_nonneg
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hp3 : 3 ≤ p := by
    rcases hp'.eq_two_or_odd' with h | h
    · subst h; exact absurd (hq.of_dvd_nat hpq) (by decide)
    · have := hp'.two_le
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · interval_cases p; exact absurd h (by decide)
      · exact h3
  have : (3:ℝ) ≤ p := by exact_mod_cast hp3
  apply div_nonneg zero_le_one; linarith

lemma F_nonneg (q : ℕ) : 0 ≤ F q := by
  unfold F; split_ifs with h
  · exact g_nonneg_of_odd h.1
  · exact le_refl _

/-- dyadic blocks carry `O(1)` mass -/
lemma dyadic (h : GMean) : ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, 1 ≤ j → ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), F q ≤ D := by
  obtain ⟨c, C, hC⟩ := h
  refine ⟨|c| * Real.log 3 + 2 * C, ?_, fun j hj => ?_⟩
  · have := hC 1 le_rfl
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have : 0 ≤ C := le_trans (abs_nonneg _) this
    positivity
  set Y := 2 ^ j
  have hY2 : 2 ≤ Y := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h2Y : 2 ^ (j + 1) = 2 * Y := by rw [pow_succ]; ring
  rw [h2Y]
  have hsplit : ∑ q ∈ Ico Y (2 * Y), F q = ∑ q ∈ Icc 1 (2 * Y - 1), F q - ∑ q ∈ Icc 1 (Y - 1), F q := by
    have : Icc 1 (2 * Y - 1) = Icc 1 (Y - 1) ∪ Ico Y (2 * Y) := by
      ext x; simp only [mem_Icc, mem_union, mem_Ico]; omega
    rw [this, sum_union (by rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega)]
    ring
  rw [hsplit]
  have h1 := hC (2 * Y - 1) (by omega)
  have h2 := hC (Y - 1) (by omega)
  have hlog : |c * Real.log ((2 * Y - 1 : ℕ) : ℝ) - c * Real.log ((Y - 1 : ℕ) : ℝ)| ≤ |c| * Real.log 3 := by
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hY1 : (1:ℝ) ≤ ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y - 1)
    have hY3 : ((2 * Y - 1 : ℕ) : ℝ) ≤ 3 * ((Y - 1 : ℕ) : ℝ) := by
      have : 2 * Y - 1 ≤ 3 * (Y - 1) := by omega
      exact_mod_cast this
    have hpos : (0:ℝ) < ((Y - 1 : ℕ) : ℝ) := by linarith
    have hpos2 : (0:ℝ) < ((2 * Y - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * Y - 1 := by omega
      exact_mod_cast this
    rw [← Real.log_div hpos2.ne' hpos.ne']
    have hge : (1:ℝ) ≤ ((2 * Y - 1 : ℕ) : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]; have : Y - 1 ≤ 2 * Y - 1 := by omega
      have : (((Y - 1 : ℕ)) : ℝ) ≤ ((2 * Y - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [abs_of_nonneg (Real.log_nonneg hge)]
    apply Real.log_le_log (by linarith)
    rw [div_le_iff₀ hpos]; linarith
  have := abs_sub_abs_le_abs_sub (∑ q ∈ Icc 1 (2 * Y - 1), F q - c * Real.log ((2 * Y - 1 : ℕ) : ℝ))
    (∑ q ∈ Icc 1 (Y - 1), F q - c * Real.log ((Y - 1 : ℕ) : ℝ))
  have habs := abs_le.mp h1
  have habs2 := abs_le.mp h2
  have habs3 := abs_le.mp hlog
  linarith [habs.1, habs.2, habs2.1, habs2.2, habs3.1, habs3.2]

/-- `Σ_{i∈[a, a+n)} 1/i² ≤ 1/(a−1)` -/
lemma tail_inv_sq (a : ℕ) (ha : 2 ≤ a) : ∀ n, ∑ i ∈ Ico a (a + n), (1:ℝ) / (i : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have har : (2:ℝ) ≤ a := by exact_mod_cast ha
  have key : ∀ n, ∑ i ∈ Ico a (a + n), (1:ℝ) / (i : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) - 1 / ((a : ℝ) + n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) = (a + n) + 1 by ring, sum_Ico_succ_top (by omega)]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (1:ℝ) ≤ a + n - 1 := by linarith
      have hstep : (1:ℝ) / ((a:ℝ) + n) ^ 2 ≤ 1 / ((a:ℝ) + n - 1) - 1 / ((a:ℝ) + n) := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      push_cast
      have e : (a:ℝ) + ((n:ℝ) + 1) - 1 = a + n := by ring
      rw [e]
      linarith
  intro n
  refine (key n).trans ?_
  have : (0:ℝ) ≤ 1 / ((a:ℝ) + n - 1) := by
    apply div_nonneg zero_le_one; linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  linarith

/-- shifted tail: `Σ_{i∈[a, a+n)} 1/(i − c)² ≤ 1/(a − c − 1)` when `a − c ≥ 2` -/
lemma tail_inv_sq' (a : ℕ) (c : ℝ) (ha : 2 ≤ (a : ℝ) - c) :
    ∀ n, ∑ i ∈ Ico a (a + n), (1:ℝ) / ((i : ℝ) - c) ^ 2 ≤ 1 / ((a : ℝ) - c - 1) := by
  have key : ∀ n, ∑ i ∈ Ico a (a + n), (1:ℝ) / ((i : ℝ) - c) ^ 2 ≤
      1 / ((a : ℝ) - c - 1) - 1 / ((a : ℝ) + n - c - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) = (a + n) + 1 by ring, sum_Ico_succ_top (by omega)]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (1:ℝ) ≤ a + n - c - 1 := by linarith
      have hstep : (1:ℝ) / ((a:ℝ) + n - c) ^ 2 ≤ 1 / ((a:ℝ) + n - c - 1) - 1 / ((a:ℝ) + n - c) := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (pow_pos (by linarith) 2) (by nlinarith)]
        nlinarith
      push_cast
      have e : (a:ℝ) + ((n:ℝ) + 1) - c - 1 = a + n - c := by ring
      rw [e]
      linarith
  intro n
  refine (key n).trans ?_
  have : (0:ℝ) ≤ 1 / ((a:ℝ) + n - c - 1) := by
    apply div_nonneg zero_le_one; linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  linarith

/-- the dyadic-mass bound: the only consequence of `GMean` used below; proved unconditionally in
E7/DyadicMass.lean (`dyadic_mass`) -/
def DyadicMass : Prop := ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, 1 ≤ j → ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), F q ≤ D

lemma gmean_dyadicMass (h : GMean) : DyadicMass := dyadic h

/-- dyadic mass: `Σ_{q∈[2^a, 2^b)} F(q) ≤ (b − a)·D` -/
lemma dyadic_range (D : ℝ) (hD : ∀ j : ℕ, 1 ≤ j → ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), F q ≤ D)
    (a b : ℕ) (ha : 1 ≤ a) : ∑ q ∈ Ico (2 ^ a) (2 ^ b), F q ≤ (b - a : ℕ) * D := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ico (2 ^ a) (2 ^ b)) (t := Ico a b) (g := Nat.log 2)]
  · calc ∑ j ∈ Ico a b, ∑ q ∈ (Ico (2 ^ a) (2 ^ b)).filter (fun q => Nat.log 2 q = j), F q
        ≤ ∑ j ∈ Ico a b, D := by
          apply sum_le_sum; intro j hj
          refine le_trans ?_ (hD j (le_trans ha (mem_Ico.mp hj).1))
          apply sum_le_sum_of_subset_of_nonneg
          · intro q hq
            simp only [mem_filter, mem_Ico] at hq ⊢
            have hq0 : q ≠ 0 := by have := Nat.one_le_two_pow (n := a); omega
            rw [← hq.2]
            exact ⟨Nat.pow_log_le_self 2 hq0, Nat.lt_pow_succ_log_self (by norm_num) q⟩
          · intro q _ _; exact F_nonneg q
      _ = (b - a : ℕ) * D := by simp
  · intro q hq
    simp only [mem_Ico] at hq ⊢
    have hq0 : q ≠ 0 := by have := Nat.one_le_two_pow (n := a); omega
    exact ⟨Nat.le_log_of_pow_le (by norm_num) hq.1, Nat.log_lt_of_lt_pow hq0 hq.2⟩

/-- the weighted dyadic sum: for `2^{j₀} ≤ q < N ≤ 2^{L+c}`,
`Σ F(q)/min(L, log₂ q)^k ≤ D/(j₀ − c − 1)` -/
lemma weighted (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ j : ℕ, 1 ≤ j → ∑ q ∈ Ico (2 ^ j) (2 ^ (j + 1)), F q ≤ D)
    (k L c j₀ N : ℕ) (hk : 2 ≤ k) (hj₀ : c + 2 ≤ j₀) (hN : N ≤ 2 ^ (L + c)) :
    ∑ q ∈ Ico (2 ^ j₀) N, F q / (min (L : ℝ) (Real.logb 2 q)) ^ k ≤ D / ((j₀ : ℝ) - c - 1) := by
  have hj₀r : (c : ℝ) + 2 ≤ j₀ := by exact_mod_cast hj₀
  -- pointwise
  have hpt : ∀ q ∈ Ico (2 ^ j₀) N, F q / (min (L : ℝ) (Real.logb 2 q)) ^ k ≤
      F q / ((Nat.log 2 q : ℝ) - c) ^ 2 := by
    intro q hq
    simp only [mem_Ico] at hq
    have hq0 : q ≠ 0 := by have := Nat.one_le_two_pow (n := j₀); omega
    set j := Nat.log 2 q
    have hj1 : j₀ ≤ j := Nat.le_log_of_pow_le (by norm_num) hq.1
    have hj2 : j < L + c := Nat.log_lt_of_lt_pow hq0 (lt_of_lt_of_le hq.2 hN)
    have hjr1 : (j₀ : ℝ) ≤ j := by exact_mod_cast hj1
    have hjr2 : (j : ℝ) + 1 ≤ L + c := by exact_mod_cast hj2
    have hlog : (j : ℝ) ≤ Real.logb 2 q := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hq0)]
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hq0
    have hmin : (j : ℝ) - c ≤ min (L : ℝ) (Real.logb 2 q) :=
      le_min (by linarith) (by linarith [show (0:ℝ) ≤ c from Nat.cast_nonneg c])
    have hjc : (2 : ℝ) ≤ (j : ℝ) - c := by linarith
    apply div_le_div_of_nonneg_left (F_nonneg q) (pow_pos (by linarith) 2)
    calc ((j : ℝ) - c) ^ 2 ≤ ((j : ℝ) - c) ^ k := pow_le_pow_right₀ (by linarith) hk
      _ ≤ (min (L : ℝ) (Real.logb 2 q)) ^ k := pow_le_pow_left₀ (by linarith) hmin k
  refine (sum_le_sum hpt).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ico (2 ^ j₀) N) (t := Ico j₀ (L + c)) (g := Nat.log 2)]
  · calc ∑ j ∈ Ico j₀ (L + c), ∑ q ∈ (Ico (2 ^ j₀) N).filter (fun q => Nat.log 2 q = j),
          F q / ((Nat.log 2 q : ℝ) - c) ^ 2
        ≤ ∑ j ∈ Ico j₀ (L + c), D * (1 / ((j : ℝ) - c) ^ 2) := by
          apply sum_le_sum; intro j hj
          have hjr : (j₀ : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
          have hjc : (0 : ℝ) < ((j : ℝ) - c) ^ 2 := by
            have : (2:ℝ) ≤ (j : ℝ) - c := by linarith
            positivity
          calc ∑ q ∈ (Ico (2 ^ j₀) N).filter (fun q => Nat.log 2 q = j), F q / ((Nat.log 2 q : ℝ) - c) ^ 2
              = ∑ q ∈ (Ico (2 ^ j₀) N).filter (fun q => Nat.log 2 q = j), F q / ((j : ℝ) - c) ^ 2 := by
                apply sum_congr rfl; intro q hq; rw [(mem_filter.mp hq).2]
            _ = (∑ q ∈ (Ico (2 ^ j₀) N).filter (fun q => Nat.log 2 q = j), F q) / ((j : ℝ) - c) ^ 2 := by
                rw [sum_div]
            _ ≤ D / ((j : ℝ) - c) ^ 2 := by
                apply div_le_div_of_nonneg_right _ hjc.le
                refine le_trans ?_ (hD j (by have := (mem_Ico.mp hj).1; omega))
                apply sum_le_sum_of_subset_of_nonneg
                · intro q hq
                  simp only [mem_filter, mem_Ico] at hq ⊢
                  have hq0 : q ≠ 0 := by have := Nat.one_le_two_pow (n := j₀); omega
                  rw [← hq.2]
                  exact ⟨Nat.pow_log_le_self 2 hq0, Nat.lt_pow_succ_log_self (by norm_num) q⟩
                · intro q _ _; exact F_nonneg q
            _ = D * (1 / ((j : ℝ) - c) ^ 2) := by ring
      _ = D * ∑ j ∈ Ico j₀ (L + c), 1 / ((j : ℝ) - c) ^ 2 := by rw [mul_sum]
      _ ≤ D * (1 / ((j₀ : ℝ) - c - 1)) := by
          apply mul_le_mul_of_nonneg_left _ hD0
          rcases Nat.lt_or_ge (L + c) j₀ with h | h
          · rw [Ico_eq_empty (by omega), sum_empty]
            apply div_nonneg zero_le_one; linarith
          · have := tail_inv_sq' j₀ c (by linarith) (L + c - j₀)
            rwa [Nat.add_sub_cancel' h] at this
      _ = D / ((j₀ : ℝ) - c - 1) := by ring
  · intro q hq
    simp only [mem_Ico] at hq ⊢
    have hq0 : q ≠ 0 := by have := Nat.one_le_two_pow (n := j₀); omega
    exact ⟨Nat.le_log_of_pow_le (by norm_num) hq.1, Nat.log_lt_of_lt_pow hq0 (lt_of_lt_of_le hq.2 hN)⟩

/-- `S₀(h) = Σ_{q∣h, q odd squarefree} g(q)` (`𝔖 = 2C₂·S₀`) -/
noncomputable def S0 (h : ℕ) : ℝ := ∑ q ∈ h.divisors, F q

lemma F_one : F 1 = 1 := by
  simp [F, oddSqfree, g, squarefree_one]

lemma F_two : F 2 = 0 := by
  simp [F, oddSqfree]

lemma sh_le {k L : ℕ} {a : Fin k → ℕ} (ha : a ∈ tup k (Ico 1 (L + 1))) : sh a ≤ k * 2 ^ L := by
  simp only [tup, Fintype.mem_piFinset, mem_Ico] at ha
  unfold sh
  calc ∑ i, 2 ^ a i ≤ ∑ _i : Fin k, 2 ^ L :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (by have := ha i; omega)
    _ = k * 2 ^ L := by simp

lemma k_lt (k : ℕ) : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k

/-- **Lemma 8.1, consequence 1** (modulo `GMean`): `Ex[1_{s≠s'} 𝔖(s − s')] = O(1)` uniformly
in `L` (stated for `S₀ = 𝔖/(2C₂)`). -/
theorem expect_bound (hG : DyadicMass) (k : ℕ) (hk : 2 ≤ k) : ∃ C' : ℝ, ∀ L : ℕ, 1 ≤ L →
    (∑ p ∈ (tup k (Ico 1 (L + 1)) ×ˢ tup k (Ico 1 (L + 1))).filter (fun p => sh p.1 ≠ sh p.2),
        S0 ((sh p.1 : ℤ) - sh p.2).natAbs) / (L : ℝ) ^ (2 * k) ≤ C' := by
  obtain ⟨D, hD0, hD⟩ := hG
  obtain ⟨C, hC⟩ := collision k (by omega)
  set Cp := max C 0
  set c := Nat.log 2 k + 1
  refine ⟨1 + Cp * ((c + 1 : ℕ) * D + D), fun L hL => ?_⟩
  set E := Ico 1 (L + 1)
  set P := (tup k E ×ˢ tup k E).filter (fun p => sh p.1 ≠ sh p.2)
  set K := k * 2 ^ L
  set hh : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun p => ((sh p.1 : ℤ) - sh p.2).natAbs
  have hLr : (0:ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hhK : ∀ p ∈ P, hh p ≠ 0 ∧ hh p ≤ K := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    have h1 := sh_le hp.1.1
    have h2 := sh_le hp.1.2
    refine ⟨by simp only [hh]; omega, by simp only [hh]; omega⟩
  -- rewrite S₀ as a sum over q ≤ K
  have hS : ∀ p ∈ P, S0 (hh p) = ∑ q ∈ Icc 1 K, if q ∣ hh p then F q else 0 := by
    intro p hp
    obtain ⟨h0, hK⟩ := hhK p hp
    unfold S0
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hq, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero h0), (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hq).trans hK⟩, hq⟩
    · rintro ⟨-, hq⟩; exact ⟨hq, h0⟩
  have hswap : ∑ p ∈ P, S0 (hh p) = ∑ q ∈ Icc 1 K, F q * ((P.filter (fun p => q ∣ hh p)).card : ℝ) := by
    rw [sum_congr rfl hS, sum_comm]
    apply sum_congr rfl; intro q _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- per-q bound on the proportion
  have hprop1 : ∀ q, ((P.filter (fun p => q ∣ hh p)).card : ℝ) / (L : ℝ) ^ (2 * k) ≤ 1 := by
    intro q
    rw [div_le_one hLr]
    have : (P.filter (fun p => q ∣ hh p)).card ≤ (tup k E ×ˢ tup k E).card :=
      (card_filter_le _ _).trans (card_filter_le _ _)
    rw [card_product, tup_card] at this
    have hE : E.card = L := by simp [E]
    rw [hE] at this
    have h2 : ((L ^ k * L ^ k : ℕ) : ℝ) = (L : ℝ) ^ (2 * k) := by push_cast; ring
    rw [← h2]; exact_mod_cast this
  have hpropq : ∀ q, Odd q → 3 ≤ q → ((P.filter (fun p => q ∣ hh p)).card : ℝ) / (L : ℝ) ^ (2 * k) ≤
      Cp / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
    intro q hq hq3
    have hsub : (P.filter (fun p => q ∣ hh p)).card ≤ coll q k E := by
      unfold coll
      apply card_le_card
      intro p hp
      simp only [P, mem_filter] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      exact Int.natCast_dvd.mpr hp.2
    have hcq := hC q L hq hq3 hL
    have hsubr : ((P.filter (fun p => q ∣ hh p)).card : ℝ) ≤ coll q k E := by exact_mod_cast hsub
    calc ((P.filter (fun p => q ∣ hh p)).card : ℝ) / (L : ℝ) ^ (2 * k) ≤ (coll q k E : ℝ) / (L : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right hsubr hLr.le
      _ ≤ C / (min (L : ℝ) (Real.logb 2 q)) ^ k := hcq
      _ ≤ Cp / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
          apply div_le_div_of_nonneg_right (le_max_left _ _)
          have : 0 ≤ min (L : ℝ) (Real.logb 2 q) := le_min (by positivity)
            (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ q)))
          positivity
  have hCp : 0 ≤ Cp := le_max_right _ _
  rw [hswap, sum_div]
  -- split q = 1, q = 2, q ≥ 3
  have hsplit : Icc 1 K = {1, 2} ∪ Icc 3 K ∨ K < 2 := by
    rcases Nat.lt_or_ge K 2 with h | h
    · right; exact h
    · left; ext q; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
  have hK2 : 2 ≤ K := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    simp only [K]; nlinarith
  have hIcc : Icc 1 K = {1, 2} ∪ Icc 3 K := by
    ext q; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
  rw [hIcc, sum_union (by rw [disjoint_left]; intro x hx hx'; simp at hx hx'; omega)]
  rw [sum_pair (by norm_num), F_two, zero_mul, zero_div, add_zero, F_one, one_mul]
  have hfirst := hprop1 1
  -- q ≥ 3
  have hrest : ∑ q ∈ Icc 3 K, F q * ((P.filter (fun p => q ∣ hh p)).card : ℝ) / (L : ℝ) ^ (2 * k) ≤
      Cp * ∑ q ∈ Icc 3 K, F q / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
    rw [mul_sum]
    apply sum_le_sum; intro q hq
    have hq3 : 3 ≤ q := (mem_Icc.mp hq).1
    by_cases hodd : oddSqfree q
    · rw [mul_div_assoc]
      calc F q * (((P.filter (fun p => q ∣ hh p)).card : ℝ) / (L : ℝ) ^ (2 * k))
          ≤ F q * (Cp / (min (L : ℝ) (Real.logb 2 q)) ^ k) :=
            mul_le_mul_of_nonneg_left (hpropq q hodd.1 hq3) (F_nonneg q)
        _ = Cp * (F q / (min (L : ℝ) (Real.logb 2 q)) ^ k) := by ring
    · have : F q = 0 := by simp [F, hodd]
      rw [this]; simp
  -- the weighted sum over q ≥ 3
  have hW : ∑ q ∈ Icc 3 K, F q / (min (L : ℝ) (Real.logb 2 q)) ^ k ≤ (c + 1 : ℕ) * D + D := by
    have hKc : K + 1 ≤ 2 ^ (L + c) := by
      have := k_lt k
      have : K < 2 ^ (L + c) := by
        simp only [K, c]; rw [pow_add, mul_comm (2 ^ L)]
        exact Nat.mul_lt_mul_of_pos_right this (by positivity)
      omega
    have hsub : Icc 3 K ⊆ Ico (2 ^ 1) (2 ^ (c + 2)) ∪ Ico (2 ^ (c + 2)) (K + 1) := by
      intro q hq; simp only [mem_Icc] at hq; simp only [mem_union, mem_Ico]
      rcases Nat.lt_or_ge q (2 ^ (c + 2)) with h | h
      · left; exact ⟨by norm_num; omega, h⟩
      · right; exact ⟨h, by omega⟩
    have hnn : ∀ q ∈ Ico (2 ^ 1) (2 ^ (c + 2)) ∪ Ico (2 ^ (c + 2)) (K + 1),
        0 ≤ F q / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
      intro q _
      apply div_nonneg (F_nonneg q)
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp
      · have : 0 ≤ min (L : ℝ) (Real.logb 2 q) := le_min (by positivity)
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))
        positivity
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hnn q hq)).trans ?_
    rw [sum_union (by rw [disjoint_left]; intro x hx hx'; simp only [mem_Ico] at hx hx'; omega)]
    apply add_le_add
    · -- small q: the weight is ≤ 1 (q ≥ 3 is the only relevant range; q = 2 has F = 0)
      calc ∑ q ∈ Ico (2 ^ 1) (2 ^ (c + 2)), F q / (min (L : ℝ) (Real.logb 2 q)) ^ k
          ≤ ∑ q ∈ Ico (2 ^ 1) (2 ^ (c + 2)), F q := by
            apply sum_le_sum; intro q hq
            simp only [mem_Ico] at hq
            rcases Nat.lt_or_ge q 3 with h3 | h3
            · have : q = 2 := by norm_num at hq; omega
              subst this; rw [F_two]; simp
            · have hlog : 1 ≤ Real.logb 2 q := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
                norm_num; exact_mod_cast (by omega : 2 ≤ q)
              have hm : 1 ≤ min (L : ℝ) (Real.logb 2 q) := le_min (by exact_mod_cast hL) hlog
              exact div_le_self (F_nonneg q) (one_le_pow₀ hm)
        _ ≤ ((c + 2 - 1 : ℕ) : ℝ) * D := dyadic_range D hD 1 (c + 2) le_rfl
        _ = (c + 1 : ℕ) * D := by congr 2
    · have := weighted D hD0 hD k L c (c + 2) (K + 1) hk le_rfl hKc
      calc _ ≤ D / (((c + 2 : ℕ) : ℝ) - c - 1) := this
        _ = D := by push_cast; ring_nf
  have := mul_le_mul_of_nonneg_left hW hCp
  linarith

/-- the largest prime factor -/
def Pplus (q : ℕ) : ℕ := q.primeFactors.sup id

lemma Pplus_le (q : ℕ) (hq : 1 ≤ q) : Pplus q ≤ q := by
  unfold Pplus
  apply Finset.sup_le
  intro p hp
  exact Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)

/-- **Lemma 8.1, consequence 2** (modulo `GMean`): `τ_k(z) → 0` as `z → ∞`, uniformly in `L`,
where `τ_k(z) = Σ_{q ≤ k2^L odd squarefree, P⁺(q) > z} g(q)·min(L, log q)^{−k}`. -/
theorem tau_tendsto (hG : DyadicMass) (k : ℕ) (hk : 2 ≤ k) : ∀ ε : ℝ, 0 < ε → ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
    ∀ L : ℕ, 1 ≤ L →
      ∑ q ∈ (Icc 1 (k * 2 ^ L)).filter (fun q => oddSqfree q ∧ z < Pplus q),
        g q / (min (L : ℝ) (Real.log q)) ^ k ≤ ε := by
  intro ε hε
  obtain ⟨D, hD0, hD⟩ := hG
  set c := Nat.log 2 k + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  set A := (1 / Real.log 2) ^ k * D
  have hA : 0 ≤ A := by positivity
  set J := c + 2 + ⌈A / ε⌉₊ + 1
  refine ⟨2 ^ J, fun z hz L hL => ?_⟩
  set K := k * 2 ^ L
  set j₀ := Nat.log 2 (z + 1)
  have hj₀ : J ≤ j₀ := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hKc : K + 1 ≤ 2 ^ (L + c) := by
    have := k_lt k
    have : K < 2 ^ (L + c) := by
      simp only [K, c]; rw [pow_add, mul_comm (2 ^ L)]
      exact Nat.mul_lt_mul_of_pos_right this (by positivity)
    omega
  have h2j₀ : 2 ^ j₀ ≤ z + 1 := Nat.pow_log_le_self 2 (by omega)
  -- restrict to [2^{j₀}, K]
  have hsub : (Icc 1 K).filter (fun q => oddSqfree q ∧ z < Pplus q) ⊆ Ico (2 ^ j₀) (K + 1) := by
    intro q hq
    simp only [mem_filter, mem_Icc] at hq
    simp only [mem_Ico]
    have := Pplus_le q hq.1.1
    omega
  have hterm : ∀ q ∈ (Icc 1 K).filter (fun q => oddSqfree q ∧ z < Pplus q),
      g q / (min (L : ℝ) (Real.log q)) ^ k ≤ (1 / Real.log 2) ^ k * (F q / (min (L : ℝ) (Real.logb 2 q)) ^ k) := by
    intro q hq
    simp only [mem_filter, mem_Icc] at hq
    have hFq : F q = g q := by simp [F, hq.2.1]
    rw [hFq]
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq.1.1
    have hq2 : 2 ≤ q := by
      have := Pplus_le q hq.1.1
      have : 1 ≤ z + 1 := by omega
      have h2 : 2 ≤ 2 ^ j₀ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
    have hlb : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) (by linarith)
    have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hm0 : 0 < min (L : ℝ) (Real.logb 2 q) := lt_min (by linarith) hlb
    have hmin : Real.log 2 * min (L : ℝ) (Real.logb 2 q) ≤ min (L : ℝ) (Real.log q) := by
      rw [mul_min_of_nonneg _ _ hlog2.le]
      apply min_le_min
      · nlinarith
      · rw [Real.logb, mul_div_cancel₀ _ hlog2.ne']
    have hg0 : 0 ≤ g q := g_nonneg_of_odd hq.2.1.1
    calc g q / (min (L : ℝ) (Real.log q)) ^ k ≤ g q / (Real.log 2 * min (L : ℝ) (Real.logb 2 q)) ^ k :=
          div_le_div_of_nonneg_left hg0 (by positivity) (pow_le_pow_left₀ (by positivity) hmin k)
      _ = (1 / Real.log 2) ^ k * (g q / (min (L : ℝ) (Real.logb 2 q)) ^ k) := by
          rw [mul_pow, div_pow, one_pow]; field_simp
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hW := weighted D hD0 hD k L c j₀ (K + 1) hk (by omega) hKc
  have hsum : ∑ q ∈ (Icc 1 K).filter (fun q => oddSqfree q ∧ z < Pplus q), F q / (min (L : ℝ) (Real.logb 2 q)) ^ k
      ≤ ∑ q ∈ Ico (2 ^ j₀) (K + 1), F q / (min (L : ℝ) (Real.logb 2 q)) ^ k := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    apply div_nonneg (F_nonneg q)
    simp only [mem_Ico] at hq
    have hq1 : 1 ≤ q := le_trans Nat.one_le_two_pow hq.1
    have : 0 ≤ min (L : ℝ) (Real.logb 2 q) := le_min (by positivity)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq1))
    positivity
  have hj₀r : ((J : ℕ) : ℝ) ≤ j₀ := by exact_mod_cast hj₀
  have hceil : A / ε ≤ ⌈A / ε⌉₊ := Nat.le_ceil _
  have hden : A / ε + 1 ≤ (j₀ : ℝ) - c - 1 := by
    simp only [J] at hj₀r; push_cast at hj₀r; linarith
  have hden0 : 0 < (j₀ : ℝ) - c - 1 := by
    have : 0 ≤ A / ε := div_nonneg hA hε.le
    linarith
  calc (1 / Real.log 2) ^ k * ∑ q ∈ (Icc 1 K).filter (fun q => oddSqfree q ∧ z < Pplus q),
        F q / (min (L : ℝ) (Real.logb 2 q)) ^ k
      ≤ (1 / Real.log 2) ^ k * (D / ((j₀ : ℝ) - c - 1)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hW) (by positivity)
    _ = A / ((j₀ : ℝ) - c - 1) := by simp only [A]; ring
    _ ≤ ε := by
        rw [div_le_iff₀ hden0]
        have : A ≤ ε * (A / ε) := by rw [mul_div_cancel₀ _ hε.ne']
        nlinarith

end E7.CollisionCons
