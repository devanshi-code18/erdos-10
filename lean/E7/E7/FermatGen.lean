import E7.FermatM3
import E7.CapCrit

/-!
# E7 / Theorem 10.3, numeric core: the generic bound for `F_s`

`gen_bound` (modulo `ShparlinskiL3`, through 10.1(d)):
`Σ_{q ∣ F_s prime} M₃(q) ≤ (1 + s log 2)/2^{s+1} + ⌊2^s/(s+1)⌋ · c_s`, `c_s = (8(D^{1/3}+1)²+1)/D²`, `D = 2^{s+1}`.
Ingredients: every prime factor is `≡ 1 (mod 2^{s+1})`; at most `2^s/(s+1)` of them; the `j`-th smallest is
`≥ j·2^{s+1}`, so `Σ 1/q ≤ H_k/2^{s+1} ≤ (1 + log k)/2^{s+1}`.
-/

open Finset BigOperators

namespace E7.FermatGen

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit

/-- the Fermat number -/
def F (s : ℕ) : ℕ := 2 ^ (2 ^ s) + 1

lemma F_pos (s : ℕ) : 0 < F s := by unfold F; positivity

lemma dvd_sub_one (q s : ℕ) (hq : q.Prime) (hdvd : q ∣ F s) : 2 ^ (s + 1) ∣ q - 1 := by
  haveI := Fact.mk hq
  rw [← fermat_ordT q s hq hdvd]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact fermat_ne_two q s hdvd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)

lemma q_gt (q s : ℕ) (hq : q.Prime) (hdvd : q ∣ F s) : 2 ^ (s + 1) < q := by
  have h := Nat.le_of_dvd (by have := hq.two_le; omega) (dvd_sub_one q s hq hdvd)
  have := hq.two_le; omega

/-- at most `2^s/(s+1)` prime factors -/
theorem card_pf_le (s : ℕ) : (F s).primeFactors.card ≤ 2 ^ s / (s + 1) := by
  set k := (F s).primeFactors.card
  have hprod : ∏ q ∈ (F s).primeFactors, q ≤ F s :=
    Nat.le_of_dvd (F_pos s) (Nat.prod_primeFactors_dvd _)
  have hlow : (2 ^ (s + 1)) ^ k ≤ ∏ q ∈ (F s).primeFactors, q := by
    calc (2 ^ (s + 1)) ^ k = ∏ _q ∈ (F s).primeFactors, 2 ^ (s + 1) := by rw [prod_const]
      _ ≤ ∏ q ∈ (F s).primeFactors, q :=
          prod_le_prod' (fun q hq => (q_gt q s (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).le)
  have h0 : 2 ^ ((s + 1) * k) ≤ 2 ^ (2 ^ s) + 1 := by rw [pow_mul]; exact hlow.trans hprod
  have h1 : 2 ^ ((s + 1) * k) < 2 ^ (2 ^ s + 1) := by
    have : 2 ≤ 2 ^ (2 ^ s) := Nat.le_self_pow (by positivity) 2
    rw [pow_succ]; omega
  have h2 : (s + 1) * k < 2 ^ s + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
  rw [Nat.le_div_iff_mul_le (by omega)]; linarith

/-- `Σ_{q ∣ F_s} 1/q ≤ (1 + s log 2)/2^{s+1}` -/
theorem sum_inv_pf_le (s : ℕ) :
    ∑ q ∈ (F s).primeFactors, (1 : ℝ) / q ≤ (1 + s * Real.log 2) / 2 ^ (s + 1) := by
  set P := (F s).primeFactors
  set k := P.card
  set D := 2 ^ (s + 1)
  have hD : (0 : ℝ) < D := by positivity
  set e := P.orderEmbOfFin rfl
  have hD1 : 1 < D := Nat.one_lt_two_pow (by omega)
  have hcong : ∀ q ∈ P, q % D = 1 := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hd := dvd_sub_one q s hq' (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨c, hc⟩ := hd
    have : q = D * c + 1 := Nat.eq_add_of_sub_eq hq'.one_lt.le hc
    rw [this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hD1]
  have hmem : ∀ j : Fin k, e j ∈ P := fun j => orderEmbOfFin_mem P rfl j
  have hge : ∀ j : Fin k, ((j : ℕ) + 1) * D ≤ e j := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have := q_gt _ s (Nat.prime_of_mem_primeFactors (hmem ⟨0, hj⟩)) (Nat.dvd_of_mem_primeFactors (hmem ⟨0, hj⟩))
      simp only [zero_add, one_mul]; exact this.le
    | succ j ih =>
      have ih' := ih (by omega)
      have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have c1 := hcong _ (hmem ⟨j, by omega⟩)
      have c2 := hcong _ (hmem ⟨j + 1, hj⟩)
      have hmod : e ⟨j, by omega⟩ ≡ e ⟨j + 1, hj⟩ [MOD D] := by unfold Nat.ModEq; rw [c1, c2]
      have hdv : D ∣ e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hmod
      have hdiff : D ≤ e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ := Nat.le_of_dvd (by omega) hdv
      have h3 : e ⟨j, by omega⟩ + D ≤ e ⟨j + 1, hj⟩ := by omega
      calc (j + 1 + 1) * D = (j + 1) * D + D := by ring
        _ ≤ e ⟨j, by omega⟩ + D := Nat.add_le_add_right ih' D
        _ ≤ e ⟨j + 1, hj⟩ := h3
  have hsum : ∑ q ∈ P, (1 : ℝ) / q = ∑ j : Fin k, (1 : ℝ) / e j := by
    conv_lhs => rw [← image_orderEmbOfFin_univ P rfl]
    rw [sum_image (fun a _ b _ h => e.injective h)]
  rw [hsum]
  have hle : ∑ j : Fin k, (1 : ℝ) / e j ≤ ∑ j : Fin k, (1 : ℝ) / (((j : ℕ) + 1) * D) := by
    apply sum_le_sum; intro j _
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hge j
  have hharm_gen : ∀ n : ℕ, ∑ j ∈ range n, (1 : ℝ) / (((j : ℕ) + 1) * D) = (harmonic n : ℝ) / D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, harmonic_succ]; push_cast; field_simp
  have hharm : ∑ j : Fin k, (1 : ℝ) / (((j : ℕ) + 1) * D) = (harmonic k : ℝ) / D := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1 : ℝ) / (((j : ℕ) + 1) * D)), hharm_gen]
  refine hle.trans (le_of_eq_of_le hharm ?_)
  rw [show ((2 : ℝ) ^ (s + 1)) = (D : ℝ) by simp [D]]
  apply div_le_div_of_nonneg_right _ hD.le
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; simp; positivity
  · refine (harmonic_le_one_add_log k).trans ?_
    have hk : (k : ℝ) ≤ 2 ^ s := by
      have := card_pf_le s
      have : k ≤ 2 ^ s := this.trans (Nat.div_le_self _ _)
      exact_mod_cast this
    have : Real.log k ≤ s * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hk)
    linarith

/-- the per-prime constant `c_s` -/
noncomputable def cS (s : ℕ) : ℝ :=
  (8 * (((2 ^ (s + 1) : ℕ) : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 + 1) / ((2 ^ (s + 1) : ℕ) : ℝ) ^ 2

lemma M3_le_gen (hSV : ShparlinskiL3) (q s : ℕ) (hq : q.Prime) (hdvd : q ∣ F s) :
    M3 q ≤ 1 / q + cS s := by
  haveI := Fact.mk hq
  have hq2 := fermat_ne_two q s hdvd
  have hord := fermat_ordT q s hq hdvd
  have hev : Even (2 ^ (s + 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have htq : tq q = 2 ^ (s + 1) := by unfold tq; rw [hord, if_pos hev]
  have h := capacity_d (q := q) hSV hq2
  rw [htq, hord] at h
  unfold M3; rw [dif_pos hq.ne_zero]
  unfold cS; exact h

/-- **the generic bound** for `Σ_{q ∣ F_s} M₃(q)` -/
theorem gen_bound (hSV : ShparlinskiL3) (s : ℕ) :
    ∑ q ∈ (F s).primeFactors, M3 q ≤ (1 + s * Real.log 2) / 2 ^ (s + 1) + ((2 ^ s / (s + 1) : ℕ) : ℝ) * cS s := by
  have hc0 : 0 ≤ cS s := by unfold cS; positivity
  calc ∑ q ∈ (F s).primeFactors, M3 q ≤ ∑ q ∈ (F s).primeFactors, ((1 : ℝ) / q + cS s) :=
        sum_le_sum (fun q hq => M3_le_gen hSV q s (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
    _ = ∑ q ∈ (F s).primeFactors, (1 : ℝ) / q + (F s).primeFactors.card * cS s := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply add_le_add (sum_inv_pf_le s)
        apply mul_le_mul_of_nonneg_right _ hc0
        exact_mod_cast card_pf_le s

end E7.FermatGen
