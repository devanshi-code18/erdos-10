import Mathlib

/-!
# E7 / Theorem 10.4 (`thm:barriers-cyclo`): algebraic coverage — piece 1

Paper v23, Theorem 10.4: a `k`-set `A` with least element `a₀` is *algebraically covered* if
`Φ_d(x) ∣ f_A(x) = Σ_{a∈A} x^{a−a₀}` in `ℤ[x]` for some `d ≥ 1`. The density of algebraically covered
sets in `E_k(H)` (`k`-subsets of `[0, H)`) tends to `c₂ = 1`, `c₃ = 1/4`, `c₄ = 3/7`.

This file (piece 1 of the split reported 14 Dec):
* the criterion `Φ_d ∣ f ↔ f(ζ_d) = 0` (`cyclotomic_dvd_iff`);
* `k = 2`: every 2-set is covered (`covered_pair`), hence `c₂ = 1` exactly for every `H ≥ 2`
  (`density_two`);
* `k = 3`, algebraic part: `{a, a+u, a+v}` (`0 < u < v`) is covered iff `3 ∣ (u+v)/gcd(u,v)`
  (`covered_triple_iff`), via the unit-circle lemma (`unit_circle_three`).
The density limits `c₃ = 1/4`, `c₄ = 3/7` are pieces 2–3 (not in this file).
-/

open Polynomial Complex Finset

namespace E7.Cyclo

/-- `f_A = Σ_{a∈A} X^{a − min A}` -/
noncomputable def fA (A : Finset ℕ) (h : A.Nonempty) : ℤ[X] := ∑ a ∈ A, X ^ (a - A.min' h)

/-- `A` is algebraically covered -/
def covered (A : Finset ℕ) : Prop := ∃ h : A.Nonempty, ∃ d : ℕ, 0 < d ∧ cyclotomic d ℤ ∣ fA A h

/-- the primitive `d`-th root of unity `e^{2πi/d}` -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

lemma zeta_prim (d : ℕ) (hd : 0 < d) : IsPrimitiveRoot (zeta d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

/-- **criterion**: `Φ_d ∣ f` in `ℤ[x]` iff `f(ζ_d) = 0` -/
theorem cyclotomic_dvd_iff (d : ℕ) (hd : 0 < d) (f : ℤ[X]) :
    cyclotomic d ℤ ∣ f ↔ aeval (zeta d) f = 0 := by
  have hp := zeta_prim d hd
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul]
    have : aeval (zeta d) (cyclotomic d ℤ) = 0 := by
      have h1 := hp.isRoot_cyclotomic hd
      rw [IsRoot.def] at h1
      rw [aeval_def, ← eval_map, map_cyclotomic]
      exact h1
    rw [this, zero_mul]
  · intro h
    rw [cyclotomic_eq_minpoly hp hd]
    exact minpoly.isIntegrallyClosed_dvd (hp.isIntegral hd) h

lemma norm_zeta_pow (d : ℕ) (hd : 0 < d) (n : ℕ) : ‖zeta d ^ n‖ = 1 := by
  have hp := zeta_prim d hd
  have h1 : ‖zeta d‖ = 1 := by
    have := hp.pow_eq_one
    have h2 : ‖zeta d‖ ^ d = 1 := by rw [← norm_pow, this, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp h2
  rw [norm_pow, h1, one_pow]

/-- **`k = 2`**: `Φ_{2^{v+1}} ∣ 1 + x^t` with `v = ν₂(t)`, `t ≥ 1` -/
theorem cyclo_dvd_pair (t : ℕ) (ht : 0 < t) :
    cyclotomic (2 ^ (t.factorization 2 + 1)) ℤ ∣ 1 + X ^ t := by
  set v := t.factorization 2
  set d := 2 ^ (v + 1)
  have hd : 0 < d := by positivity
  rw [cyclotomic_dvd_iff d hd]
  have hp := zeta_prim d hd
  -- ζ^{2^v} = −1
  have hm1 : zeta d ^ (2 ^ v) = -1 := by
    have h1 : (zeta d ^ (2 ^ v)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 ^ v * 2 = d by simp [d, pow_succ]]; exact hp.pow_eq_one
    have h2 : zeta d ^ (2 ^ v) ≠ 1 := by
      intro h
      have := (hp.pow_eq_one_iff_dvd (2 ^ v)).mp h
      have := Nat.le_of_dvd (by positivity) this
      simp only [d, pow_succ] at this; omega
    have h3 : (zeta d ^ (2 ^ v) - 1) * (zeta d ^ (2 ^ v) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) h2
    · exact eq_neg_of_add_eq_zero_left h
  -- t = 2^v·o, o odd
  obtain ⟨o, ho⟩ : 2 ^ v ∣ t := Nat.ordProj_dvd t 2
  have hodd : ¬ 2 ∣ o := by
    intro h2
    have : 2 ^ (v + 1) ∣ t := by rw [ho, pow_succ]; exact Nat.mul_dvd_mul_left _ h2
    exact (Nat.pow_succ_factorization_not_dvd ht.ne' Nat.prime_two) this
  simp only [map_add, map_one, map_pow, aeval_X]
  rw [ho, pow_mul, hm1, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
  ring

lemma covered_iff_root (A : Finset ℕ) (h : A.Nonempty) :
    covered A ↔ ∃ d : ℕ, 0 < d ∧ aeval (zeta d) (fA A h) = 0 := by
  constructor
  · rintro ⟨_, d, hd, hdvd⟩
    exact ⟨d, hd, (cyclotomic_dvd_iff d hd _).mp hdvd⟩
  · rintro ⟨d, hd, hroot⟩
    exact ⟨h, d, hd, (cyclotomic_dvd_iff d hd _).mpr hroot⟩

/-- `f_{{a,b}} = 1 + X^{b−a}` for `a < b` -/
lemma fA_pair (a b : ℕ) (hab : a < b) (h : ({a, b} : Finset ℕ).Nonempty) :
    fA {a, b} h = 1 + X ^ (b - a) := by
  have hmin : ({a, b} : Finset ℕ).min' h = a := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    apply Finset.le_min'; intro y hy; simp at hy; omega
  unfold fA; rw [hmin, sum_pair hab.ne, Nat.sub_self, pow_zero]

/-- **Theorem 10.4, `k = 2`**: every 2-set is algebraically covered. -/
theorem covered_pair (A : Finset ℕ) (hA : A.card = 2) : covered A := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have hne : ({a, b} : Finset ℕ).Nonempty := by simp
    refine ⟨hne, 2 ^ ((b - a).factorization 2 + 1), by positivity, ?_⟩
    rw [fA_pair a b h hne]; exact cyclo_dvd_pair (b - a) (by omega)
  · have hne : ({a, b} : Finset ℕ).Nonempty := by simp
    have he : ({a, b} : Finset ℕ) = {b, a} := Finset.pair_comm a b
    refine ⟨hne, 2 ^ ((a - b).factorization 2 + 1), by positivity, ?_⟩
    have : fA {a, b} hne = fA {b, a} (by simp) := by simp only [he]
    rw [this, fA_pair b a h]; exact cyclo_dvd_pair (a - b) (by omega)

noncomputable instance : DecidablePred covered := Classical.decPred _

/-- **Theorem 10.4, `c₂ = 1`** (exactly, for every `H`). -/
theorem density_two (H : ℕ) :
    ((powersetCard 2 (range H)).filter covered).card = (powersetCard 2 (range H)).card := by
  rw [filter_true_of_mem (fun A hA => covered_pair A (mem_powersetCard.mp hA).2)]

/-- **unit-circle lemma**: `1 + a + b = 0`, `|a| = |b| = 1` force `a² + a + 1 = 0`, `b = a²` -/
lemma unit_circle_three (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : 1 + a + b = 0) :
    a ^ 2 + a + 1 = 0 ∧ b = a ^ 2 := by
  have hb' : b = -1 - a := by linear_combination h
  have haa : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have hbb : b * (starRingEnd ℂ) b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
  rw [hb', map_sub, map_neg, map_one] at hbb
  have hconj : (starRingEnd ℂ) a = -1 - a := by linear_combination hbb - haa
  rw [hconj] at haa
  have h1 : a ^ 2 + a + 1 = 0 := by linear_combination -haa
  exact ⟨h1, by rw [hb']; linear_combination -h1⟩

/-- the arithmetic step of the `k = 3` characterization -/
lemma nt3 (d u v : ℕ) (hu : 0 < u) (h1 : d ∣ 3 * u) (h2 : ¬ d ∣ u) (h3 : d ∣ 3 * v) (h4 : ¬ d ∣ v)
    (h5 : d ∣ u + v) : 3 ∣ (u + v) / Nat.gcd u v := by
  have h3d : 3 ∣ d := by
    by_contra h
    have hc : Nat.Coprime d 3 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h))
    exact h2 (hc.dvd_of_dvd_mul_left h1)
  obtain ⟨e, rfl⟩ := h3d
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at h1; omega
    · exact h
  have heu : e ∣ u := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  have hev : e ∣ v := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  have hnu : ¬ 3 ∣ u / e := by
    rintro ⟨k, hk⟩; apply h2; refine ⟨k, ?_⟩
    rw [← Nat.div_mul_cancel heu, hk]; ring
  have huv : 3 ∣ (u + v) / e := by
    obtain ⟨k, hk⟩ := h5
    refine ⟨k, ?_⟩; rw [hk, show 3 * e * k = e * (3 * k) by ring, Nat.mul_div_cancel_left _ he0]
  set g := Nat.gcd u v
  have heg : e ∣ g := Nat.dvd_gcd heu hev
  have hguv : g ∣ u + v := Nat.dvd_add (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
  have hsplit : (u + v) / g * (g / e) = (u + v) / e := by
    obtain ⟨m, hm⟩ := hguv
    obtain ⟨n, hn⟩ := heg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left v hu
    calc (u + v) / g * (g / e) = m * n := by
          rw [hm, Nat.mul_div_cancel_left _ hg0, hn, Nat.mul_div_cancel_left _ he0]
      _ = (u + v) / e := by
          rw [hm, hn, mul_assoc, Nat.mul_div_cancel_left _ he0]; ring
  have hng : ¬ 3 ∣ g / e := by
    intro h
    apply hnu
    exact h.trans (Nat.div_dvd_div heg (Nat.gcd_dvd_left u v))
  rw [← hsplit] at huv
  exact ((Nat.Prime.dvd_mul Nat.prime_three).mp huv).resolve_right hng

/-- `f_{{a, a+u, a+v}} = 1 + X^u + X^v` -/
lemma fA_triple (a u v : ℕ) (hu : 0 < u) (huv : u < v) (h : ({a, a + u, a + v} : Finset ℕ).Nonempty) :
    fA {a, a + u, a + v} h = 1 + X ^ u + X ^ v := by
  have hmin : ({a, a + u, a + v} : Finset ℕ).min' h = a := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    apply Finset.le_min'; intro y hy; simp at hy; omega
  unfold fA; rw [hmin]
  rw [sum_insert (by simp; omega), sum_pair (by omega)]
  simp only [Nat.sub_self, pow_zero, Nat.add_sub_cancel_left]
  ring

/-- **Theorem 10.4, `k = 3`, algebraic part**: for `0 < u < v`, the set `{a, a+u, a+v}` is
algebraically covered iff `3 ∣ (u + v)/gcd(u, v)`. -/
theorem covered_triple_iff (a u v : ℕ) (hu : 0 < u) (huv : u < v) :
    covered {a, a + u, a + v} ↔ 3 ∣ (u + v) / Nat.gcd u v := by
  have hne : ({a, a + u, a + v} : Finset ℕ).Nonempty := by simp
  rw [covered_iff_root _ hne, fA_triple a u v hu huv hne]
  simp only [map_add, map_one, map_pow, aeval_X]
  constructor
  · rintro ⟨d, hd, hroot⟩
    have hp := zeta_prim d hd
    obtain ⟨h1, h2⟩ := unit_circle_three _ _ (norm_zeta_pow d hd u) (norm_zeta_pow d hd v) hroot
    set A := zeta d ^ u
    have hA3 : A ^ 3 = 1 := by linear_combination (A - 1) * h1
    have hA1 : A ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    have hA21 : A ^ 2 ≠ 1 := by
      intro h; apply hA1
      calc A = A ^ 3 / A ^ 2 := by field_simp
        _ = 1 := by rw [hA3, h, div_one]
    apply nt3 d u v hu
    · rw [← hp.pow_eq_one_iff_dvd, mul_comm, pow_mul]; exact hA3
    · rw [← hp.pow_eq_one_iff_dvd]; exact hA1
    · rw [← hp.pow_eq_one_iff_dvd, mul_comm, pow_mul, h2, ← pow_mul]
      calc A ^ (2 * 3) = (A ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hA3, one_pow]
    · rw [← hp.pow_eq_one_iff_dvd, h2]; exact hA21
    · rw [← hp.pow_eq_one_iff_dvd, pow_add, h2]
      calc A * A ^ 2 = A ^ 3 := by ring
        _ = 1 := hA3
  · intro h3
    set g := Nat.gcd u v
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left v hu
    refine ⟨3 * g, by positivity, ?_⟩
    have hp := zeta_prim (3 * g) (by positivity)
    have hω : IsPrimitiveRoot (zeta (3 * g) ^ g) 3 := by
      have := hp.pow_of_dvd hg0.ne' (dvd_mul_left g 3)
      rwa [Nat.mul_div_cancel _ hg0] at this
    set ω := zeta (3 * g) ^ g
    have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
    have hsum : 1 + ω + ω ^ 2 = 0 := by
      have := hω.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    set u' := u / g
    set v' := v / g
    have hu' : u = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
    have hv' : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
    have hcop : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hg0
    have h3' : 3 ∣ u' + v' := by
      have : (u + v) / g = u' + v' := by
        rw [hu', hv', ← mul_add, Nat.mul_div_cancel_left _ hg0]
      rwa [this] at h3
    have hnu : ¬ 3 ∣ u' := by
      intro h
      have hv3 : 3 ∣ v' := (Nat.dvd_add_right h).mp h3'
      have := Nat.dvd_gcd h hv3
      rw [hcop.gcd_eq_one] at this; norm_num at this
    have hpowu : zeta (3 * g) ^ u = ω ^ (u' % 3) := by
      rw [hu', pow_mul]; conv_lhs => rw [← Nat.mod_add_div u' 3]
      rw [pow_add, pow_mul, hω3, one_pow, mul_one]
    have hpowv : zeta (3 * g) ^ v = ω ^ (v' % 3) := by
      rw [hv', pow_mul]; conv_lhs => rw [← Nat.mod_add_div v' 3]
      rw [pow_add, pow_mul, hω3, one_pow, mul_one]
    rw [hpowu, hpowv]
    have hmod : (u' % 3 = 1 ∧ v' % 3 = 2) ∨ (u' % 3 = 2 ∧ v' % 3 = 1) := by omega
    rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, pow_one]; exact hsum
    · rw [h1, h2, pow_one]; linear_combination hsum

end E7.Cyclo
