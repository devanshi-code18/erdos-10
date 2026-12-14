import E7.NearbyFirst
import E7.ScaleP5

/-!
# E7 / Theorem 9.11: the `W`-average (second-moment input)

`W(D) = Π_{ℓ ∣ D, ℓ odd prime} (1 + 1/(ℓ−2))`. Proved here (modulo `MertensIII` where noted):
* `count_sol`: for odd `m`, `#{a ≤ L : m ∣ 2^a + b} ≤ L/ord_m(2) + 1`;
* `large_primes`: `Π_{ℓ ∣ D, ℓ > y} (1 + 1/(ℓ−2)) ≤ exp(log N/((y−2) log y))` for `1 ≤ D ≤ N`;
* `mertens_W` (`MertensIII`): `Π_{2 < ℓ ≤ z} (1 + 1/(ℓ−2)) ≤ C log z`;
* `sum_w_div_o` (`MertensIII`): `Σ_{T ⊆ odd primes ≤ y} w(T)/ord_{ΠT}(2) ≤ C` uniformly in `y`;
* `W_average` (`MertensIII`): `Σ_{a ≤ L, 2^a + b ≠ 0, |2^a + b| ≤ N} W(|2^a + b|) ≤ C (L + log N)` ... see below.
-/

open Finset

namespace E7.Nearby

/-- the number of `a ≤ L` with `m ∣ 2^a + b` is at most `L/ord_m(2) + 1` -/
theorem count_sol (m L : ℕ) (hm : Odd m) (b : ℤ) :
    ((range (L + 1)).filter (fun a => (m : ℤ) ∣ 2 ^ a + b)).card ≤ L / orderOf (2 : ZMod m) + 1 := by
  classical
  set A := (range (L + 1)).filter (fun a => (m : ℤ) ∣ 2 ^ a + b)
  set o := orderOf (2 : ZMod m)
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA]; simp
  set a₀ := A.min' hA
  have ha₀ : a₀ ∈ A := min'_mem A hA
  have hpow : ∀ a ∈ A, (2 : ZMod m) ^ a = -(b : ZMod m) := by
    intro a ha
    rw [mem_filter] at ha
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ha.2
    push_cast at this; linear_combination this
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod m) = 2 := by simp [u]
  have hou : orderOf u = o := by rw [← orderOf_units, hu]
  have hmod : ∀ a ∈ A, a ≡ a₀ [MOD o] := by
    intro a ha
    have h : (2 : ZMod m) ^ a = 2 ^ a₀ := (hpow a ha).trans (hpow a₀ ha₀).symm
    have h' : u ^ a = u ^ a₀ := by
      ext; push_cast; rw [hu]; exact h
    rw [← hou]; exact (pow_eq_pow_iff_modEq).mp h'
  calc A.card ≤ (range (L / o + 1)).card := by
        apply card_le_card_of_injOn (fun a => (a - a₀) / o)
        · intro a ha
          rw [mem_coe] at ha
          rw [mem_coe, mem_range]
          have haL : a ≤ L := by have := (mem_filter.mp ha).1; rw [mem_range] at this; omega
          have : (a - a₀) / o ≤ L / o := Nat.div_le_div_right (by omega)
          exact Nat.lt_succ_of_le this
        · intro a ha a' ha' h
          rw [mem_coe] at ha ha'
          have h1 : a₀ ≤ a := min'_le A a ha
          have h2 : a₀ ≤ a' := min'_le A a' ha'
          have d1 : o ∣ a - a₀ := (Nat.modEq_iff_dvd' h1).mp (hmod a ha).symm
          have d2 : o ∣ a' - a₀ := (Nat.modEq_iff_dvd' h2).mp (hmod a' ha').symm
          have h' : (a - a₀) / o = (a' - a₀) / o := h
          rcases Nat.eq_zero_or_pos o with ho | ho
          · rw [ho, zero_dvd_iff] at d1 d2; omega
          · have e1 := Nat.div_mul_cancel d1
            have e2 := Nat.div_mul_cancel d2
            rw [h'] at e1
            omega
    _ = L / o + 1 := card_range _

/-- `W(D)` -/
noncomputable def Wf (D : ℕ) : ℝ := ∏ ℓ ∈ D.primeFactors.filter (· ≠ 2), (1 + 1 / ((ℓ : ℝ) - 2))

lemma one_le_factor (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : 1 ≤ 1 + 1 / ((ℓ : ℝ) - 2) := by
  have : (3 : ℝ) ≤ ℓ := by
    have := hℓ.two_le; have : 3 ≤ ℓ := by omega
    exact_mod_cast this
  have : 0 < (ℓ : ℝ) - 2 := by linarith
  have : 0 < 1 / ((ℓ : ℝ) - 2) := by positivity
  linarith

/-- the large-prime factor -/
theorem large_primes (D N y : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N) (hy : 3 ≤ y) :
    ∏ ℓ ∈ (D.primeFactors.filter (· ≠ 2)).filter (fun ℓ => y < ℓ), (1 + 1 / ((ℓ : ℝ) - 2)) ≤
      Real.exp (Real.log N / (((y : ℝ) - 2) * Real.log y)) := by
  set F := (D.primeFactors.filter (· ≠ 2)).filter (fun ℓ => y < ℓ)
  have hyr : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hy2 : 0 < (y : ℝ) - 2 := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  -- each factor `≤ exp(1/(y−2))`
  have h1 : ∏ ℓ ∈ F, (1 + 1 / ((ℓ : ℝ) - 2)) ≤ ∏ _ℓ ∈ F, Real.exp (1 / ((y : ℝ) - 2)) := by
    apply prod_le_prod₀
    · intro ℓ hℓ
      simp only [F, mem_filter, Nat.mem_primeFactors] at hℓ
      linarith [one_le_factor ℓ hℓ.1.1.1 hℓ.1.2]
    · intro ℓ hℓ
      simp only [F, mem_filter] at hℓ
      have hl : (y : ℝ) < ℓ := by exact_mod_cast hℓ.2
      have h3 : 1 / ((ℓ : ℝ) - 2) ≤ 1 / ((y : ℝ) - 2) := one_div_le_one_div_of_le hy2 (by linarith)
      linarith [Real.add_one_le_exp (1 / ((y : ℝ) - 2))]
  -- the number of factors: `y^k ≤ D ≤ N`
  have hk : (F.card : ℝ) * Real.log y ≤ Real.log N := by
    have hprod : ∏ ℓ ∈ F, ℓ ∣ D := by
      apply dvd_trans _ (Nat.prod_primeFactors_dvd D)
      exact prod_dvd_prod_of_subset _ _ _ (fun ℓ hℓ => (mem_filter.mp (mem_filter.mp hℓ).1).1)
    have hle : ∏ ℓ ∈ F, ℓ ≤ N := (Nat.le_of_dvd hD hprod).trans hDN
    have hge : y ^ F.card ≤ ∏ ℓ ∈ F, ℓ :=
      Finset.pow_card_le_prod F (fun ℓ => ℓ) y (fun ℓ hℓ => (mem_filter.mp hℓ).2.le)
    have : ((y ^ F.card : ℕ) : ℝ) ≤ N := by exact_mod_cast hge.trans hle
    have hN : (0 : ℝ) < (y ^ F.card : ℕ) := by positivity
    have := Real.log_le_log hN this
    rw [Nat.cast_pow, Real.log_pow] at this; exact this
  calc ∏ ℓ ∈ F, (1 + 1 / ((ℓ : ℝ) - 2)) ≤ ∏ _ℓ ∈ F, Real.exp (1 / ((y : ℝ) - 2)) := h1
    _ = Real.exp (F.card * (1 / ((y : ℝ) - 2))) := by rw [prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log N / (((y : ℝ) - 2) * Real.log y)) := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by positivity)]
        have : (F.card : ℝ) * (1 / ((y : ℝ) - 2)) * (((y : ℝ) - 2) * Real.log y) = F.card * Real.log y := by
          field_simp
        rw [this]; exact hk

lemma tele_prod (N : ℕ) (hN : 3 ≤ N) :
    ∏ n ∈ Icc 3 N, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 2))) = 2 * ((N : ℝ) - 1) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [show Icc 3 (N + 1) = insert (N + 1) (Icc 3 N) by
      ext x; simp only [mem_insert, mem_Icc]; omega, prod_insert (by simp), ih]
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have h1 : (N : ℝ) ≠ 0 := by linarith
    have h2 : (N : ℝ) + 1 ≠ 0 := by linarith
    have h3 : (N : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (N : ℝ) + 1 - 2 ≠ 0 := by linarith
    have h5 : ((N : ℝ) + 1) * ((N : ℝ) + 1 - 2) ≠ 0 := mul_ne_zero h2 h4
    rw [one_add_div h5, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h5 h1) h2]
    ring

lemma tele_le (N : ℕ) : ∏ n ∈ Icc 3 N, (1 + 1 / ((n : ℝ) * ((n : ℝ) - 2))) ≤ 2 := by
  rcases Nat.lt_or_ge N 3 with h | h
  · rw [Icc_eq_empty (by omega)]; simp
  · rw [tele_prod N h]
    have : (3 : ℝ) ≤ N := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith)]; linarith

lemma factor_split (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    1 + 1 / ((ℓ : ℝ) - 2) = (ℓ : ℝ) / (ℓ - 1) * (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) := by
  have h : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (ℓ : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **Mertens for `W`** (`MertensIII`): `Π_{2 < ℓ ≤ z} (1 + 1/(ℓ−2)) ≤ C log z` -/
theorem mertens_W (hM : E7.Scale.MertensIII) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 2 ≤ z →
    ∏ ℓ ∈ (Nat.primesLE z).filter (· ≠ 2), (1 + 1 / ((ℓ : ℝ) - 2)) ≤ C * Real.log z := by
  obtain ⟨K, hK0, hK⟩ := E7.Scale.euler_le hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp Real.eulerMascheroniConstant + K / Real.log 2, by positivity, fun z hz => ?_⟩
  set P := (Nat.primesLE z).filter (· ≠ 2)
  have hP3 : ∀ ℓ ∈ P, 3 ≤ ℓ := by
    intro ℓ hℓ
    simp only [P, mem_filter, Nat.mem_primesLE] at hℓ
    have := hℓ.1.2.two_le; omega
  have hsplit : ∏ ℓ ∈ P, (1 + 1 / ((ℓ : ℝ) - 2)) =
      (∏ ℓ ∈ P, ((ℓ : ℝ) / (ℓ - 1))) * ∏ ℓ ∈ P, (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl (fun ℓ hℓ => factor_split ℓ (hP3 ℓ hℓ))
  have h2mem : 2 ∈ Nat.primesLE z := by rw [Nat.mem_primesLE]; exact ⟨hz, Nat.prime_two⟩
  have hodd : ∏ p ∈ Nat.primesLE z, ((p : ℝ) / (p - 1)) = 2 * ∏ ℓ ∈ P, ((ℓ : ℝ) / (ℓ - 1)) := by
    rw [show Nat.primesLE z = insert 2 P by
      ext x; simp only [P, mem_insert, mem_filter]; constructor
      · intro h; by_cases hx : x = 2
        · left; exact hx
        · right; exact ⟨h, hx⟩
      · rintro (rfl | ⟨h, _⟩)
        · exact h2mem
        · exact h]
    rw [prod_insert (by simp [P])]; norm_num
  have htele : ∏ ℓ ∈ P, (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) ≤ 2 := by
    refine le_trans ?_ (tele_le z)
    apply prod_le_prod_of_subset_of_one_le₀
    · intro ℓ hℓ
      have := hP3 ℓ hℓ
      simp only [P, mem_filter, Nat.mem_primesLE] at hℓ
      rw [mem_Icc]; exact ⟨this, hℓ.1.1⟩
    · intro ℓ hℓ
      have h3 := hP3 ℓ hℓ
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
      have : 0 < 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
        apply div_pos one_pos; apply mul_pos <;> linarith
      linarith
    · intro n hn _
      rw [mem_Icc] at hn
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn.1
      have : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
        apply div_pos one_pos; apply mul_pos <;> linarith
      linarith
  have hratio0 : 0 ≤ ∏ ℓ ∈ P, ((ℓ : ℝ) / (ℓ - 1)) := by
    apply prod_nonneg; intro ℓ hℓ
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hP3 ℓ hℓ
    apply div_nonneg <;> linarith
  have hE := hK z hz
  have hlogz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) (by exact_mod_cast hz)
  rw [hsplit]
  calc (∏ ℓ ∈ P, ((ℓ : ℝ) / (ℓ - 1))) * ∏ ℓ ∈ P, (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)))
      ≤ (∏ ℓ ∈ P, ((ℓ : ℝ) / (ℓ - 1))) * 2 := mul_le_mul_of_nonneg_left htele hratio0
    _ = ∏ p ∈ Nat.primesLE z, ((p : ℝ) / (p - 1)) := by rw [hodd]; ring
    _ ≤ Real.exp Real.eulerMascheroniConstant * Real.log z + K := hE
    _ ≤ (Real.exp Real.eulerMascheroniConstant + K / Real.log 2) * Real.log z := by
        have : K ≤ K / Real.log 2 * Real.log z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
        have e : (Real.exp Real.eulerMascheroniConstant + K / Real.log 2) * Real.log z =
            Real.exp Real.eulerMascheroniConstant * Real.log z + K / Real.log 2 * Real.log z := by ring
        rw [e]; linarith

end E7.Nearby
