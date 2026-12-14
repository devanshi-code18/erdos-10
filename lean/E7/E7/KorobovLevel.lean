import E7.Korobov

/-!
# E7 / Lemma 10.10 (`lem:barriers-korobov`), consequence: level of distribution

Paper v23, Lemma 10.10, second statement: for `K` independent uniform exponents in `[0, H)` and
`S = Σ_i 2^{a_i}`, the distribution of `S` modulo `m` is uniform up to a relative error `o(1)` for
all `m` with `ord_{m'}(2) ≥ H` for the relevant divisors `m'` and `m ≤ H^{2−2/K−ε}`
("Korobov's bound gives level of distribution at least `H^{2−2/K−ε}`").

Formalized (`korobov_level`): for fixed `K ≥ 3` and `ε > 0`, `sup |m·Pr(S ≡ r mod m) − 1| → 0`
as `H → ∞`, the sup over odd `m ≤ H^{2−2/K−ε}` such that every divisor `m' > 1` of `m` has
`ord_{m'}(2) ≥ H`, and over all residues `r`. (For `K ≤ 2` the range `m ≤ H^{2−2/K−ε}` is
`m ≤ H^{1−ε}` or empty; the paper's use is `K ≥ 3`.) Tier T1, kernel.
-/

open Finset Complex BigOperators E7.Char E7.Korobov Filter

namespace E7.KorobovLevel

/-- `U(t) = Σ_{a<H} e(t2^a/m)` -/
noncomputable def U (m H : ℕ) (t : ℤ) : ℂ := ∑ a ∈ range H, ee (t * 2 ^ a / m)

/-- the number of exponent tuples `a ∈ [0,H)^K` with `Σ 2^{a_i} ≡ r (mod m)` -/
def count (m H K : ℕ) (r : ℤ) : ℕ :=
  (univ.filter (fun p : Fin K → Fin H => (m : ℤ) ∣ (∑ i, (2 : ℤ) ^ (p i : ℕ)) - r)).card

lemma ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ee_add, ih]

/-- Fourier identity: `m·count(r) = Σ_{t<m} U(t)^K e(−tr/m)` -/
lemma fourier (m H K : ℕ) (hm : 0 < m) (r : ℤ) :
    (m : ℂ) * count m H K r = ∑ t ∈ range m, U m H t ^ K * ee (-(t * r / m)) := by
  have hU : ∀ t : ℕ, U m H t ^ K = ∑ p : Fin K → Fin H, ee (t * (∑ i, (2:ℤ) ^ (p i : ℕ) : ℤ) / m) := by
    intro t
    unfold U
    rw [← Fin.sum_univ_eq_sum_range (fun a => ee (((t:ℤ):ℝ) * 2 ^ a / m)), Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro p _
    rw [← ee_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  simp_rw [hU, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ p : Fin K → Fin H, ∑ t ∈ range m, ee (t * (∑ i, (2:ℤ) ^ (p i : ℕ) : ℤ) / m) * ee (-(t * r / m)) =
      if (m : ℤ) ∣ (∑ i, (2 : ℤ) ^ (p i : ℕ)) - r then (m : ℂ) else 0 := by
    intro p
    rw [← sum_ee_int m hm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← ee_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- `U` depends only on `t/m`: `U_m(t) = U_{m/g}(t/g)` -/
lemma U_reduce (m H : ℕ) (t g : ℕ) (hg : g ∣ t) (hgm : g ∣ m) (hg0 : 0 < g) (hm : 0 < m) :
    U m H t = U (m / g) H ((t / g : ℕ) : ℤ) := by
  unfold U
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  obtain ⟨t', rfl⟩ := hg
  obtain ⟨m', rfl⟩ := hgm
  have hm' : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · subst h; simp at hm
    · exact h
  rw [Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0]
  push_cast
  have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have : (m' : ℝ) ≠ 0 := by exact_mod_cast hm'.ne'
  field_simp

lemma ordT_le (m : ℕ) (hm : 0 < m) : ordT m ≤ m := by
  haveI : NeZero m := ⟨hm.ne'⟩
  unfold ordT
  calc orderOf (2 : ZMod m) ≤ Fintype.card (ZMod m) := orderOf_le_card_univ
    _ = m := ZMod.card m

/-- the pointwise bound `|U(t)| ≤ (2 + log m)√m` for `1 ≤ t < m` -/
lemma norm_U_le (m H : ℕ) (hm : Odd m) (hdiv : ∀ m' : ℕ, m' ∣ m → 1 < m' → H ≤ ordT m')
    (t : ℕ) (ht1 : 1 ≤ t) (htm : t < m) : ‖U m H t‖ ≤ (2 + Real.log m) * Real.sqrt m := by
  have hm0 : 0 < m := hm.pos
  set g := Nat.gcd t m
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ht1
  have hgt : g ≤ t := Nat.le_of_dvd ht1 (Nat.gcd_dvd_left t m)
  set m' := m / g
  have hm'1 : 1 < m' := by
    have h1 : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right t m)
    by_contra h
    have : m' ≤ 1 := by omega
    have : m ≤ g := by nlinarith
    omega
  have hm'm : m' ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t m)
  have hm'le : m' ≤ m := Nat.le_of_dvd hm0 hm'm
  have hm'odd : Odd m' := hm.of_dvd_nat hm'm
  have hcop : Nat.Coprime (t / g) m' := Nat.coprime_div_gcd_div_gcd hg0
  have hcopZ : IsCoprime ((t / g : ℕ) : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  rw [U_reduce m H t g (Nat.gcd_dvd_left t m) (Nat.gcd_dvd_right t m) hg0 hm0]
  have hK := korobov m' hm'odd _ hcopZ H
  have hT' := hdiv m' hm'm hm'1
  have hTpos := ordT_pos hm'odd
  have hdivle : H / ordT m' ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hTpos]; nlinarith
  have hlogT : Real.log (ordT m') ≤ Real.log m := by
    apply Real.log_le_log (by exact_mod_cast hTpos)
    exact_mod_cast (ordT_le m' (by omega)).trans hm'le
  have hsq : Real.sqrt m' ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hm'le)
  have hdivr : ((H / ordT m' : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hdivle
  have hlog0 : 0 ≤ Real.log (ordT m') := Real.log_nonneg (by exact_mod_cast hTpos)
  unfold U at hK ⊢
  calc _ ≤ ((H / ordT m' : ℕ) + 1 + Real.log (ordT m')) * Real.sqrt m' := hK
    _ ≤ (2 + Real.log m) * Real.sqrt m := by
        apply mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _)
        have := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm0)
        linarith

/-- Parseval: `Σ_{t<m} |U(t)|² = mH` when `ord_m(2) ≥ H` -/
lemma sum_normSq_U (m H : ℕ) (hm : Odd m) (hH : H ≤ ordT m) :
    ∑ t ∈ range m, ‖U m H t‖ ^ 2 = m * H := by
  have hm0 : 0 < m := hm.pos
  have key : ∑ t ∈ range m, ((‖U m H t‖ ^ 2 : ℝ) : ℂ) = (m * H : ℂ) := by
    have e1 : ∀ t : ℕ, ((‖U m H t‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ range H, ∑ a' ∈ range H, ee ((t : ℝ) * ((2 ^ a - 2 ^ a' : ℤ) : ℝ) / m) := by
      intro t
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold U
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro a' _
      rw [← ee_neg, ← ee_add]
      congr 1
      push_cast
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ a ∈ range H, ∑ t ∈ range m, ∑ a' ∈ range H,
        ee ((t : ℝ) * ((2 ^ a - 2 ^ a' : ℤ) : ℝ) / m) = m := by
      intro a ha
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single a]
      · rw [sum_ee_int m hm0, if_pos (by simp)]
      · intro a' ha' hne
        rw [sum_ee_int m hm0, if_neg]
        intro hd
        exact hne (pow_inj hm ((mem_range.mp ha').trans_le hH) ((mem_range.mp ha).trans_le hH) (by
          have := dvd_neg.mpr hd; simpa using this))
      · intro h'; exact absurd ha h'
    rw [Finset.sum_congr rfl e2]
    simp [mul_comm]
  have : ((∑ t ∈ range m, ‖U m H t‖ ^ 2 : ℝ) : ℂ) = ((m * H : ℝ) : ℂ) := by
    push_cast at key ⊢; exact key
  exact_mod_cast this

/-- the deterministic inequality:
`|m·count(r)/H^K − 1| ≤ ((2 + log m)√m/H)^{K−2}·(m/H)` -/
lemma main_ineq (m H K : ℕ) (hm : Odd m) (hH : 0 < H) (hK : 2 ≤ K)
    (hdiv : ∀ m' : ℕ, m' ∣ m → 1 < m' → H ≤ ordT m') (r : ℤ) :
    |(m : ℝ) * (count m H K r / (H : ℝ) ^ K) - 1| ≤
      ((2 + Real.log m) * Real.sqrt m / H) ^ (K - 2) * (m / H) := by
  have hm0 : 0 < m := hm.pos
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  swap
  · -- m = 1: everything is ≡ r
    have : m = 1 := by omega
    subst this
    have hc : count 1 H K r = H ^ K := by
      unfold count
      rw [Finset.filter_true_of_mem (fun p _ => by simp)]
      simp
    rw [hc]; push_cast
    rw [div_self (by positivity), mul_one, sub_self, abs_zero]
    positivity
  have hHT : H ≤ ordT m := hdiv m dvd_rfl hm1
  -- Fourier
  have hF := fourier m H K hm0 r
  set M := (2 + Real.log m) * Real.sqrt m / H with hM
  have hM0 : 0 ≤ M := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hm0 : (1:ℝ) ≤ m)
    positivity
  -- split off t = 0
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm0] at hF
  have hU0 : U m H 0 = H := by unfold U; simp [ee_zero]
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, mul_one, hU0] at hF
  have hcomp : ((m : ℝ) * (count m H K r / (H : ℝ) ^ K) - 1 : ℝ) =
      ((∑ t ∈ Ico (0 + 1) m, (U m H t / H) ^ K * ee (-(t * r / m))) : ℂ).re := by
    have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    have : ((((m : ℝ) * (count m H K r / (H : ℝ) ^ K) - 1 : ℝ)) : ℂ) =
        ∑ t ∈ Ico (0 + 1) m, (U m H t / H) ^ K * ee (-(t * r / m)) := by
      push_cast
      rw [mul_div_assoc', hF, add_div, div_self (pow_ne_zero _ hHc), add_sub_cancel_left,
        Finset.sum_div]
      apply Finset.sum_congr rfl; intro t _
      rw [div_pow]; ring
    rw [← this, Complex.ofReal_re]
  rw [hcomp]
  calc |(∑ t ∈ Ico (0 + 1) m, (U m H t / H) ^ K * ee (-(t * r / m))).re|
      ≤ ‖∑ t ∈ Ico (0 + 1) m, (U m H t / H) ^ K * ee (-(t * r / m))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ t ∈ Ico (0 + 1) m, ‖U m H t / H‖ ^ K := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_mul, norm_ee, mul_one, norm_pow]
    _ ≤ ∑ t ∈ Ico (0 + 1) m, M ^ (K - 2) * ‖U m H t / H‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
        have hb : ‖U m H t / H‖ ≤ M := by
          rw [norm_div, Complex.norm_natCast, hM]
          exact div_le_div_of_nonneg_right (norm_U_le m H hm hdiv t (by omega) ht2) hHr.le
        rw [show K = (K - 2) + 2 by omega, pow_add, show K - 2 + 2 - 2 = K - 2 by omega]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)
    _ = M ^ (K - 2) * (∑ t ∈ Ico (0 + 1) m, ‖U m H t‖ ^ 2) / H ^ 2 := by
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl; intro t _
        rw [norm_div, Complex.norm_natCast, div_pow]
    _ ≤ M ^ (K - 2) * (m * H) / H ^ 2 := by
        gcongr
        rw [← sum_normSq_U m H hm hHT, Finset.range_eq_Ico]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; simp only [mem_Ico] at ht ⊢; omega
        · intro t _ _; positivity
    _ = M ^ (K - 2) * (m / H) := by field_simp

/-- **Lemma 10.10, consequence (level of distribution).** For fixed `K ≥ 3` and `ε > 0`:
for every `δ > 0` there is `H₀` such that for all `H ≥ H₀`, every odd `m ≤ H^{2−2/K−ε}` all of
whose divisors `m' > 1` have `ord_{m'}(2) ≥ H`, and every residue `r`,
`|m·Pr(S ≡ r (mod m)) − 1| ≤ δ`, where `Pr(S ≡ r) = #{a ∈ [0,H)^K : Σ 2^{a_i} ≡ r}/H^K`. -/
theorem korobov_level (K : ℕ) (hK : 3 ≤ K) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ m : ℕ, Odd m → (m : ℝ) ≤ (H : ℝ) ^ (2 - 2 / (K : ℝ) - ε) →
      (∀ m' : ℕ, m' ∣ m → 1 < m' → H ≤ ordT m') → ∀ r : ℤ,
        |(m : ℝ) * (count m H K r / (H : ℝ) ^ K) - 1| ≤ δ := by
  -- choose η with (K−2)η < εK/4 and H large
  set η : ℝ := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  -- log H ≤ (1/η) H^η
  have hlarge : Tendsto (fun H : ℕ => (H : ℝ) ^ (ε * K / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  set C : ℝ := (2 + 2 * (1 / η)) ^ (K - 2) with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp (hlarge.eventually_ge_atTop (C / δ))
  refine ⟨max H₁ 2, fun H hH m hm hmle hdiv r => ?_⟩
  have hH2 : 2 ≤ H := le_of_max_le_right hH
  have hH1 : H₁ ≤ H := le_of_max_le_left hH
  have hHr : (2:ℝ) ≤ H := by exact_mod_cast hH2
  have hH0 : (0:ℝ) < H := by linarith
  have hm0 : 0 < m := hm.pos
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm0
  refine (main_ineq m H K hm (by omega) (by omega) hdiv r).trans ?_
  -- bound the right-hand side
  have hexp : 2 - 2 / (K : ℝ) - ε ≤ 2 := by
    have : 0 ≤ 2 / (K : ℝ) := by positivity
    linarith
  have hmH2 : (m : ℝ) ≤ (H : ℝ) ^ (2 : ℝ) :=
    hmle.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
  -- log m ≤ 2 log H ≤ (2/η) H^η
  have hlogm : Real.log m ≤ 2 * ((1 / η) * (H : ℝ) ^ η) := by
    have h1 : Real.log m ≤ Real.log ((H : ℝ) ^ (2 : ℝ)) := Real.log_le_log (by linarith) hmH2
    rw [Real.log_rpow hH0] at h1
    have h2 := Real.log_le_rpow_div hH0.le hη0
    have : (H : ℝ) ^ η / η = (1 / η) * (H : ℝ) ^ η := by ring
    linarith
  have hHη : (1 : ℝ) ≤ (H : ℝ) ^ η := Real.one_le_rpow (by linarith) hη0.le
  have hA : 2 + Real.log m ≤ (2 + 2 * (1 / η)) * (H : ℝ) ^ η := by nlinarith
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hmr
  -- (√m)^{K−2}·m ≤ m^{K/2} ≤ H^{(2−2/K−ε)K/2} = H^{K−1−εK/2}
  have hpow : Real.sqrt m ^ (K - 2) * m ≤ (H : ℝ) ^ ((K : ℝ) - 1 - ε * K / 2) := by
    have e1 : Real.sqrt m ^ (K - 2) * m = (m : ℝ) ^ ((K : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [← Real.rpow_add_one (by positivity)]
      congr 1
      push_cast [show 2 ≤ K by omega]
      ring
    rw [e1]
    calc (m : ℝ) ^ ((K : ℝ) / 2) ≤ ((H : ℝ) ^ (2 - 2 / (K : ℝ) - ε)) ^ ((K : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hmle (by positivity)
      _ = (H : ℝ) ^ ((K : ℝ) - 1 - ε * K / 2) := by
          rw [← Real.rpow_mul hH0.le]
          congr 1
          field_simp
  have hfinal : ((2 + Real.log m) * Real.sqrt m / H) ^ (K - 2) * (m / H) ≤ C / (H : ℝ) ^ (ε * K / 4) := by
    have e2 : ((2 + Real.log m) * Real.sqrt m / H) ^ (K - 2) * (m / H) =
        (2 + Real.log m) ^ (K - 2) * (Real.sqrt m ^ (K - 2) * m) / (H : ℝ) ^ (K - 1) := by
      rw [div_pow, mul_pow]
      have : (H : ℝ) ^ (K - 1) = (H : ℝ) ^ (K - 2) * H := by
        rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    rw [e2]
    have hHK : (H : ℝ) ^ (K - 1) = (H : ℝ) ^ ((K : ℝ) - 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast [show 1 ≤ K by omega]; ring
    rw [hHK, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 + Real.log m) ^ (K - 2) * (Real.sqrt m ^ (K - 2) * m) * (H : ℝ) ^ (ε * K / 4)
        ≤ ((2 + 2 * (1 / η)) * (H : ℝ) ^ η) ^ (K - 2) * (H : ℝ) ^ ((K : ℝ) - 1 - ε * K / 2) *
            (H : ℝ) ^ (ε * K / 4) := by
          gcongr
      _ = C * ((H : ℝ) ^ (η * (K - 2 : ℕ)) * (H : ℝ) ^ ((K : ℝ) - 1 - ε * K / 2) * (H : ℝ) ^ (ε * K / 4)) := by
          rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ η), ← Real.rpow_mul hH0.le]; ring
      _ ≤ C * (H : ℝ) ^ ((K : ℝ) - 1) := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          push_cast [show 2 ≤ K by omega]
          rw [hη]; nlinarith
  refine hfinal.trans ?_
  have := hH₁ H hH1
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ] at this
  linarith

end E7.KorobovLevel
