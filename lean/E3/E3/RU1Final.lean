import E3.RU1Small
import E3.RU1Lstar
import E3.RU1Wdefs

/-!
# Theorem R, U1: assembly pieces

* `theta_sum_eq`: `Σ_{p∈U} θ(F(p))/p = Σ_{ℓ*} Σ_g Σ_T wt · S(ℓ*, g, T)` (canonical decomposition).
* `Sp_le`: `S(ℓ*, g, T) ≤` small-`T` sieve bound `+` large-`T` trivial bound.
* `W_small_le`: the small-`T` total `≤ C₁ e^{416} (1/a) · 8 c_B e^{−a}`.
-/

namespace E3.R.U1

open Finset Real

/-- `S(ℓ*, g, T) = Σ_{p ∈ U, ℓ*(p) = ℓ*, g(p) = g, T ∣ p − 1} 1/p`. -/
noncomputable def Sp (Y : ℕ) (U : Finset ℕ) (l g : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ p ∈ U.filter (fun p => lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1), (1 : ℝ) / p

theorem powerset_filter_dvd (S : Finset ℕ) (n : ℕ) :
    S.powerset.filter (fun T : Finset ℕ => ∀ t ∈ T, t ∣ n) = (S.filter (· ∣ n)).powerset := by
  ext T
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩ t ht; exact Finset.mem_filter.2 ⟨h1 ht, h2 t ht⟩
  · intro h; exact ⟨fun t ht => (Finset.mem_filter.1 (h ht)).1, fun t ht => (Finset.mem_filter.1 (h ht)).2⟩

theorem theta_sum_eq (Q Y : ℕ) (hY : 2 ≤ Y) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ (Y : ℝ) ^ 12 < p ∧ (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p) :
    ∑ p ∈ U, thetaR Q (Fp (Mlcm Y) p) / p =
      ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T * Sp Y U l g T := by
  unfold Sp
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  symm
  calc ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, ∑ p ∈ U, wt Q l g T *
        (if lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1 then (1 : ℝ) / p else 0)
      = ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ p ∈ U, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1 then (1 : ℝ) / p else 0) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ l ∈ LsY Y, ∑ p ∈ U, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1 then (1 : ℝ) / p else 0) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ p ∈ U, ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1 then (1 : ℝ) / p else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ U, thetaR Q (Fp (Mlcm Y) p) / p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpp, hp2, hpY, hF⟩ := hU p hp
        have df := decomp Q hY hpp hp2 hpY hF
        have hlmem : lstar Y p ∈ LsY Y := mem_LsY.2 ⟨df.prime, df.seven_le, df.le_Y⟩
        have hgmem : gpart Y p ∈ Dl Y (lstar Y p) := by
          unfold Dl; exact Nat.mem_divisors.2 ⟨df.g_dvd_M, (Mpart_pos _ _).ne'⟩
        rw [Finset.sum_eq_single (lstar Y p) (fun l _ hl => Finset.sum_eq_zero fun g _ =>
          Finset.sum_eq_zero fun T _ => by rw [if_neg (fun h => hl h.1.symm), mul_zero])
          (fun h => absurd hlmem h)]
        rw [Finset.sum_eq_single (gpart Y p) (fun g _ hg => Finset.sum_eq_zero fun T _ => by
          rw [if_neg (fun h => hg h.2.1.symm), mul_zero]) (fun h => absurd hgmem h)]
        have e1 : ∀ T ∈ (PR Y (lstar Y p)).powerset, wt Q (lstar Y p) (gpart Y p) T *
            (if lstar Y p = lstar Y p ∧ gpart Y p = gpart Y p ∧ ∀ t ∈ T, t ∣ p - 1 then (1 : ℝ) / p else 0) =
            thetaR Q (gpart Y p) * thl Q (lstar Y p) / p *
              (if ∀ t ∈ T, t ∣ p - 1 then hT Q T else 0) := by
          intro T _
          unfold wt
          by_cases h : ∀ t ∈ T, t ∣ p - 1
          · rw [if_pos ⟨rfl, rfl, h⟩, if_pos h]; ring
          · rw [if_neg (fun h' => h h'.2.2), if_neg h]; ring
        rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Finset.sum_filter, powerset_filter_dvd,
          ← prod_thl_eq, df.theta]
        ring

theorem coprime_q {Y l g : ℕ} {T : Finset ℕ} (hl : l.Prime) (hg0 : g ≠ 0)
    (hg : ∀ ℓ ∈ g.primeFactors, ℓ < l) (hT : T ⊆ PR Y l) :
    Nat.Coprime g l ∧ Nat.Coprime (g * l) (∏ t ∈ T, t) := by
  have hgl : Nat.Coprime g l := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
    intro h
    have := hg l (Nat.mem_primeFactors.2 ⟨hl, h, hg0⟩); omega
  refine ⟨hgl, ?_⟩
  apply Nat.Coprime.prod_right
  intro t ht
  obtain ⟨htp, hlt, -⟩ := PR_mem.1 (hT ht)
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd htp]
  intro h
  rcases (Nat.Prime.dvd_mul htp).1 h with h1 | h1
  · have := hg t (Nat.mem_primeFactors.2 ⟨htp, h1, hg0⟩); omega
  · have := (Nat.prime_dvd_prime_iff_eq htp hl).1 h1; omega

theorem Sp_le (C1 : ℝ) (hC1 : 0 < C1)
    (hsmall : ∀ (Y l g : ℕ) (T : Finset ℕ), 3 ≤ Y → l.Prime → l ≤ Y →
      g ≠ 0 → 2 ∣ g → (∀ ℓ ∈ g.primeFactors, ℓ < l) → T ⊆ PR Y l → (Y : ℝ) ^ 2 < g → ∏ t ∈ T, t ≤ g →
      ∑ p ∈ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter (fun p => p.Prime ∧ g * l * ∏ t ∈ T, t ∣ p - 1 ∧
          ∀ ℓ ∈ (Lset l).filter (fun ℓ => ¬ ℓ ∣ g), ¬ ℓ ∣ p - 1), (1 : ℝ) / p
        ≤ C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
          sieveProd l g)
    (Q Y : ℕ) (hY : 3 ≤ Y) (a : ℝ) (ha : 2 ≤ a) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ (Y : ℝ) ^ (4 * (a + 1)) < p ∧
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p)
    {l g : ℕ} (hl : l ∈ LsY Y) (hg : g ∈ Dl Y l) {T : Finset ℕ} (hT : T ⊆ PR Y l) :
    Sp Y U l g T ≤ (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
        C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
          sieveProd l g else 0)
      + (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
        24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0) := by
  obtain ⟨hlp, hl7, hlY⟩ := mem_LsY.1 hl
  obtain ⟨hg0, hgsub⟩ := mem_Dl (by omega) hg
  have hgl : ∀ ℓ ∈ g.primeFactors, ℓ < l := fun ℓ h => (mem_Lset.1 (hgsub h)).2
  have hTp : ∀ t ∈ T, t.Prime := fun t ht => (PR_mem.1 (hT ht)).1
  have hY' : (3 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg0
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (7 : ℝ) ≤ l := by exact_mod_cast hl7
    linarith
  have hTpos : ∀ t ∈ T, (1 : ℝ) ≤ (t : ℝ) - 1 := fun t ht => by
    have : (2 : ℝ) ≤ t := by exact_mod_cast (hTp t ht).two_le
    linarith
  have hsmall_nn : 0 ≤ C1 * (Real.log Y / Real.log g) /
      (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) * sieveProd l g := by
    apply mul_nonneg _ (sieveProd_nonneg l g)
    apply div_nonneg (mul_nonneg hC1.le (div_nonneg hlogY (Real.log_nonneg hg1)))
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    exact Finset.prod_nonneg fun t ht => by linarith [hTpos t ht]
  have hlarge_nn : 0 ≤ 24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) := by positivity
  have hnn1 : 0 ≤ (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
        C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
          sieveProd l g else 0) := by split_ifs <;> first | exact hsmall_nn | exact le_rfl
  have hnn2 : 0 ≤ (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
        24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0) := by
    split_ifs <;> first | exact hlarge_nn | exact le_rfl
  set F := U.filter (fun p => lstar Y p = l ∧ gpart Y p = g ∧ ∀ t ∈ T, t ∣ p - 1) with hF
  by_cases hne : F.Nonempty
  swap
  · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    unfold Sp; rw [← hF, this, Finset.sum_empty]; linarith
  -- facts from the decomposition of each counted `p`
  have hfacts : ∀ p ∈ F, DecompFacts Q Y p l g ∧ p.Prime ∧ (Y : ℝ) ^ (4 * (a + 1)) < p ∧
      ∀ t ∈ T, t ∣ p - 1 := by
    intro p hp
    obtain ⟨hpU, hlp', hgp', hTd⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, hp2, hpY, hFp⟩ := hU p hpU
    have hY12 : (Y : ℝ) ^ 12 < p := by
      have h1 : (Y : ℝ) ^ (12 : ℝ) ≤ (Y : ℝ) ^ (4 * (a + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have e := Real.rpow_natCast (Y : ℝ) 12
      rw [Nat.cast_ofNat] at e
      rw [e] at h1
      linarith
    have df := decomp Q (by omega) hpp hp2 hY12 hFp
    rw [hlp', hgp'] at df
    exact ⟨df, hpp, hpY, hTd⟩
  have hp4 : ∀ p : ℕ, ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := fun p => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨df0, -, hp0Y, -⟩ := hfacts p0 hp0
  have hgY : (Y : ℝ) ^ a < g := by
    have h1 : (p0 : ℝ) ≤ ((g : ℝ) * Y) ^ (4 : ℕ) := by
      rw [← hp4 p0]; exact pow_le_pow_left₀ (by positivity) df0.le_gY 4
    have h2 : ((Y : ℝ) ^ (a + 1)) ^ (4 : ℕ) = (Y : ℝ) ^ (4 * (a + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
    have h3 : (Y : ℝ) ^ (a + 1) < (g : ℝ) * Y := by
      apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
      rw [h2]; linarith
    rw [Real.rpow_add_one hY0.ne'] at h3
    exact lt_of_mul_lt_mul_right h3 hY0.le
  have hY2g : (Y : ℝ) ^ 2 < g := by
    have : (Y : ℝ) ^ (2 : ℝ) ≤ (Y : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    rw [show (Y : ℝ) ^ (2 : ℝ) = (Y : ℝ) ^ (2 : ℕ) by norm_cast] at this
    linarith
  have h2g : 2 ∣ g := df0.two_dvd
  obtain ⟨hcop1, hcop2⟩ := coprime_q (Y := Y) hlp hg0 hgl hT
  set P : ℕ → Prop := fun p => ∀ ℓ ∈ (Lset l).filter (fun ℓ => ¬ ℓ ∣ g), ¬ ℓ ∣ p - 1
  have hsub : F ⊆ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter
      (fun p => p.Prime ∧ g * l * ∏ t ∈ T, t ∣ p - 1 ∧ P p) := by
    intro p hp
    obtain ⟨df, hpp, -, hTd⟩ := hfacts p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩, hpp, ?_, ?_⟩
    · have : (g : ℝ) ^ (4 : ℕ) < p := by
        rw [← hp4 p]; exact pow_lt_pow_left₀ df.g_lt (Nat.cast_nonneg _) (by norm_num)
      exact_mod_cast this
    · have : (p : ℝ) ≤ ((g : ℝ) * Y) ^ (4 : ℕ) := by
        rw [← hp4 p]; exact pow_le_pow_left₀ (by positivity) df.le_gY 4
      have : (p : ℝ) ≤ ((g ^ 4 * Y ^ 4 : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; exact this
      exact_mod_cast this
    · have hTd' : ∏ t ∈ T, t ∣ p - 1 := Finset.prod_primes_dvd _ (fun t ht => (hTp t ht).prime) hTd
      exact hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd df.g_dvd df.l_dvd) hTd'
    · intro ℓ hℓ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨hℓp, hℓl⟩ := mem_Lset.1 h1
      exact df.sieve ℓ hℓp hℓl h2
  have hSp : Sp Y U l g T ≤ ∑ p ∈ (Finset.Ioc (g ^ 4) (g ^ 4 * Y ^ 4)).filter
      (fun p => p.Prime ∧ g * l * ∏ t ∈ T, t ∣ p - 1 ∧ P p), (1 : ℝ) / p := by
    unfold Sp; rw [← hF]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  by_cases hTg : (∏ t ∈ T, (t : ℝ)) ≤ g
  · have hTg' : ∏ t ∈ T, t ≤ g := by exact_mod_cast (show ((∏ t ∈ T, t : ℕ) : ℝ) ≤ g by push_cast; exact hTg)
    have := hsmall Y l g T hY hlp hlY hg0 h2g hgl hT hY2g hTg'
    rw [if_pos ⟨hgY, hTg⟩]
    linarith
  · push_neg at hTg
    have hnot : ¬ ((Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g) := fun h => absurd h.2 (not_le.2 hTg)
    rw [if_neg hnot]
    have hq0 : 0 < g * l * ∏ t ∈ T, t :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hg0) hlp.pos) (Finset.prod_pos fun t ht => (hTp t ht).pos)
    have := S_large Y g (g * l * ∏ t ∈ T, t) (by omega) (Nat.one_le_iff_ne_zero.2 hg0) hq0 P
    rw [if_pos ⟨hgY, hTg⟩]
    push_cast at this
    linarith

end E3.R.U1
