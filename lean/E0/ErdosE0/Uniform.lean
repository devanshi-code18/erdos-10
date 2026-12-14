import ErdosE0.Totals

/-!
# Theorem 9.4 (uniform congruence avoidance)

`uniform_avoidance`: there is an even `K` such that for every finite set `P` of odd primes and
every choice of residues `r_p` there are distinct positive integers `a_1, …, a_K` with
`∑ 2^{a_i} ≢ r_p (mod p)` for every `p ∈ P`.

Named inputs: `BGK` (Bourgain–Glibichuk–Konyagin), `BourgainChangTwoPrime`, `PolyBSG` (polynomial
Balog–Szemerédi–Gowers, used in Lemma 9.1) and E1's `MertensReciprocal`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

/-- The fixed set of Step 1: odd primes of `Q`-smooth order `≤ D`. -/
noncomputable def FD (Q D : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ D + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Smooth Q (ordTwo p) ∧ ordTwo p ≤ D)

theorem mem_FD {Q D p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hsm : Smooth Q (ordTwo p))
    (hD : ordTwo p ≤ D) : p ∈ FD Q D := by
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hp, hp2, hsm, hD⟩
  have h1 := prime_dvd_two_pow_sub_one hp rfl
  have h0 := ordTwo_pos hp hp2
  have hpos : 0 < 2 ^ ordTwo p - 1 := by
    have : 2 ≤ 2 ^ ordTwo p := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ ordTwo p := Nat.pow_le_pow_right (by norm_num) h0
    omega
  have h2 := Nat.le_of_dvd hpos h1
  have h3 : 2 ^ ordTwo p ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  omega

theorem FD_props (Q D : ℕ) : ∀ p ∈ FD Q D, p.Prime ∧ p ≠ 2 := fun p hp =>
  ⟨(Finset.mem_filter.1 hp).2.1, (Finset.mem_filter.1 hp).2.2.1⟩

/-- A uniform `λ < 1` for the walk modulo `N_F`. -/
theorem exists_lam (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ t : ZMod (NF F), t ≠ 0 →
      haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (hF p hp).1).ne'⟩
      muHat (Subgroup.zpowers (g2 hF)) t ≤ lam := by
  haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (hF p hp).1).ne'⟩
  set s := (Finset.univ : Finset (ZMod (NF F))).erase 0
  by_cases hs : s.Nonempty
  · obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image s (fun t => muHat (Subgroup.zpowers (g2 hF)) t) hs
    refine ⟨muHat (Subgroup.zpowers (g2 hF)) t0, muHat_nonneg _ _, ?_, fun t ht =>
      hmax t (Finset.mem_erase.2 ⟨ht, Finset.mem_univ _⟩)⟩
    have hN3 : 3 ≤ NF F := by
      have hN2 : 2 ≤ NF F := by
        by_contra h
        push_neg at h
        have hN1 : NF F = 1 := by have := NF_pos (F := F) (fun p hp => (hF p hp).1); omega
        have : t0 = 0 := by
          have : Subsingleton (ZMod (NF F)) := by rw [hN1]; infer_instance
          exact Subsingleton.elim _ _
        exact (Finset.mem_erase.1 ht0).1 this
      have hFne : F.Nonempty := by
        by_contra hF0
        rw [Finset.not_nonempty_iff_eq_empty] at hF0
        subst hF0
        simp [NF] at hN2
      obtain ⟨p, hp⟩ := hFne
      have hp3 : 3 ≤ p := by have := (hF p hp).1.two_le; have := (hF p hp).2; omega
      have : p ∣ NF F := by
        unfold NF
        exact Finset.dvd_prod_of_mem (fun i : F => (i : ℕ)) (Finset.mem_univ (⟨p, hp⟩ : F))
      exact hp3.trans (Nat.le_of_dvd (NF_pos (fun p hp => (hF p hp).1)) this)
    exact muHat_zpowers_lt_one hN3 (g2 hF) (g2_val hF) t0 (Finset.mem_erase.1 ht0).1
  · refine ⟨0, le_rfl, zero_lt_one, fun t ht => ?_⟩
    exact absurd ⟨t, Finset.mem_erase.2 ⟨ht, Finset.mem_univ _⟩⟩ hs

end Erdos10.E0.Avoid

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

theorem atomAt_of (hBGK : BGK) (hBSG : PolyBSG) : ∃ K4 : ℕ, ∃ C4 : ℝ, 0 ≤ C4 ∧
    ∀ K : ℕ, K4 ≤ K → Even K → AtomAt K C4 := by
  obtain ⟨K4, -, C4', h⟩ := atom_lemma hBGK hBSG 4 (by norm_num)
  refine ⟨K4, max C4' 0, le_max_right _ _, ?_⟩
  intro K hK hKe p _ hp hp2 H hH x c
  obtain ⟨h1, h2⟩ := h p hp hp2 H hH K hK hKe x c
  have hpow : 0 ≤ (Nat.card H : ℝ) ^ (-(4 : ℝ)) := by positivity
  have hle : C4' * (Nat.card H : ℝ) ^ (-(4 : ℝ)) ≤ max C4' 0 * (Nat.card H : ℝ) ^ (-(4 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
  exact ⟨h1.trans (by linarith), fun hp' => (h2 hp').trans hle⟩

/-- **Theorem 9.4** (uniform congruence avoidance), modulo the named inputs. -/
theorem uniform_avoidance (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG)
    (hMert : Erdos10.E1.MertensReciprocal) :
    ∃ K : ℕ, Even K ∧ ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      ∃ a : Fin K → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
        ∀ p ∈ P, ¬ (∑ i, 2 ^ a i ≡ r p [MOD p]) := by
  obtain ⟨K4, C4, hC4, hatom⟩ := atomAt_of hBGK hBSG
  obtain ⟨K1, -, B1, hB1, hsing⟩ := dense_single hBGK
  obtain ⟨K2, -, B2, hB2, hpr⟩ := dense_pair hBGK hBC
  obtain ⟨c, hc, hrho⟩ := rho_bound hMert
  obtain ⟨CW, hCW, hWb⟩ := W_bound hMert
  set KA := B2 * CW ^ 2 + B1 * CW + B1 * C4 * CW
  have hKA : 0 ≤ KA := by positivity
  set M0 : ℝ := 16 ^ 4 * (8 * KA * 136 ^ 34 + 2 * C4) / c
  have hM0 : 0 ≤ M0 := by positivity
  set Q : ℕ := max 16 ⌈(2 * M0 + 1) ^ 4⌉₊
  have hQ16 : 16 ≤ Q := le_max_left _ _
  have hQR : (16 : ℝ) ≤ Q := by exact_mod_cast hQ16
  have hQ0 : (0 : ℝ) < Q := by linarith
  set lQ := Real.log Q
  have hlQ0 : 0 < lQ := Real.log_pos (by linarith)
  set ρ := c / lQ ^ 4
  have hρ : 0 < ρ := by positivity
  obtain ⟨D, hD⟩ := tail_D Q hC4 (show 0 < ρ / 4 by positivity)
  set F := FD Q D
  have hF := FD_props Q D
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_lam F hF
  have hNF : (0 : ℝ) < NF F := by exact_mod_cast NF_pos (fun p hp => (hF p hp).1)
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 4 / (NF F) by positivity) hlam1
  set K := 2 * (K4 + K1 + K2 + K0 + 1)
  refine ⟨K, even_two_mul _, ?_⟩
  intro P r hP0
  -- the structure set
  set P' := P ∪ F
  have hP' : OddPrimes P' := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hP0 p h
    · exact hF p h
  haveI : NeZero (bigM P') := ⟨bigM_ne_zero hP'⟩
  have hPc : P ⊆ P' := Finset.subset_union_left
  have hFP : F ⊆ P' := Finset.subset_union_right
  have hK4 : K4 ≤ K := by simp only [K]; omega
  have hK1 : K1 ≤ K := by simp only [K]; omega
  have hK2 : K2 ≤ K := by simp only [K]; omega
  have hatomK : AtomAt K C4 := hatom K hK4 (even_two_mul _)
  have hsingK := fun (p : ℕ) [NeZero p] (hp : p.Prime) (H : Subgroup (ZMod p)ˣ)
      (hH : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H) (c : ZMod p) => hsing p hp H hH K hK1 c
  have hprK := fun (p p' : ℕ) [NeZero p] [NeZero p'] (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
      (H : Subgroup (ZMod p × ZMod p')ˣ)
      (h1 : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H)) (h2 : (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H))
      (c1 : ZMod p) (c2 : ZMod p') => hpr p p' hp hp' hpp' H h1 h2 K hK2 c1 c2
  -- Step 1
  have hFsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q := fun p hp => (Finset.mem_filter.1 hp).2.2.2.1
  have hFall : ∀ p ∈ P, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F :=
    fun p hp hsm hd => mem_FD (hP0 p hp).1 (hP0 p hp).2 hsm hd
  have hρT : ρ ≤ ∏ p ∈ (smoothSet P Q).filter (fun p => ordTwo p ≤ D), (1 - 1 / (p : ℝ)) := by
    apply hrho Q hQ16
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpP, hsm⟩ := Finset.mem_filter.1 hp1
    exact ⟨(hP0 p hpP).1, (hP0 p hpP).2, hsm⟩
  have hmix : (NF F : ℝ) * lam ^ K ≤ ρ / 4 := by
    have h1 : lam ^ K ≤ lam ^ K0 := pow_le_pow_of_le_one hlam0 hlam1.le (by simp only [K]; omega)
    have h2 : (NF F : ℝ) * lam ^ K0 ≤ ρ / 4 := by
      have := hK0.le
      rw [le_div_iff₀ hNF] at this; linarith
    nlinarith
  have htail : ∑ p ∈ (smoothSet P Q).filter (fun p => ¬ ordTwo p ≤ D),
      (1 / (p : ℝ) + C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) ≤ ρ / 4 := by
    apply hD
    intro p hp
    obtain ⟨hp1, hpD⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpP, hsm⟩ := Finset.mem_filter.1 hp1
    exact ⟨(hP0 p hpP).1, two_le_ordTwo hP' (hPc hpP), hsm, by omega⟩
  have hG0 := G0_large (K := K) (r := r) hP' hPc hF hFP hFsm hFall hatomK lam ρ hlam0 hlam hρT hmix htail
  have hS0 : (0 : ℝ) < (S P' Q K 0).card := by exact_mod_cast (S_nonempty 0).card_pos
  have hGpos : (0 : ℝ) < (G0 P' P Q K r).card := by
    have : 0 < ((G0 P' P Q K r).card : ℝ) / (S P' Q K 0).card := lt_of_lt_of_le (by positivity) hG0
    exact (div_pos_iff_of_pos_right hS0).1 this
  have hGne : (G0 P' P Q K r).Nonempty := Finset.card_pos.1 (by exact_mod_cast hGpos)
  set c0 := cdom P' P Q K r 0
  have hc0 : c0 ≤ 2 / ρ := by
    simp only [c0, cdom, if_true]
    rw [div_le_div_iff₀ hGpos hρ]
    rw [le_div_iff₀ hS0] at hG0
    linarith
  have hc0nn : 0 ≤ c0 := le_trans zero_le_one (cdom_ge_one hQ16 hGne 0)
  -- leak totals
  have hlayer := layer_total (Pc := P) hP' hPc hQ16 hCW hc0nn hB1 hB2 hC4
    (fun q hq hQq L hL => hWb Q hQ16 q hq hQq L hL)
  have hsparse := sparse_total (P := P') hP' hPc hQ16 hc0nn hC4
  have hbound : ∑ j ∈ Finset.Icc 1 (nb P' Q),
        Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (liftD (badInd P' P Q K r j)) +
      ∑ p ∈ sparseSet P Q, Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (fun ω => if Ev r p ω then 1 else 0)
        < 1 := by
    have h1 : ∑ j ∈ Finset.Icc 1 (nb P' Q),
        Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (liftD (badInd P' P Q K r j)) ≤
        4 * c0 * KA * 136 ^ 34 / Real.sqrt Q := by
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) hlayer
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      exact layer_leak hP' hPc hQ16 hGne hC4 hB1 hB2 hatomK hsingK hprK j hj1 hjn
    have h2 : ∑ p ∈ sparseSet P Q, Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1)
        (fun ω => if Ev r p ω then 1 else 0) ≤ c0 * C4 / Q := by
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) hsparse
      exact sparse_leak hP' hPc hQ16 hGne hatomK hp
    -- numerics
    have hsq : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.2 hQ0
    have hsqQ : Real.sqrt Q ≤ Q := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hlog4 : lQ ^ 4 ≤ 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := log_le_rpow_div hQ0 (show (0 : ℝ) < 1 / 16 by norm_num)
      have h2 : lQ ≤ 16 * (Q : ℝ) ^ (1 / 16 : ℝ) := by
        have : (Q : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (Q : ℝ) ^ (1 / 16 : ℝ) := by ring
        linarith
      calc lQ ^ 4 ≤ (16 * (Q : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ hlQ0.le h2 4
        _ = 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_pow]; congr 1
            rw [← Real.rpow_natCast ((Q : ℝ) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hQ0.le]; norm_num
    have hinvρ : 2 / ρ ≤ 2 * 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) / c := by
      simp only [ρ]
      rw [div_div_eq_mul_div, div_le_div_iff₀ hc hc]
      nlinarith
    have hQq : 2 * M0 + 1 ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (2 * M0 + 1) ^ 4 ≤ (Q : ℝ) := by
        have : ((2 * M0 + 1) ^ 4 : ℝ) ≤ ⌈(2 * M0 + 1) ^ 4⌉₊ := Nat.le_ceil _
        have hceil : ⌈(2 * M0 + 1) ^ 4⌉₊ ≤ Q := le_max_right _ _
        exact this.trans (by exact_mod_cast hceil)
      calc 2 * M0 + 1 = ((2 * M0 + 1) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hsqrt_eq : Real.sqrt Q = (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hQ0, Real.sqrt_eq_rpow]; norm_num
    have hq4pos : 0 < (Q : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have htot : 4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Q ≤
        c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by
      have : c0 * C4 / Q ≤ c0 * C4 / Real.sqrt Q := by
        apply div_le_div_of_nonneg_left (by positivity) hsq hsqQ
      calc 4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Q ≤
          4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Real.sqrt Q := by linarith
        _ = c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by ring
    have hfin : c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q ≤ 1 / 2 := by
      have hA : 0 ≤ 4 * KA * 136 ^ 34 + C4 := by positivity
      calc c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q
          ≤ (2 * 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) / c) * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by
            gcongr; exact hc0.trans hinvρ
        _ = M0 / (Q : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hsqrt_eq]; simp only [M0]; field_simp; ring
        _ ≤ M0 / (2 * M0 + 1) := div_le_div_of_nonneg_left hM0 (by positivity) hQq
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨ω, hω, hgood⟩ := core_avoid hP' hPc hQ16 hGne hbound
  -- the exponents
  refine ⟨fun k => (expo ω k).val + (k.val + 1) * bigM P', ?_, ?_, ?_⟩
  · intro i j hij
    have hM0' : 0 < bigM P' := Nat.pos_of_ne_zero (bigM_ne_zero hP')
    have hi := ZMod.val_lt (expo ω i)
    have hj := ZMod.val_lt (expo ω j)
    simp only at hij
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (i.val + 1) * bigM P' + bigM P' ≤ (j.val + 1) * bigM P' := by nlinarith
      omega
    · have : (j.val + 1) * bigM P' + bigM P' ≤ (i.val + 1) * bigM P' := by nlinarith
      omega
  · intro i
    have hM0' : 0 < bigM P' := Nat.pos_of_ne_zero (bigM_ne_zero hP')
    positivity
  · intro p hp hcong
    apply hgood p hp
    haveI : Fact p.Prime := ⟨(hP0 p hp).1⟩
    have hdM : ordTwo p ∣ bigM P' := ordTwo_dvd_bigM (hPc hp)
    have h2M : (2 : ZMod p) ^ bigM P' = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]; exact hdM
    unfold Ev
    have hc := (ZMod.natCast_eq_natCast_iff _ _ _).2 hcong
    push_cast at hc
    have e : ∀ k : Fin K, (2 : ZMod p) ^ ((expo ω k).val + (k.val + 1) * (bigM P')) = (2 : ZMod p) ^ (expo ω k).val := by
      intro k; rw [pow_add, mul_comm (k.val + 1) (bigM P'), pow_mul, h2M, one_pow, mul_one]
    simp only [e] at hc
    exact hc

end Erdos10.E0.Avoid
