import E3.MSPCond

/-!
# Theorem 10.31 (MS♮), piece P_c: joint complete bound for a bounded number of dense primes

`mpj`: for a set `T` of at most `n₀` odd primes with `q < (ord_q 2)^B`, and `M` a multiple of
every `ord_q 2`, `#{a ∈ [0,M)^K : a hits every q ∈ T} ≤ 2^{n₀} M^K / ∏_T q` (`K` large).
Proof: CRT, Fourier counting modulo `N = ∏ T`, each frequency reduced to its conductor `m`
(a product of the primes of `T` not dividing it), Bourgain's bound on `⟨2⟩ ⊂ (ℤ/m)^×`
(order at least the largest local order, a fixed power of `m`), and grouping by conductor.
-/

namespace E3

namespace MSP

open Finset Real

/-- Bourgain's bound on complete orbit sums, exponent `ε`. -/
lemma sum_range_two_pow_le' (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) [NeZero m], Odd m → (m : ℝ) ^ ε < ord2 m →
      ∀ k M : ℕ, Nat.Coprime k m → ord2 m ∣ M →
        ‖∑ a ∈ range M, eN m ((k * 2 ^ a : ℕ) : ℤ)‖ ≤ M * (m : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ, hb⟩ := hB ε hε
  refine ⟨δ, hδ, fun m _ hm hord k M hk hdvd => ?_⟩
  have hTpos := HU.ord2_pos_of_odd (m := m) hm
  set u := (HU.isUnit_two_of_odd hm).unit
  have hcard : Nat.card (Subgroup.zpowers u) = ord2 m := by
    rw [Nat.card_zpowers, HU.orderOf_unit_two hm]
  have h1 := hb m (Subgroup.zpowers u) (by rw [hcard]; exact hord) k hk
  rw [hcard] at h1
  classical
  have h2 := HU.sum_zpowers_two hm k
  rw [HU.sum_range_eq_mul_period m k M (NeZero.ne m) hdvd, norm_mul, Complex.norm_natCast]
  have h3 : ‖∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ)‖ ≤ (m : ℝ) ^ (-δ) * ord2 m := by
    rw [← h2]; convert h1.le using 3
  have hdiv : ((M / ord2 m : ℕ) : ℝ) * ord2 m = M := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc ((M / ord2 m : ℕ) : ℝ) * ‖∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ)‖
      ≤ ((M / ord2 m : ℕ) : ℝ) * ((m : ℝ) ^ (-δ) * ord2 m) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = M * (m : ℝ) ^ (-δ) := by rw [← hdiv]; ring

lemma card_dvd_range_le (N g : ℕ) (hg : 0 < g) (hgN : g ∣ N) :
    ((range N).filter (fun ξ => g ∣ ξ)).card ≤ N / g := by
  have : ((range N).filter (fun ξ => g ∣ ξ)).card ≤ (range (N / g)).card := by
    apply card_le_card_of_injOn (fun ξ => ξ / g)
    · intro ξ hξ
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hξ
      simp only [coe_range, Set.mem_Iio]
      obtain ⟨k, rfl⟩ := hξ.2
      obtain ⟨l, rfl⟩ := hgN
      rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg]
      exact Nat.lt_of_mul_lt_mul_left hξ.1
    · intro x hx y hy hxy
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      rw [← Nat.div_mul_cancel hx.2, ← Nat.div_mul_cancel hy.2, hxy]
  simpa using this

/-- Per-frequency bound: conductor reduction and Bourgain. -/
lemma freq_bound (Bd : ℝ) (hBd : 0 < Bd) (n₀ : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ (m : ℕ) [NeZero m], Odd m → (m : ℝ) ^ (1 / (((n₀ : ℝ) + 1) * Bd)) < ord2 m →
      ∀ k M : ℕ, Nat.Coprime k m → ord2 m ∣ M →
        ‖∑ a ∈ range M, eN m ((k * 2 ^ a : ℕ) : ℤ)‖ ≤ M * (m : ℝ) ^ (-δ))
    (K : ℕ) (hKδ : 1 ≤ (K : ℝ) * δ) (T : Finset ℕ) (M : ℕ) (hTn : T.card ≤ n₀)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ (q : ℝ) < (ord2 q : ℝ) ^ Bd ∧ ord2 q ∣ M) (ξ : ℕ) :
    ‖∏ i : Fin K, ∑ a ∈ range M, eN (∏ q ∈ T, q) (ξ * 2 ^ a : ℤ)‖
      ≤ (M : ℝ) ^ K / ((∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q : ℕ) : ℝ) := by
  classical
  have hAT : T.filter (fun q => ¬ q ∣ ξ) ⊆ T := filter_subset _ _
  have hm0 : 0 < ∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q :=
    Finset.prod_pos (fun q hq => (hT q (hAT hq)).1.pos)
  have hNgm : ∏ q ∈ T, q = (∏ q ∈ T.filter (fun q => q ∣ ξ), q) * ∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q :=
    (prod_filter_mul_prod_filter_not T (fun q => q ∣ ξ) (f := fun q => q)).symm
  have hg0 : (∏ q ∈ T.filter (fun q => q ∣ ξ), q) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun q hq => (hT q (mem_filter.1 hq).1).1.ne_zero)
  have hgξ : (∏ q ∈ T.filter (fun q => q ∣ ξ), q) ∣ ξ :=
    Finset.prod_primes_dvd ξ (fun q hq => (hT q (mem_filter.1 hq).1).1.prime) (fun q hq => (mem_filter.1 hq).2)
  obtain ⟨ξ', hξ'⟩ := hgξ
  generalize hgdef : ∏ q ∈ T.filter (fun q => q ∣ ξ), q = g at hNgm hg0 hξ'
  generalize hAdef : T.filter (fun q => ¬ q ∣ ξ) = A at hAT hm0 hNgm ⊢
  generalize hmdef : ∏ q ∈ A, q = m at hm0 hNgm ⊢
  have hred : ∀ a : ℕ, eN (∏ q ∈ T, q) (ξ * 2 ^ a : ℤ) = eN m ((ξ' * 2 ^ a : ℕ) : ℤ) := by
    intro a
    rw [hNgm, hξ', show ((((g * ξ') : ℕ) : ℤ) * 2 ^ a) = (g : ℤ) * ((ξ' * 2 ^ a : ℕ) : ℤ) by push_cast; ring]
    exact HU.eN_mul_left g m hg0 _
  have hsum_eq : ∀ i : Fin K, ∑ a ∈ range M, eN (∏ q ∈ T, q) (ξ * 2 ^ a : ℤ)
      = ∑ a ∈ range M, eN m ((ξ' * 2 ^ a : ℕ) : ℤ) := fun i => sum_congr rfl (fun a _ => hred a)
  rw [prod_congr rfl (fun i _ => hsum_eq i), norm_prod]
  have htriv : ∏ i : Fin K, ‖∑ a ∈ range M, eN m ((ξ' * 2 ^ a : ℕ) : ℤ)‖ ≤ (M : ℝ) ^ K := by
    calc ∏ i : Fin K, ‖∑ a ∈ range M, eN m ((ξ' * 2 ^ a : ℕ) : ℤ)‖ ≤ ∏ _i : Fin K, (M : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro i _
          refine (norm_sum_le _ _).trans ?_
          simp [norm_eN]
      _ = (M : ℝ) ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
  by_cases hA : A = ∅
  · have hm1 : m = 1 := by rw [← hmdef, hA, prod_empty]
    rw [hm1, Nat.cast_one, div_one]
    rw [hm1] at htriv
    exact htriv
  · have hAne : A.Nonempty := nonempty_iff_ne_empty.2 hA
    obtain ⟨qs, hqsA, hqmax⟩ := A.exists_max_image (fun q => q) hAne
    have hqsT := hAT hqsA
    have hmodd : Odd m := hmdef ▸ odd_prod_primes A (fun q hq => ⟨(hT q (hAT hq)).1, (hT q (hAT hq)).2.1⟩)
    haveI : NeZero m := ⟨hm0.ne'⟩
    have hcop : Nat.Coprime ξ' m := by
      rw [← hmdef]
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' : q ∈ T.filter (fun q => ¬ q ∣ ξ) := hAdef ▸ hq
      rw [mem_filter] at hq'
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hT q hq'.1).1]
      intro hd; exact hq'.2 (hξ' ▸ Dvd.dvd.mul_left hd g)
    have hordM : ord2 m ∣ M := hmdef ▸ prod_primes_dvd_two_pow_sub A (fun q hq => (hT q (hAT hq)).1) M
      (fun q hq => (hT q (hAT hq)).2.2.2)
    have hqs_dvd : qs ∣ m := hmdef ▸ Finset.dvd_prod_of_mem _ hqsA
    have hord_dvd : ord2 qs ∣ ord2 m := by
      obtain ⟨c, hc⟩ := hqs_dvd
      rw [hc]; exact HU.ord2_dvd_ord2_mul_left qs c
    have hord_le : (ord2 qs : ℝ) ≤ ord2 m := by
      exact_mod_cast Nat.le_of_dvd (HU.ord2_pos_of_odd hmodd) hord_dvd
    have hmle : (m : ℝ) ≤ (qs : ℝ) ^ ((n₀ : ℝ) + 1) := by
      have h1 : (m : ℝ) ≤ (qs : ℝ) ^ A.card := by
        rw [← hmdef]; push_cast
        rw [← prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun q hq => by exact_mod_cast hqmax q hq)
      refine h1.trans ?_
      rw [← Real.rpow_natCast]
      have hqs1 : (1 : ℝ) ≤ qs := by exact_mod_cast (hT qs hqsT).1.one_le
      apply Real.rpow_le_rpow_of_exponent_le hqs1
      have : A.card ≤ n₀ := (card_le_card hAT).trans hTn
      have : (A.card : ℝ) ≤ n₀ := by exact_mod_cast this
      linarith
    have hε : 0 < 1 / (((n₀ : ℝ) + 1) * Bd) := by positivity
    have hmε : (m : ℝ) ^ (1 / (((n₀ : ℝ) + 1) * Bd)) < ord2 m := by
      have hqs0 : (0 : ℝ) < qs := by exact_mod_cast (hT qs hqsT).1.pos
      calc (m : ℝ) ^ (1 / (((n₀ : ℝ) + 1) * Bd))
          ≤ ((qs : ℝ) ^ ((n₀ : ℝ) + 1)) ^ (1 / (((n₀ : ℝ) + 1) * Bd)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hmle hε.le
        _ = (qs : ℝ) ^ (1 / Bd) := by
            rw [← Real.rpow_mul hqs0.le]; congr 1; field_simp
        _ < ord2 qs := by
            have h := (hT qs hqsT).2.2.1
            have hd0 : (0 : ℝ) ≤ ord2 qs := Nat.cast_nonneg _
            calc (qs : ℝ) ^ (1 / Bd) < ((ord2 qs : ℝ) ^ Bd) ^ (1 / Bd) :=
                  Real.rpow_lt_rpow hqs0.le h (by positivity)
              _ = ord2 qs := by rw [← Real.rpow_mul hd0, mul_one_div_cancel hBd.ne', Real.rpow_one]
        _ ≤ ord2 m := hord_le
    have hone := hb m hmodd hmε ξ' M hcop hordM
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    calc ∏ i : Fin K, ‖∑ a ∈ range M, eN m ((ξ' * 2 ^ a : ℕ) : ℤ)‖
        ≤ ∏ _i : Fin K, ((M : ℝ) * (m : ℝ) ^ (-δ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hone)
      _ = (M : ℝ) ^ K * ((m : ℝ) ^ (-δ)) ^ K := by rw [prod_const, card_univ, Fintype.card_fin, mul_pow]
      _ = (M : ℝ) ^ K * (m : ℝ) ^ (-(δ * K)) := by
          rw [← Real.rpow_natCast ((m : ℝ) ^ (-δ)), ← Real.rpow_mul (by positivity)]; ring_nf
      _ ≤ (M : ℝ) ^ K * (m : ℝ) ^ (-1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hm1; linarith
      _ = (M : ℝ) ^ K / m := by rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- Grouping frequencies by conductor. -/
lemma pattern_sum_le (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (n₀ : ℕ) (hTn : T.card ≤ n₀) (X : ℝ) (hX : 0 ≤ X) :
    ∑ ξ ∈ range (∏ q ∈ T, q), X / ((∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q : ℕ) : ℝ) ≤ 2 ^ n₀ * X := by
  classical
  have hmaps : ∀ ξ ∈ range (∏ q ∈ T, q), T.filter (fun q => ¬ q ∣ ξ) ∈ T.powerset :=
    fun ξ _ => mem_powerset.2 (filter_subset _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hA : ∀ A ∈ T.powerset,
      ∑ ξ ∈ (range (∏ q ∈ T, q)).filter (fun ξ => T.filter (fun q => ¬ q ∣ ξ) = A),
        X / ((∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q : ℕ) : ℝ) ≤ X := by
    intro A hA
    have hAT := mem_powerset.1 hA
    rw [sum_congr rfl (fun ξ hξ => by rw [(mem_filter.1 hξ).2]), sum_const, nsmul_eq_mul]
    have hg0 : 0 < ∏ q ∈ T \ A, q := Finset.prod_pos (fun q hq => (hT q (mem_sdiff.1 hq).1).pos)
    have hmA0 : 0 < ∏ q ∈ A, q := Finset.prod_pos (fun q hq => (hT q (hAT hq)).pos)
    have hNgA : ∏ q ∈ T, q = (∏ q ∈ T \ A, q) * ∏ q ∈ A, q := (prod_sdiff hAT).symm
    have hsub : (range (∏ q ∈ T, q)).filter (fun ξ => T.filter (fun q => ¬ q ∣ ξ) = A)
        ⊆ (range (∏ q ∈ T, q)).filter (fun ξ => (∏ q ∈ T \ A, q) ∣ ξ) := by
      intro ξ hξ
      rw [mem_filter] at hξ ⊢
      refine ⟨hξ.1, Finset.prod_primes_dvd ξ (fun q hq => (hT q (mem_sdiff.1 hq).1).prime) ?_⟩
      intro q hq
      rw [mem_sdiff] at hq
      by_contra hnd
      apply hq.2; rw [← hξ.2]; exact mem_filter.2 ⟨hq.1, hnd⟩
    have hcard := (card_le_card hsub).trans (card_dvd_range_le _ _ hg0 (hNgA ▸ dvd_mul_right _ _))
    have hdiv : (∏ q ∈ T, q) / (∏ q ∈ T \ A, q) = ∏ q ∈ A, q := by
      rw [hNgA, Nat.mul_div_cancel_left _ hg0]
    rw [hdiv] at hcard
    have hm0 : (0 : ℝ) < ((∏ q ∈ A, q : ℕ) : ℝ) := by exact_mod_cast hmA0
    calc (((range (∏ q ∈ T, q)).filter (fun ξ => T.filter (fun q => ¬ q ∣ ξ) = A)).card : ℝ)
          * (X / ((∏ q ∈ A, q : ℕ) : ℝ))
        ≤ ((∏ q ∈ A, q : ℕ) : ℝ) * (X / ((∏ q ∈ A, q : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg hX hm0.le)
      _ = X := by field_simp
  refine (sum_le_sum hA).trans ?_
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  apply mul_le_mul_of_nonneg_right _ hX
  exact pow_le_pow_right₀ (by norm_num) hTn

/-- **Joint complete bound** for at most `n₀` dense primes. -/
theorem mpj (hB : BourgainArbitrary) (Bd : ℝ) (hBd : 0 < Bd) (n₀ : ℕ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (T : Finset ℕ) (M : ℕ) (t : ℕ → ℕ), T.card ≤ n₀ → 0 < M →
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ (q : ℝ) < (ord2 q : ℝ) ^ Bd ∧ ord2 q ∣ M) →
      (((box K M).filter (fun a => ∀ q ∈ T, hit q t a)).card : ℝ)
        ≤ 2 ^ n₀ * (M : ℝ) ^ K / ∏ q ∈ T, (q : ℝ) := by
  classical
  have hε : 0 < 1 / (((n₀ : ℝ) + 1) * Bd) := by positivity
  obtain ⟨δ, hδ, hb⟩ := sum_range_two_pow_le' hB _ hε
  refine ⟨⌈1 / δ⌉₊, fun K hK T M t hTn hM hT => ?_⟩
  have hKδ : 1 ≤ (K : ℝ) * δ := by
    have : 1 / δ ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
    rw [div_le_iff₀ hδ] at this; linarith
  have hTP : ∀ q ∈ T, q.Prime := fun q hq => (hT q hq).1
  have hN0 : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hT q hq).1.ne_zero)
  have hNpos : (0 : ℝ) < ((∏ q ∈ T, q : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  obtain ⟨R, hR⟩ := exists_crt_primes T hTP t
  have hiff : ∀ a : Fin K → ℕ, (∀ q ∈ T, hit q t a) ↔ (∑ i, 2 ^ a i) % (∏ q ∈ T, q) = R % (∏ q ∈ T, q) := by
    intro a
    rw [← prod_primes_modEq_iff T hTP]
    unfold hit
    exact forall₂_congr (fun q hq => by rw [hR q hq])
  have hfilt : (box K M).filter (fun a => ∀ q ∈ T, hit q t a)
      = (Fintype.piFinset (fun _ : Fin K => range M)).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ q ∈ T, q) = R % (∏ q ∈ T, q)) := by
    unfold box; exact filter_congr (fun a _ => hiff a)
  rw [hfilt]
  have hF := count_hits_fourier (fun _ : Fin K => range M) (∏ q ∈ T, q) hN0 R
  have hnorm : ((∏ q ∈ T, q : ℕ) : ℝ) * (((Fintype.piFinset (fun _ : Fin K => range M)).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ q ∈ T, q) = R % (∏ q ∈ T, q))).card : ℝ)
      ≤ ∑ ξ ∈ range (∏ q ∈ T, q), (M : ℝ) ^ K / ((∏ q ∈ T.filter (fun q => ¬ q ∣ ξ), q : ℕ) : ℝ) := by
    have h1 : ‖((∏ q ∈ T, q : ℕ) : ℂ) * (((Fintype.piFinset (fun _ : Fin K => range M)).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ q ∈ T, q) = R % (∏ q ∈ T, q))).card : ℂ)‖
        = ((∏ q ∈ T, q : ℕ) : ℝ) * (((Fintype.piFinset (fun _ : Fin K => range M)).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ q ∈ T, q) = R % (∏ q ∈ T, q))).card : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [← h1, hF]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun ξ _ => ?_))
    rw [norm_mul, norm_eN, one_mul]
    exact freq_bound Bd hBd n₀ δ hδ hb K hKδ T M hTn hT ξ
  have h2 := hnorm.trans (pattern_sum_le T hTP n₀ hTn _ (by positivity))
  have hNr : ((∏ q ∈ T, q : ℕ) : ℝ) = ∏ q ∈ T, (q : ℝ) := by push_cast; rfl
  rw [← hNr, le_div_iff₀ hNpos]
  linarith

end MSP

end E3
