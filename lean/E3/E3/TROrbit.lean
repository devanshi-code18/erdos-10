import E3.MSPJoint

/-!
# Theorem R (9.16), tail level of distribution: Bourgain's bound on orbit sums

* `bourgain_orbit`: for a unit `θ` modulo `n` whose order `T` exceeds `n^ε`, and `k` coprime to `n`,
  `‖∑_{s<T} e_n(k θ^s)‖ ≤ n^{-δ} T` (Bourgain, for arbitrary moduli).
* `orbit_incomplete`: the incomplete sums `‖∑_{j<J} e_n(k θ^j)‖ ≤ J n^{-δ} + T`.
-/

namespace E3

namespace MSP

open Finset Real

/-- **Bourgain's bound on complete orbit sums.** -/
theorem bourgain_orbit (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n θ k : ℕ), n ≠ 0 → Nat.Coprime θ n → Nat.Coprime k n →
      (n : ℝ) ^ ε < orderOf (θ : ZMod n) →
      ‖∑ s ∈ range (orderOf (θ : ZMod n)), eN n ((k * θ ^ s : ℕ) : ℤ)‖
        ≤ (n : ℝ) ^ (-δ) * orderOf (θ : ZMod n) := by
  obtain ⟨δ, hδ, hb⟩ := hB ε hε
  refine ⟨δ, hδ, fun n θ k hn hθ hk hT => ?_⟩
  haveI : NeZero n := ⟨hn⟩
  classical
  set u : (ZMod n)ˣ := ZMod.unitOfCoprime θ hθ with hu
  have hord : orderOf u = orderOf (θ : ZMod n) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  set H := Subgroup.zpowers u with hH
  have hcard : (Nat.card H : ℝ) = orderOf (θ : ZMod n) := by
    rw [hH, Nat.card_zpowers, hord]
  have h := hb n H (by rw [hcard]; exact hT) k hk
  have hset : univ.filter (fun x : (ZMod n)ˣ => x ∈ H) = (range (orderOf u)).image (u ^ ·) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    rw [hH, mem_zpowers_iff_mem_range_orderOf]
  rw [hset, Finset.sum_image (fun i hi j hj hij => pow_injOn_Iio_orderOf
    (by simpa using hi) (by simpa using hj) hij)] at h
  rw [hcard, hord] at h
  have heq : ∑ s ∈ range (orderOf (θ : ZMod n)), eN n ((k * ((u ^ s : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℤ)
      = ∑ s ∈ range (orderOf (θ : ZMod n)), eN n ((k * θ ^ s : ℕ) : ℤ) := by
    refine sum_congr rfl (fun s _ => eN_congr n hn ?_)
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime]
  rw [← heq]
  exact h.le

lemma orderOf_cast_pos (n θ : ℕ) (hn : n ≠ 0) (hθ : Nat.Coprime θ n) : 0 < orderOf (θ : ZMod n) := by
  haveI : NeZero n := ⟨hn⟩
  rw [← ZMod.coe_unitOfCoprime θ hθ, orderOf_units]
  exact orderOf_pos _

/-- **Incomplete orbit sums.** -/
theorem orbit_incomplete (n θ k J : ℕ) (hn : n ≠ 0) (hθ : Nat.Coprime θ n) (B : ℝ)
    (hB : ‖∑ s ∈ range (orderOf (θ : ZMod n)), eN n ((k * θ ^ s : ℕ) : ℤ)‖ ≤ B * orderOf (θ : ZMod n)) :
    ‖∑ j ∈ range J, eN n ((k * θ ^ j : ℕ) : ℤ)‖ ≤ J * B + orderOf (θ : ZMod n) := by
  set T := orderOf (θ : ZMod n) with hT
  have hTpos : 0 < T := orderOf_cast_pos n θ hn hθ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans hB
    exact nonneg_of_mul_nonneg_left this hTr
  have hper : ∀ s, eN n ((k * θ ^ (s + T) : ℕ) : ℤ) = eN n ((k * θ ^ s : ℕ) : ℤ) := by
    intro s
    apply eN_congr n hn
    push_cast
    rw [pow_add, hT, pow_orderOf_eq_one, mul_one]
  have hJ : J = T * (J / T) + J % T := (Nat.div_add_mod J T).symm
  rw [hJ, sum_range_periodic (g := fun s => eN n ((k * θ ^ s : ℕ) : ℤ)) hper (J / T) (J % T)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have h2 : ‖∑ s ∈ range (J % T), eN n ((k * θ ^ s : ℕ) : ℤ)‖ ≤ (J % T : ℕ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_eN]
  have hmod : ((J % T : ℕ) : ℝ) ≤ T := by exact_mod_cast (Nat.mod_lt J hTpos).le
  have hdiv : ((J / T : ℕ) : ℝ) * T ≤ J := by
    have := Nat.div_mul_le_self J T
    exact_mod_cast this
  have hJr : ((T * (J / T) + J % T : ℕ) : ℝ) = J := by exact_mod_cast hJ.symm
  rw [hJr]
  calc ((J / T : ℕ) : ℝ) * ‖∑ s ∈ range T, eN n ((k * θ ^ s : ℕ) : ℤ)‖ + ‖∑ s ∈ range (J % T), eN n ((k * θ ^ s : ℕ) : ℤ)‖
      ≤ ((J / T : ℕ) : ℝ) * (B * T) + T :=
        add_le_add (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) (h2.trans hmod)
    _ = (((J / T : ℕ) : ℝ) * T) * B + T := by ring
    _ ≤ J * B + T := by nlinarith

end MSP

end E3

namespace E3

namespace MSP

open Finset Real

lemma orderOf_cast_le (n θ : ℕ) (hn : n ≠ 0) (hθ : Nat.Coprime θ n) : orderOf (θ : ZMod n) ≤ n := by
  haveI : NeZero n := ⟨hn⟩
  rw [← ZMod.coe_unitOfCoprime θ hθ, orderOf_units]
  refine (orderOf_le_card_univ).trans ?_
  rw [ZMod.card_units_eq_totient]
  exact Nat.totient_le n

/-- Grouping the nonzero frequencies modulo `∏ T` by their conductor. -/
lemma pattern_sum_le' (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (F : Finset ℕ → ℝ) (hF : ∀ A, 0 ≤ F A) :
    ∑ ξ ∈ Ico 1 (∏ q ∈ T, q), F (T.filter (fun q => ¬ q ∣ ξ))
      ≤ ∑ A ∈ T.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) * F A := by
  classical
  have hmaps : ∀ ξ ∈ Ico 1 (∏ q ∈ T, q), T.filter (fun q => ¬ q ∣ ξ) ∈ T.powerset.filter (fun A => A.Nonempty) := by
    intro ξ hξ
    rw [mem_Ico] at hξ
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
    have hdvd : (∏ q ∈ T, q) ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hT q hq).prime)
      (fun q hq => by have := hne hq; push_neg at this; exact this)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum (fun A hA => ?_)
  have hAT := mem_powerset.1 (mem_filter.1 hA).1
  rw [sum_congr rfl (fun ξ hξ => by rw [(mem_filter.1 hξ).2]), sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hF A)
  have hg0 : 0 < ∏ q ∈ T \ A, q := Finset.prod_pos (fun q hq => (hT q (mem_sdiff.1 hq).1).pos)
  have hNgA : ∏ q ∈ T, q = (∏ q ∈ T \ A, q) * ∏ q ∈ A, q := (prod_sdiff hAT).symm
  have hsub : (Ico 1 (∏ q ∈ T, q)).filter (fun ξ => T.filter (fun q => ¬ q ∣ ξ) = A)
      ⊆ (range (∏ q ∈ T, q)).filter (fun ξ => (∏ q ∈ T \ A, q) ∣ ξ) := by
    intro ξ hξ
    rw [mem_filter, mem_Ico] at hξ
    rw [mem_filter, mem_range]
    refine ⟨hξ.1.2, Finset.prod_primes_dvd ξ (fun q hq => (hT q (mem_sdiff.1 hq).1).prime) ?_⟩
    intro q hq
    rw [mem_sdiff] at hq
    by_contra hnd
    apply hq.2; rw [← hξ.2]; exact mem_filter.2 ⟨hq.1, hnd⟩
  have hcard := (card_le_card hsub).trans (card_dvd_range_le _ _ hg0 (hNgA ▸ dvd_mul_right _ _))
  have hdiv : (∏ q ∈ T, q) / (∏ q ∈ T \ A, q) = ∏ q ∈ A, q := by
    rw [hNgA, Nat.mul_div_cancel_left _ hg0]
  rw [hdiv] at hcard
  exact_mod_cast hcard

/-- **Level of distribution for progressions of exponents.** For a set `D` of odd primes with
`N = ∏ D`, exponents `a_i = β_i + M j_i` (`j_i < J`), and Bourgain's hypothesis on every conductor
`m_A = ∏ A` (`A ⊆ D` nonempty): `|N · #{a : ∑ 2^{a_i} ≡ R (mod N)} − J^K| ≤ ∑_A m_A (J m_A^{-δ} + m_A)^K`. -/
theorem count_level (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Finset ℕ) (K M J R : ℕ) (β : Fin K → ℕ), (∀ p ∈ D, p.Prime ∧ p ≠ 2) → 0 < M →
      (∀ A ⊆ D, A.Nonempty → ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε < orderOf (((2 ^ M : ℕ) : ℕ) : ZMod (∏ q ∈ A, q))) →
      |((∏ p ∈ D, p : ℕ) : ℝ) * (((Fintype.piFinset (fun i => (range J).image (fun j => β i + M * j))).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ p ∈ D, p) = R % (∏ p ∈ D, p))).card : ℝ) - (J : ℝ) ^ K|
        ≤ ∑ A ∈ D.powerset.filter (fun A => A.Nonempty),
            ((∏ q ∈ A, q : ℕ) : ℝ) * ((J : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (-δ) + ((∏ q ∈ A, q : ℕ) : ℝ)) ^ K := by
  classical
  obtain ⟨δ, hδ, hb⟩ := bourgain_orbit hB ε hε
  refine ⟨δ, hδ, fun D K M J R β hD hM hord => ?_⟩
  have hDP : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  set N := ∏ p ∈ D, p with hNdef
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hD p hp).1.ne_zero)
  set S : Fin K → Finset ℕ := fun i => (range J).image (fun j => β i + M * j) with hS
  have hinj : ∀ i, Set.InjOn (fun j => β i + M * j) (range J) := by
    intro i x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  have hcardS : ∀ i, ((S i).card : ℝ) = J := by
    intro i; simp only [hS]; rw [card_image_of_injOn (hinj i), card_range]
  have hF := count_hits_fourier S N hN0 R
  have hsplit : range N = insert 0 (Ico 1 N) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hF
  have h0 : eN N (-((0 : ℕ) * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (((0 : ℕ) : ℤ) * 2 ^ a : ℤ) = (J : ℂ) ^ K := by
    simp only [Nat.cast_zero, zero_mul, neg_zero, eN_zero, one_mul, sum_const, nsmul_eq_mul, mul_one]
    rw [prod_congr rfl (fun i _ => by rw [show ((S i).card : ℂ) = (J : ℂ) by exact_mod_cast hcardS i])]
    simp
  rw [h0] at hF
  -- per-frequency bound
  set F : Finset ℕ → ℝ := fun A =>
    ((J : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (-δ) + ((∏ q ∈ A, q : ℕ) : ℝ)) ^ K with hFdef
  have hF0 : ∀ A, 0 ≤ F A := fun A => by simp only [hFdef]; positivity
  have hfreq : ∀ ξ ∈ Ico 1 N, ‖eN N (-(ξ * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖
      ≤ F (D.filter (fun q => ¬ q ∣ ξ)) := by
    intro ξ hξ
    rw [mem_Ico] at hξ
    rw [norm_mul, norm_eN, one_mul, norm_prod]
    set A := D.filter (fun q => ¬ q ∣ ξ) with hA
    have hAD : A ⊆ D := filter_subset _ _
    have hAne : A.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, hA, filter_eq_empty_iff] at hne
      have hdvd : N ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hD q hq).1.prime)
        (fun q hq => by have := hne hq; push_neg at this; exact this)
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    set g := ∏ q ∈ D.filter (fun q => q ∣ ξ), q with hg
    set m := ∏ q ∈ A, q with hm
    have hNgm : N = g * m := (prod_filter_mul_prod_filter_not D (fun q => q ∣ ξ) (f := fun q => q)).symm
    have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hD q (mem_filter.1 hq).1).1.ne_zero)
    have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hD q (hAD hq)).1.ne_zero)
    have hgξ : g ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hD q (mem_filter.1 hq).1).1.prime)
      (fun q hq => (mem_filter.1 hq).2)
    obtain ⟨ξ', hξ'⟩ := hgξ
    have hcop : Nat.Coprime ξ' m := by
      apply Nat.Coprime.prod_right
      intro q hq
      rw [hA, mem_filter] at hq
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hD q hq.1).1]
      intro hd; exact hq.2 (hξ' ▸ Dvd.dvd.mul_left hd g)
    have hmodd : Odd m := odd_prod_primes A (fun q hq => hD q (hAD hq))
    have h2m : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hmodd
    have hθ : Nat.Coprime (2 ^ M) m := Nat.Coprime.pow_left M h2m
    have hT := hord A hAD hAne
    have hTle : (orderOf (((2 ^ M : ℕ) : ℕ) : ZMod m) : ℝ) ≤ m := by
      exact_mod_cast orderOf_cast_le m (2 ^ M) hm0 hθ
    have hcoord : ∀ i, ‖∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖ ≤ (J : ℝ) * (m : ℝ) ^ (-δ) + m := by
      intro i
      simp only [hS]
      rw [sum_image (hinj i)]
      have hred : ∀ j, eN N ((ξ : ℤ) * 2 ^ (β i + M * j)) = eN m (((ξ' * 2 ^ β i) * (2 ^ M) ^ j : ℕ) : ℤ) := by
        intro j
        rw [hNgm, hξ', show ((g * ξ' : ℕ) : ℤ) * 2 ^ (β i + M * j) = (g : ℤ) * (((ξ' * 2 ^ β i) * (2 ^ M) ^ j : ℕ) : ℤ) by
          push_cast; rw [pow_add, pow_mul]; ring]
        exact HU.eN_mul_left g m hg0 _
      simp only [hred]
      have hk : Nat.Coprime (ξ' * 2 ^ β i) m := Nat.coprime_mul_iff_left.2 ⟨hcop, Nat.Coprime.pow_left _ h2m⟩
      have hb1 := hb m (2 ^ M) (ξ' * 2 ^ β i) hm0 hθ hk hT
      have hb2 := orbit_incomplete m (2 ^ M) (ξ' * 2 ^ β i) J hm0 hθ _ hb1
      linarith
    calc ∏ i, ‖∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖ ≤ ∏ _i : Fin K, ((J : ℝ) * (m : ℝ) ^ (-δ) + m) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcoord i)
      _ = F A := by rw [prod_const, card_univ, Fintype.card_fin]
  -- combine
  have hrew : (N : ℂ) * ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card - (J : ℂ) ^ K
      = ∑ ξ ∈ Ico 1 N, eN N (-(ξ * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ) := by
    rw [hF]; ring
  have hnorm : |((N : ℕ) : ℝ) * (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card : ℝ) - (J : ℝ) ^ K|
      = ‖(N : ℂ) * ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card - (J : ℂ) ^ K‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; ring
  rw [hnorm, hrew]
  refine (norm_sum_le _ _).trans ((sum_le_sum hfreq).trans ?_)
  exact pattern_sum_le' D hDP F hF0

/-- **Level of distribution for progressions of exponents.** For a set `D` of odd primes with
`N = ∏ D`, exponents `a_i = β_i + M j_i` (`j_i < J`), and Bourgain's hypothesis on every conductor
`m_A = ∏ A` (`A ⊆ D` nonempty): `|N · #{a : ∑ 2^{a_i} ≡ R (mod N)} − J^K| ≤ ∑_A m_A (J m_A^{-δ} + m_A)^K`. -/
theorem count_levelV (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Finset ℕ) (K M R : ℕ) (Jv β : Fin K → ℕ), (∀ p ∈ D, p.Prime ∧ p ≠ 2) → 0 < M →
      (∀ A ⊆ D, A.Nonempty → ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε < orderOf (((2 ^ M : ℕ) : ℕ) : ZMod (∏ q ∈ A, q))) →
      |((∏ p ∈ D, p : ℕ) : ℝ) * (((Fintype.piFinset (fun i => (range (Jv i)).image (fun j => β i + M * j))).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ p ∈ D, p) = R % (∏ p ∈ D, p))).card : ℝ) - ∏ i, (Jv i : ℝ)|
        ≤ ∑ A ∈ D.powerset.filter (fun A => A.Nonempty),
            ((∏ q ∈ A, q : ℕ) : ℝ) * ∏ i, ((Jv i : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (-δ) + ((∏ q ∈ A, q : ℕ) : ℝ)) := by
  classical
  obtain ⟨δ, hδ, hb⟩ := bourgain_orbit hB ε hε
  refine ⟨δ, hδ, fun D K M R Jv β hD hM hord => ?_⟩
  have hDP : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  set N := ∏ p ∈ D, p with hNdef
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hD p hp).1.ne_zero)
  set S : Fin K → Finset ℕ := fun i => (range (Jv i)).image (fun j => β i + M * j) with hS
  have hinj : ∀ i, Set.InjOn (fun j => β i + M * j) (range (Jv i)) := by
    intro i x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  have hcardS : ∀ i, ((S i).card : ℝ) = Jv i := by
    intro i; simp only [hS]; rw [card_image_of_injOn (hinj i), card_range]
  have hF := count_hits_fourier S N hN0 R
  have hsplit : range N = insert 0 (Ico 1 N) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hF
  have h0 : eN N (-((0 : ℕ) * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (((0 : ℕ) : ℤ) * 2 ^ a : ℤ) = ∏ i, (Jv i : ℂ) := by
    simp only [Nat.cast_zero, zero_mul, neg_zero, eN_zero, one_mul, sum_const, nsmul_eq_mul, mul_one]
    exact prod_congr rfl (fun i _ => by exact_mod_cast hcardS i)
  rw [h0] at hF
  -- per-frequency bound
  set F : Finset ℕ → ℝ := fun A =>
    ∏ i, ((Jv i : ℝ) * ((∏ q ∈ A, q : ℕ) : ℝ) ^ (-δ) + ((∏ q ∈ A, q : ℕ) : ℝ)) with hFdef
  have hF0 : ∀ A, 0 ≤ F A := fun A => by simp only [hFdef]; positivity
  have hfreq : ∀ ξ ∈ Ico 1 N, ‖eN N (-(ξ * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖
      ≤ F (D.filter (fun q => ¬ q ∣ ξ)) := by
    intro ξ hξ
    rw [mem_Ico] at hξ
    rw [norm_mul, norm_eN, one_mul, norm_prod]
    set A := D.filter (fun q => ¬ q ∣ ξ) with hA
    have hAD : A ⊆ D := filter_subset _ _
    have hAne : A.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, hA, filter_eq_empty_iff] at hne
      have hdvd : N ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hD q hq).1.prime)
        (fun q hq => by have := hne hq; push_neg at this; exact this)
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    set g := ∏ q ∈ D.filter (fun q => q ∣ ξ), q with hg
    set m := ∏ q ∈ A, q with hm
    have hNgm : N = g * m := (prod_filter_mul_prod_filter_not D (fun q => q ∣ ξ) (f := fun q => q)).symm
    have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hD q (mem_filter.1 hq).1).1.ne_zero)
    have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hD q (hAD hq)).1.ne_zero)
    have hgξ : g ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hD q (mem_filter.1 hq).1).1.prime)
      (fun q hq => (mem_filter.1 hq).2)
    obtain ⟨ξ', hξ'⟩ := hgξ
    have hcop : Nat.Coprime ξ' m := by
      apply Nat.Coprime.prod_right
      intro q hq
      rw [hA, mem_filter] at hq
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hD q hq.1).1]
      intro hd; exact hq.2 (hξ' ▸ Dvd.dvd.mul_left hd g)
    have hmodd : Odd m := odd_prod_primes A (fun q hq => hD q (hAD hq))
    have h2m : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hmodd
    have hθ : Nat.Coprime (2 ^ M) m := Nat.Coprime.pow_left M h2m
    have hT := hord A hAD hAne
    have hTle : (orderOf (((2 ^ M : ℕ) : ℕ) : ZMod m) : ℝ) ≤ m := by
      exact_mod_cast orderOf_cast_le m (2 ^ M) hm0 hθ
    have hcoord : ∀ i, ‖∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖ ≤ (Jv i : ℝ) * (m : ℝ) ^ (-δ) + m := by
      intro i
      simp only [hS]
      rw [sum_image (hinj i)]
      have hred : ∀ j, eN N ((ξ : ℤ) * 2 ^ (β i + M * j)) = eN m (((ξ' * 2 ^ β i) * (2 ^ M) ^ j : ℕ) : ℤ) := by
        intro j
        rw [hNgm, hξ', show ((g * ξ' : ℕ) : ℤ) * 2 ^ (β i + M * j) = (g : ℤ) * (((ξ' * 2 ^ β i) * (2 ^ M) ^ j : ℕ) : ℤ) by
          push_cast; rw [pow_add, pow_mul]; ring]
        exact HU.eN_mul_left g m hg0 _
      simp only [hred]
      have hk : Nat.Coprime (ξ' * 2 ^ β i) m := Nat.coprime_mul_iff_left.2 ⟨hcop, Nat.Coprime.pow_left _ h2m⟩
      have hb1 := hb m (2 ^ M) (ξ' * 2 ^ β i) hm0 hθ hk hT
      have hb2 := orbit_incomplete m (2 ^ M) (ξ' * 2 ^ β i) (Jv i) hm0 hθ _ hb1
      linarith
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hcoord i)
  -- combine
  have hrew : (N : ℂ) * ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card - ∏ i, (Jv i : ℂ)
      = ∑ ξ ∈ Ico 1 N, eN N (-(ξ * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ) := by
    rw [hF]; ring
  have hnorm : |((N : ℕ) : ℝ) * (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card : ℝ) - ∏ i, (Jv i : ℝ)|
      = ‖(N : ℂ) * ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card - ∏ i, (Jv i : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; ring
  rw [hnorm, hrew]
  refine (norm_sum_le _ _).trans ((sum_le_sum hfreq).trans ?_)
  exact pattern_sum_le' D hDP F hF0

end MSP

end E3
