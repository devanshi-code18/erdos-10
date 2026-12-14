import E3.MSPAsymp

/-!
# Theorem 10.31 (MS♮), piece P_c: middle-prime facts, the bad singleton and the correction bound
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-! ## Middle primes -/

lemma ord2_lt_self {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ord2 q < q := by
  have h1 := Nat.le_of_dvd (by have := hq.two_le; omega) (HU.ord2_dvd_sub_one hq hq2)
  have := hq.two_le
  omega

lemma mid_gt_Z1 {c' η b : ℝ} {H q : ℕ} (h : IsMid c' η b H q) : Z1 c' H < q := by
  have h1 := h.2.2.1
  have h2 : (ord2 q : ℝ) < q := by exact_mod_cast ord2_lt_self h.1 h.2.1
  linarith

lemma mid_pow_le_sqrt {c' η b : ℝ} {H q : ℕ} (hb : 0 < b) (h : IsMid c' η b H q) :
    (q : ℝ) ^ (1 / (2 * b)) ≤ Real.sqrt (ord2 q) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ ord2 q := Nat.cast_nonneg _
  calc (q : ℝ) ^ (1 / (2 * b)) ≤ ((ord2 q : ℝ) ^ b) ^ (1 / (2 * b)) :=
        Real.rpow_le_rpow hq0 h.2.2.2.2.le (by positivity)
    _ = Real.sqrt (ord2 q) := by
        rw [← Real.rpow_mul hd0, Real.sqrt_eq_rpow]; congr 1; field_simp

lemma mid_pow_lt_quarter {c' η b : ℝ} {H q : ℕ} (hb : 0 < b) (h : IsMid c' η b H q) :
    (q : ℝ) ^ (1 / (4 * b)) < (ord2 q : ℝ) ^ (1 / 4 : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ ord2 q := Nat.cast_nonneg _
  calc (q : ℝ) ^ (1 / (4 * b)) < ((ord2 q : ℝ) ^ b) ^ (1 / (4 * b)) :=
        Real.rpow_lt_rpow hq0 h.2.2.2.2 (by positivity)
    _ = (ord2 q : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hd0]; congr 1; field_simp

lemma prod_le_of_subset' (A B : Finset ℕ) (hAB : A ⊆ B) (hB : ∀ q ∈ B, 1 ≤ q) :
    ∏ q ∈ A, (q : ℝ) ≤ ∏ q ∈ B, (q : ℝ) := by
  rw [← prod_sdiff hAB]
  have h1 : (1 : ℝ) ≤ ∏ q ∈ B \ A, (q : ℝ) := by
    calc (1 : ℝ) = ∏ q ∈ B \ A, (1 : ℝ) := by simp
      _ ≤ ∏ q ∈ B \ A, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun q hq => by exact_mod_cast hB q (mem_sdiff.1 hq).1)
  have : 0 ≤ ∏ q ∈ A, (q : ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  nlinarith

/-! ## Rough parts of non-adjacent tests -/

lemma coprime_lcm_right' {a b c : ℕ} (hb : Nat.Coprime a b) (hc : Nat.Coprime a c) :
    Nat.Coprime a (Nat.lcm b c) :=
  Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul b c) (Nat.Coprime.mul_right hb hc)

lemma rough_coprime_noEdge (H q x : ℕ) (hx : x.Prime) (hx2 : x ≠ 2) (hqx : q ≠ x) (hne : ¬ Edge H q x) :
    Nat.Coprime (roughPart (Ycut H) (ord2 q)) (ord2 x) := by
  apply roughPart_coprime
  intro ℓ hℓ hdvd
  apply hne
  refine ⟨hqx, ?_⟩
  rw [Finset.not_disjoint_iff]
  refine ⟨ℓ, hℓ, ?_⟩
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1
  have hx0 : ord2 x ≠ 0 := (ord2_pos' hx hx2).ne'
  exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hℓp, hdvd, hx0⟩, (mem_filter.1 hℓ).2⟩

/-- In an independent set the rough part of `q` is coprime to the orders of the others. -/
lemma rough_coprime_indep (H : ℕ) (S : Finset ℕ) (hind : Indep H S) (hP : ∀ x ∈ S, x.Prime ∧ x ≠ 2)
    (q : ℕ) (hq : q ∈ S) (x : ℕ) (hx : x ∈ S) (hqx : q ≠ x) :
    Nat.Coprime (roughPart (Ycut H) (ord2 q)) (ord2 x) :=
  rough_coprime_noEdge H q x (hP x hx).1 (hP x hx).2 hqx (hind q hq x hx)

lemma ord2_ne_zero' {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ord2 q ≠ 0 := (ord2_pos' hq hq2).ne'

/-- The conditioning ratio of a good test is at least `q^{1/(2b)}`. -/
lemma ratio_ge_of_coprime {c' η b : ℝ} {H q : ℕ} (hb : 0 < b) (hmid : IsMid c' η b H q) (hgood : IsGood H q)
    (L : ℕ) (hcop : Nat.Coprime (roughPart (Ycut H) (ord2 q)) L) :
    (q : ℝ) ^ (1 / (2 * b)) ≤ ((ord2 q / Nat.gcd (ord2 q) L : ℕ) : ℝ) := by
  have hd0 := ord2_ne_zero' hmid.1 hmid.2.1
  have h1 := rough_le_ratio (ord2 q) L _ hd0 (roughPart_dvd _ _ hd0) hcop
  calc (q : ℝ) ^ (1 / (2 * b)) ≤ Real.sqrt (ord2 q) := mid_pow_le_sqrt hb hmid
    _ ≤ roughPart (Ycut H) (ord2 q) := hgood
    _ ≤ _ := by exact_mod_cast h1

/-! ## The bad singleton -/

theorem part_single (hB : BourgainArbitrary) (b : ℝ) (hb : 0 < b) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (q : ℕ) (t : ℕ → ℕ), q.Prime → q ≠ 2 → (q : ℝ) < (ord2 q : ℝ) ^ b →
      cplxMean K (ord2 q) (xS {q} t) ≤ 2 / q := by
  classical
  obtain ⟨K₀, hmpj⟩ := mpj hB b hb 1
  refine ⟨K₀, fun K hK q t hq hq2 hqd => ?_⟩
  have hd := ord2_pos' hq hq2
  rw [cplxMean_eq_count K (ord2 q) hd (fun x => ∀ y ∈ ({q} : Finset ℕ), hit y t x) _ (xS_eq_ite {q} t)]
  have h := hmpj K hK {q} (ord2 q) t (by simp) hd (fun y hy => by
    rw [mem_singleton] at hy; subst hy; exact ⟨hq, hq2, hqd, dvd_refl _⟩)
  rw [prod_singleton, pow_one] at h
  have hdK : (0 : ℝ) < (ord2 q : ℝ) ^ K := by positivity
  rw [div_le_iff₀ hdK]
  calc _ ≤ 2 * (ord2 q : ℝ) ^ K / q := h
    _ = 2 / q * (ord2 q : ℝ) ^ K := by ring

/-! ## Correction supports -/

theorem part_corr (hBGK : BGKPrime) (hB : BourgainArbitrary) :
    ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ η : ℝ, 0 < η → η < 1 → ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (Q : Finset ℕ) (t : ℕ → ℕ), (∀ q ∈ Q, IsMid c' η b H q) →
    ∀ S : Finset ℕ, CorrSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      cplxMean K (lcmOrd S) (xS S t) ≤ 8 * pS S := by
  classical
  intro c' a b hc' hc'3 ha ha2 hb
  have hb0 : 0 < b := by linarith
  obtain ⟨K₁, C₁, hC₁, hiter⟩ := iter_count hBGK (1 / (2 * b)) (by positivity)
  obtain ⟨K₂, hmpj⟩ := mpj hB b hb0 2
  refine ⟨max K₁ K₂, fun K hK η hη hη1 => ?_⟩
  obtain ⟨H₀, hH₀⟩ := recip_small c' a hc' ha (1 / (2 * (C₁ + 1))) (by positivity)
  refine ⟨H₀, fun H hH Q t hQ S hS hprod => ?_⟩
  obtain ⟨S', p, q, hS', hpQ, hqQ, hpg, hqg, hpS', hqS', hpq, hnoe, rfl⟩ := hS
  have hpm := hQ p hpQ
  have hqm := hQ q hqQ
  have hS'm : ∀ x ∈ S', IsMid c' η b H x := fun x hx => hQ x (hS'.1 hx)
  have hpqne : p ≠ q := hpq.1
  have hq_notin : q ∉ S' := hqS'
  have hp_notin : p ∉ insert q S' := by
    rw [mem_insert]; push_neg; exact ⟨hpqne, hpS'⟩
  set S := insert p (insert q S') with hSdef
  have hSP : ∀ x ∈ S, x.Prime ∧ x ≠ 2 := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hpm.1, hpm.2.1⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hqm.1, hqm.2.1⟩
    · exact ⟨(hS'm x hx).1, (hS'm x hx).2.1⟩
  set M := lcmOrd S with hMdef
  have hM : 0 < M := lcmOrd_pos S hSP
  have hdvdM : ∀ x ∈ S, ord2 x ∣ M := fun x hx => Finset.dvd_lcm hx
  rw [cplxMean_eq_count K M hM (fun x => ∀ y ∈ S, hit y t x) _ (xS_eq_ite S t)]
  set E₀ : (Fin K → ℕ) → Prop := fun x => hit p t x ∧ hit q t x with hE₀
  have hfilt : (box K M).filter (fun x => ∀ y ∈ S, hit y t x)
      = (box K M).filter (fun x => E₀ x ∧ ∀ y ∈ S', hit y t x) := by
    apply filter_congr; intro x _
    simp only [hSdef, hE₀, forall_mem_insert]; tauto
  rw [hfilt]
  set D₀ := Nat.lcm (ord2 p) (ord2 q) with hD₀
  have hD₀pos : 0 < D₀ := Nat.lcm_pos (ord2_pos' hpm.1 hpm.2.1) (ord2_pos' hqm.1 hqm.2.1)
  have hD₀M : D₀ ∣ M := Nat.lcm_dvd (hdvdM p (mem_insert_self _ _))
    (hdvdM q (mem_insert_of_mem (mem_insert_self _ _)))
  have hdep : DepMod D₀ E₀ := depMod_and (depMod_hit p D₀ t (Nat.dvd_lcm_left _ _))
    (depMod_hit q D₀ t (Nat.dvd_lcm_right _ _))
  have hW : ∀ x ∈ S', x.Prime ∧ x ≠ 2 ∧ ord2 x ∣ M := fun x hx =>
    ⟨(hS'm x hx).1, (hS'm x hx).2.1, hdvdM x (mem_insert_of_mem (mem_insert_of_mem hx))⟩
  have hrat : ∀ x ∈ S', (x : ℝ) ^ (1 / (2 * b)) ≤
      ((ord2 x / Nat.gcd (ord2 x) (Nat.lcm D₀ (lcmOrd (S'.erase x))) : ℕ) : ℝ) := by
    intro x hx
    apply ratio_ge_of_coprime hb0 (hS'm x hx) (hS'.2.1 x hx)
    apply coprime_lcm_right'
    · apply coprime_lcm_right'
      · exact rough_coprime_noEdge H x p hpm.1 hpm.2.1 (fun h => hpS' (h ▸ hx))
          (fun he => (hnoe x hx).1 ⟨he.1.symm, by rw [disjoint_comm]; exact he.2⟩)
      · exact rough_coprime_noEdge H x q hqm.1 hqm.2.1 (fun h => hqS' (h ▸ hx))
          (fun he => (hnoe x hx).2 ⟨he.1.symm, by rw [disjoint_comm]; exact he.2⟩)
    · apply coprime_finset_lcm
      intro y hy
      exact rough_coprime_indep H S' hS'.2.2 (fun z hz => ⟨(hS'm z hz).1, (hS'm z hz).2.1⟩) x hx y
        (mem_of_mem_erase hy) (Ne.symm (ne_of_mem_erase hy))
  have hit1 := (hiter K (le_trans (le_max_left _ _) hK) M D₀ t E₀ S' hM hD₀pos hD₀M hW hdep hrat).1
  -- the pair
  have hpair : (((box K M).filter E₀).card : ℝ) ≤ 2 ^ 2 * (M : ℝ) ^ K / ((p : ℝ) * q) := by
    have h := hmpj K (le_trans (le_max_right _ _) hK) {p, q} M t
      (by rw [card_pair hpqne]) hM (fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · exact ⟨hpm.1, hpm.2.1, hpm.2.2.2.2, hdvdM x (mem_insert_self _ _)⟩
        · rw [mem_singleton] at hx; subst hx
          exact ⟨hqm.1, hqm.2.1, hqm.2.2.2.2, hdvdM x (mem_insert_of_mem (mem_insert_self _ _))⟩)
    rw [prod_pair hpqne] at h
    have hf : (box K M).filter E₀ = (box K M).filter (fun x => ∀ y ∈ ({p, q} : Finset ℕ), hit y t x) := by
      apply filter_congr; intro x _; simp [hE₀]
    rw [hf]; exact h
  -- the product
  have hS'Z : ∀ x ∈ S', Z1 c' H < x := fun x hx => mid_gt_Z1 (hS'm x hx)
  have hS'prod : (∏ x ∈ S', (x : ℝ)) ≤ (H : ℝ) ^ a :=
    (prod_le_of_subset' S' S ((subset_insert q S').trans (subset_insert p _))
      (fun x hx => (hSP x hx).1.one_le)).trans hprod
  have hrec := hH₀ H hH S' hS'Z hS'prod
  have hC1s : C₁ * ∑ x ∈ S', 1 / (x : ℝ) ≤ 1 / 2 := by
    have h0 : 0 ≤ ∑ x ∈ S', 1 / (x : ℝ) := sum_nonneg (fun _ _ => by positivity)
    calc C₁ * ∑ x ∈ S', 1 / (x : ℝ) ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hrec hC₁
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hprodW := prod_hi_le S' C₁ hC₁ (fun x hx => (hS'm x hx).1.pos) hC1s
  have hprodW2 : ∏ x ∈ S', (1 / (x : ℝ) + C₁ / (x : ℝ) ^ 2) ≤ 2 * pS S' := by
    have := pS_nonneg S'
    nlinarith
  have hpS : pS S = 1 / (p : ℝ) * (1 / (q : ℝ) * pS S') := by
    unfold pS; rw [hSdef, prod_insert hp_notin, prod_insert hq_notin]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpm.1.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqm.1.pos
  have hMK : (0 : ℝ) < (M : ℝ) ^ K := by positivity
  rw [div_le_iff₀ hMK, hpS]
  have hE0 : (0 : ℝ) ≤ (((box K M).filter E₀).card : ℝ) := Nat.cast_nonneg _
  calc _ ≤ (((box K M).filter E₀).card : ℝ) * ∏ x ∈ S', (1 / (x : ℝ) + C₁ / (x : ℝ) ^ 2) := hit1
    _ ≤ (2 ^ 2 * (M : ℝ) ^ K / ((p : ℝ) * q)) * (2 * pS S') :=
        mul_le_mul hpair hprodW2 (prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 8 * (1 / (p : ℝ) * (1 / (q : ℝ) * pS S')) * (M : ℝ) ^ K := by field_simp; ring

end MSP

end E3
