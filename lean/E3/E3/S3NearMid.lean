import E3.StripleInterface
import E3.MSnatNonInd
import ErdosE0.Analytic

/-!
# Theorem S‴: near-middle tails (`NearMidMass`)

For `q` with `ord_q(2) ≥ N^η` and relative order `< N^{η/2}`, the divisor `g = gcd(ord_q(2), P_mid)` of
`P_mid` exceeds `N^{η/2}` and `q ≡ 1 (mod g)`. Elementary: the primes `q ≤ A₁N` with `q ≡ 1 (mod g)` have
reciprocal mass `≤ (1 + log(A₁N))/g` (no Brun–Titchmarsh), and Rankin gives
`∑_{g ∣ P_mid, g > T} 1/g ≤ T^{-1/2} ∏_{ℓ ∣ P_mid}(1 − ℓ^{-1/2})^{-1} ≤ T^{-1/2} 4^K P_mid^{η/16}`.
-/

namespace E3.S3.NM

open Finset Real

/-- `(1 − ℓ^{-1/2})^{-1} ≤ 4` for `ℓ ≥ 2`. -/
theorem euler_factor_le_four {ℓ : ℝ} (hℓ : 2 ≤ ℓ) : (1 - ℓ ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
  have h1 : ℓ ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hℓ (by norm_num)
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (by positivity)]
    have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have h0 : 0 < 1 - ℓ ^ (-(1 / 2 : ℝ)) := by linarith
  rw [inv_le_iff_one_le_mul₀ h0]; linarith

/-- `(1 − ℓ^{-1/2})^{-1} ≤ ℓ^δ` for `ℓ ≥ max 4 (4/δ²)`. -/
theorem euler_factor_le_rpow {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ4 : 4 ≤ ℓ) (hℓδ : 4 / δ ^ 2 ≤ ℓ) :
    (1 - ℓ ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ℓ ^ δ := by
  have hℓ0 : 0 < ℓ := by linarith
  set u := ℓ ^ (-(1 / 2 : ℝ))
  have hu0 : 0 < u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    have h1 : u ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hℓ4 (by norm_num)
    have h2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have huδ : u ≤ δ / 2 := by
    have h1 : u ≤ (4 / δ ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hℓδ (by norm_num)
    have h2 : (4 / δ ^ 2) ^ (-(1 / 2 : ℝ)) = δ / 2 := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq hδ.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp
    linarith
  have hlog : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le hℓ0]; have := Real.exp_one_lt_d9; linarith
  have hexp : 1 + δ * Real.log ℓ ≤ ℓ ^ δ := by
    rw [Real.rpow_def_of_pos hℓ0]
    have := Real.add_one_le_exp (Real.log ℓ * δ)
    linarith
  have h0 : 0 < 1 - u := by linarith
  rw [inv_le_iff_one_le_mul₀ h0]
  have h3 : 1 ≤ (1 + δ * Real.log ℓ) * (1 - u) := by
    have : u ≤ δ * Real.log ℓ * (1 - u) := by
      have : δ / 2 ≤ δ * Real.log ℓ * (1 - u) := by
        have h4 : δ ≤ δ * Real.log ℓ := by nlinarith
        nlinarith
      linarith
    nlinarith
  calc (1 : ℝ) ≤ (1 + δ * Real.log ℓ) * (1 - u) := h3
    _ ≤ ℓ ^ δ * (1 - u) := mul_le_mul_of_nonneg_right hexp h0.le

/-- The Euler product over the prime factors of `n` is at most `4^K n^δ`. -/
theorem euler_prod_le (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK4 : (4 : ℝ) ≤ K) (hKδ : 4 / δ ^ 2 ≤ K)
    (n : ℕ) (hn : n ≠ 0) :
    ∏ ℓ ∈ n.primeFactors, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 ^ K * (n : ℝ) ^ δ := by
  classical
  set L := n.primeFactors
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun ℓ => ℓ ≤ K)
    (fun ℓ : ℕ => (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)
  have hfac0 : ∀ ℓ ∈ L, 0 ≤ (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    intro ℓ hℓ
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
    have := euler_factor_le_four h2
    apply inv_nonneg.2
    have h1 : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have hsmall : ∏ ℓ ∈ L.filter (fun ℓ => ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 ^ K := by
    calc ∏ ℓ ∈ L.filter (fun ℓ => ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
        ≤ ∏ _ℓ ∈ L.filter (fun ℓ => ℓ ≤ K), (4 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun ℓ hℓ => hfac0 ℓ (Finset.mem_filter.1 hℓ).1)
          intro ℓ hℓ
          exact euler_factor_le_four (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1).two_le)
      _ = 4 ^ (L.filter (fun ℓ => ℓ ≤ K)).card := Finset.prod_const _
      _ ≤ 4 ^ K := by
          apply pow_le_pow_right₀ (by norm_num)
          have : L.filter (fun ℓ => ℓ ≤ K) ⊆ Finset.Icc 1 K := fun ℓ hℓ =>
            Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hℓ).1).one_lt.le,
              (Finset.mem_filter.1 hℓ).2⟩
          have h := Finset.card_le_card this
          rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  have hlarge : ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ (n : ℝ) ^ δ := by
    have hdvd : (∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), ℓ) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hle : (∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), ℓ) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hleR : (∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (ℓ : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hle
    calc ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
        ≤ ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (ℓ : ℝ) ^ δ := by
          apply Finset.prod_le_prod₀ (fun ℓ hℓ => hfac0 ℓ (Finset.mem_filter.1 hℓ).1)
          intro ℓ hℓ
          have hKl : (K : ℝ) ≤ ℓ := by exact_mod_cast (not_le.1 (Finset.mem_filter.1 hℓ).2).le
          exact euler_factor_le_rpow hδ (hK4.trans hKl) (hKδ.trans hKl)
      _ = (∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (ℓ : ℝ)) ^ δ :=
          (Erdos10.E0.prod_rpow_of_nonneg' _ _ (fun _ _ => Nat.cast_nonneg _) δ).symm
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hleR hδ.le
  rw [← hsplit]
  have h0 : 0 ≤ ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
    Finset.prod_nonneg fun ℓ hℓ => hfac0 ℓ (Finset.mem_filter.1 hℓ).1
  calc _ ≤ 4 ^ K * ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ≤ K), (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right hsmall h0
    _ ≤ 4 ^ K * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hlarge (by positivity)

/-- Rankin for large divisors: `∑_{g ∈ G} 1/g ≤ T^{-1/2} 4^K n^δ` for divisors `g > T` of `n`. -/
theorem large_divisors (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK4 : (4 : ℝ) ≤ K) (hKδ : 4 / δ ^ 2 ≤ K)
    (n : ℕ) (hn : n ≠ 0) (T : ℝ) (hT : 0 < T) (G : Finset ℕ) (hG : ∀ g ∈ G, g ∣ n ∧ T < g) :
    ∑ g ∈ G, (1 : ℝ) / g ≤ T ^ (-(1 / 2 : ℝ)) * (4 ^ K * (n : ℝ) ^ δ) := by
  have h1 : ∀ g ∈ G, (1 : ℝ) / g ≤ T ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro g hg
    have hg0 : (0 : ℝ) < g := lt_trans hT (hG g hg).2
    have e : (1 : ℝ) / g = (g : ℝ) ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hg0, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hT (hG g hg).2.le (by norm_num)
  have h2 := Erdos10.E0.smooth_rpow_sum n.primeFactors (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ) G
    (fun g hg => ⟨fun h0 => by
        have := (hG g hg).2; rw [h0, Nat.cast_zero] at this; linarith,
      Nat.primeFactors_mono (hG g hg).1 hn⟩) (s := 1 / 2) (by norm_num)
  have h3 := euler_prod_le δ hδ K hK4 hKδ n hn
  calc ∑ g ∈ G, (1 : ℝ) / g ≤ ∑ g ∈ G, T ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum h1
    _ = T ^ (-(1 / 2 : ℝ)) * ∑ g ∈ G, (g : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ T ^ (-(1 / 2 : ℝ)) * (4 ^ K * (n : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-- Primes `q ≡ 1 (mod g)` up to `z`: reciprocal mass `≤ (1 + log z)/g`. -/
theorem progression_mass (Qs : Finset ℕ) (g : ℕ) (hg : 1 ≤ g) (z : ℝ) (hz : 1 ≤ z)
    (hQ : ∀ q ∈ Qs, 2 ≤ q ∧ g ∣ q - 1 ∧ (q : ℝ) ≤ z) :
    ∑ q ∈ Qs, (1 : ℝ) / q ≤ (1 + Real.log z) / g := by
  have hinj : Set.InjOn (fun q : ℕ => q - 1) (Qs : Set ℕ) := by
    intro q hq q' hq' h
    have := (hQ q hq).1; have := (hQ q' hq').1
    simp only at h; omega
  have h1 : ∑ q ∈ Qs, (1 : ℝ) / q ≤ ∑ m ∈ Qs.image (fun q : ℕ => q - 1), (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun q hq => ?_
    have h2 := (hQ q hq).1
    have hc : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    have : (1 : ℝ) ≤ q - 1 := by have : (2 : ℝ) ≤ q := by exact_mod_cast h2
                                 linarith
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine h1.trans (E3.MS.NI.sum_inv_multiples _ g hg z hz ?_)
  intro m hm
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨h2, hdvd, hqz⟩ := hQ q hq
  refine ⟨hdvd, by omega, ?_⟩
  have hc : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc]; linarith

open Classical in
/-- **`NearMidMass`** (E3's statement, verbatim; no named inputs). -/
theorem nearMidMass : NearMidMass := by
  intro η hη hη1 A₁ hA₁
  set δ := η / 16
  have hδ : 0 < δ := by positivity
  set K : ℕ := ⌈4 / δ ^ 2⌉₊ + 4
  have hK4 : (4 : ℝ) ≤ K := by simp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈4 / δ ^ 2⌉₊]
  have hKδ : 4 / δ ^ 2 ≤ K := by
    simp only [K]; push_cast; linarith [Nat.le_ceil (4 / δ ^ 2)]
  have hlA : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁
  set M := (1 + Real.log A₁ + 32 / η) * 4 ^ K
  have hM1 : 1 ≤ M := by
    have h4 : (1 : ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 1 + Real.log A₁ + 32 / η := by have : 0 ≤ 32 / η := by positivity
                                                    linarith
    nlinarith
  refine ⟨max 2 (M ^ (32 / η)), fun N hN P Pmid hP hPm1 hPmN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNM : M ≤ (N : ℝ) ^ (η / 32) := by
    have h := le_trans (le_max_right _ _) hN
    calc M = (M ^ (32 / η)) ^ (η / 32) := by
          rw [← Real.rpow_mul (by linarith)]; field_simp; rw [Real.rpow_one]
      _ ≤ (N : ℝ) ^ (η / 32) := Real.rpow_le_rpow (by positivity) h (by positivity)
  set T := (N : ℝ) ^ (η / 2)
  have hT0 : 0 < T := by positivity
  set F := P.filter (fun q : ℕ => (q : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ η ≤ ord2 q ∧
    (relOrd q Pmid : ℝ) < (N : ℝ) ^ (η / 2))
  set gf : ℕ → ℕ := fun q => Nat.gcd (ord2 q) Pmid
  -- facts about q ∈ F
  have hfact : ∀ q ∈ F, 2 ≤ q ∧ gf q ∣ q - 1 ∧ (q : ℝ) ≤ A₁ * N ∧ gf q ∣ Pmid ∧ T < gf q := by
    intro q hq
    obtain ⟨hqP, hqA, hqη, hrel⟩ := Finset.mem_filter.1 hq
    obtain ⟨hqp, hq2⟩ := hP q hqP
    haveI : Fact q.Prime := ⟨hqp⟩
    have hd : ord2 q ∣ q - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hqp hq2))
    have hd0 : 0 < ord2 q := ord2_pos' hqp hq2
    have hgd : gf q ∣ ord2 q := Nat.gcd_dvd_left _ _
    have hg0 : 0 < gf q := Nat.gcd_pos_of_pos_left _ hd0
    refine ⟨hqp.two_le, hgd.trans hd, hqA, Nat.gcd_dvd_right _ _, ?_⟩
    -- d = g · relOrd
    have hmul : (ord2 q : ℝ) = (gf q : ℝ) * (relOrd q Pmid : ℝ) := by
      unfold relOrd
      have := Nat.mul_div_cancel' hgd
      exact_mod_cast this.symm
    have hrel0 : (0 : ℝ) < relOrd q Pmid := by
      unfold relOrd
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg0
    have hNη : (N : ℝ) ^ η = T * T := by
      simp only [T]; rw [← Real.rpow_add hN0]; ring_nf
    by_contra hcon
    push_neg at hcon
    have : (ord2 q : ℝ) < T * T := by
      rw [hmul]
      calc (gf q : ℝ) * (relOrd q Pmid : ℝ) ≤ T * (relOrd q Pmid : ℝ) :=
            mul_le_mul_of_nonneg_right hcon hrel0.le
        _ < T * T := mul_lt_mul_of_pos_left hrel hT0
    linarith
  -- group by g
  set G := F.image gf
  have hz1 : (1 : ℝ) ≤ A₁ * N := by nlinarith
  have hgroup : ∑ q ∈ F, (1 : ℝ) / q ≤ ∑ g ∈ G, (1 + Real.log (A₁ * N)) / g := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := gf) (t := G) (fun q hq => Finset.mem_image_of_mem _ hq)]
    refine Finset.sum_le_sum fun g hg => ?_
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hg
    have hg1 : 1 ≤ gf q0 := by
      have := (hfact q0 hq0).2.2.2.2
      have h1 : (1 : ℝ) ≤ T := Real.one_le_rpow (by linarith) (by positivity)
      have : (1 : ℝ) < gf q0 := lt_of_le_of_lt h1 this
      exact_mod_cast this.le
    apply progression_mass _ (gf q0) hg1 (A₁ * N) hz1
    intro q hq
    obtain ⟨hqF, hqg⟩ := Finset.mem_filter.1 hq
    obtain ⟨h2, hdvd, hqA, -, -⟩ := hfact q hqF
    exact ⟨h2, hqg ▸ hdvd, hqA⟩
  have hG : ∀ g ∈ G, g ∣ Pmid ∧ T < g := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨(hfact q hq).2.2.2.1, (hfact q hq).2.2.2.2⟩
  have hPm0 : Pmid ≠ 0 := by omega
  have hrank := large_divisors δ hδ K hK4 hKδ Pmid hPm0 T hT0 G hG
  have hlogAN : 0 ≤ 1 + Real.log (A₁ * N) := by have := Real.log_nonneg hz1; linarith
  have hsumG : ∑ g ∈ G, (1 + Real.log (A₁ * N)) / g = (1 + Real.log (A₁ * N)) * ∑ g ∈ G, (1 : ℝ) / g := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
  -- numerics
  have hPmδ : (Pmid : ℝ) ^ δ ≤ (N : ℝ) ^ δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hPmN) hδ.le
  have hlogN : Real.log N ≤ (N : ℝ) ^ (η / 32) / (η / 32) :=
    Erdos10.E0.log_le_rpow_div hN0 (by positivity)
  have hlogsplit : Real.log (A₁ * N) = Real.log A₁ + Real.log N :=
    Real.log_mul (by linarith) hN0.ne'
  have hN32 : 1 ≤ (N : ℝ) ^ (η / 32) := Real.one_le_rpow (by linarith) (by positivity)
  have hfirst : (1 + Real.log (A₁ * N)) * 4 ^ K ≤ (N : ℝ) ^ (η / 16) := by
    have h1 : 1 + Real.log (A₁ * N) ≤ (1 + Real.log A₁ + 32 / η) * (N : ℝ) ^ (η / 32) := by
      rw [hlogsplit]
      have e : (N : ℝ) ^ (η / 32) / (η / 32) = 32 / η * (N : ℝ) ^ (η / 32) := by field_simp
      rw [e] at hlogN
      nlinarith
    have e2 : (N : ℝ) ^ (η / 16) = (N : ℝ) ^ (η / 32) * (N : ℝ) ^ (η / 32) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [e2]
    calc (1 + Real.log (A₁ * N)) * 4 ^ K ≤ ((1 + Real.log A₁ + 32 / η) * (N : ℝ) ^ (η / 32)) * 4 ^ K :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M * (N : ℝ) ^ (η / 32) := by simp only [M]; ring
      _ ≤ (N : ℝ) ^ (η / 32) * (N : ℝ) ^ (η / 32) := mul_le_mul_of_nonneg_right hNM (by positivity)
  have hexp : T ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ δ * (N : ℝ) ^ (η / 16) = (N : ℝ) ^ (-(η / 8)) := by
    simp only [T, δ]
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  calc ∑ q ∈ F, (1 : ℝ) / q ≤ ∑ g ∈ G, (1 + Real.log (A₁ * N)) / g := hgroup
    _ = (1 + Real.log (A₁ * N)) * ∑ g ∈ G, (1 : ℝ) / g := hsumG
    _ ≤ (1 + Real.log (A₁ * N)) * (T ^ (-(1 / 2 : ℝ)) * (4 ^ K * (Pmid : ℝ) ^ δ)) :=
        mul_le_mul_of_nonneg_left hrank hlogAN
    _ ≤ (1 + Real.log (A₁ * N)) * (T ^ (-(1 / 2 : ℝ)) * (4 ^ K * (N : ℝ) ^ δ)) := by
        apply mul_le_mul_of_nonneg_left _ hlogAN
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hPmδ (by positivity)
    _ = ((1 + Real.log (A₁ * N)) * 4 ^ K) * (T ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ δ) := by ring
    _ ≤ (N : ℝ) ^ (η / 16) * (T ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = (N : ℝ) ^ (-(η / 8)) := by rw [← hexp]; ring

end E3.S3.NM
