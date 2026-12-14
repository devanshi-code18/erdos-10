import E3.MSPMixedMain
import E3.StripleInterface

/-!
# Theorem S‴, piece (2): `MidTail` (Lemma T on cells modulo `lcm(m_j, P_mid)`)

`E3.MSP.midTail_of_BC : BourgainChangCor45 → E3.S3.MidTail`.

On a cell `a_j ≡ b_j (mod M_j)`, `M_j = lcm(m_j, P_mid) ≤ N^{1-ε+θ}`, each coordinate runs over a
progression of length `≥ N^{ε-θ}` with step `M_j`. After Fourier splitting (`count_split`) and
reduction to the conductor `m` (the primes of `J` not dividing the frequency), every prime `p ∣ m`
has `ord_p(2^{M_j}) ≥ relOrd(p)/m_j ≥ N^{η/2-θ}`, so the period-reduced Bourgain–Chang bound
(`prog_sum_bc`, `δ = min(ε, η/2)/(4(r+1))`) saves a power of `N` in each coordinate.
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-- `θ` for `MidTail`. -/
noncomputable def thetaM (η ε : ℝ) : ℝ := min ε (η / 2) / 8

/-- `δ` for `MidTail`. -/
noncomputable def deltaM (η ε : ℝ) (r : ℕ) : ℝ := min ε (η / 2) / (4 * ((r : ℝ) + 1))

lemma thetaM_pos {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : 0 < thetaM η ε := by
  unfold thetaM; have : 0 < min ε (η / 2) := lt_min hε (by linarith); positivity

lemma deltaM_pos {η ε : ℝ} (r : ℕ) (hη : 0 < η) (hε : 0 < ε) : 0 < deltaM η ε r := by
  unfold deltaM; have : 0 < min ε (η / 2) := lt_min hε (by linarith); positivity

lemma deltaM_mul_le (η ε : ℝ) (r : ℕ) (hη : 0 < η) (hε : 0 < ε) :
    deltaM η ε r * (2 * (r : ℝ)) ≤ min ε (η / 2) / 2 := by
  unfold deltaM
  have hm : 0 < min ε (η / 2) := lt_min hε (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The order of `2^{lcm(m_j, P_mid)}` modulo `p` is at least `relOrd(p)/m_j`. -/
lemma ord_lcm_ge (p mj Pmid : ℕ) (hmj : 1 ≤ mj) (hP : 1 ≤ Pmid) (hd : ord2 p ≠ 0) :
    ((ord2 p / Nat.gcd (ord2 p) Pmid : ℕ) : ℝ) / mj ≤ (orderOf ((2 ^ Nat.lcm mj Pmid : ℕ) : ZMod p) : ℝ) := by
  have hM : Nat.lcm mj Pmid ≠ 0 := (Nat.lcm_pos hmj hP).ne'
  rw [orderOf_two_pow_cast p _ hM]
  set d := ord2 p
  have hg1 : 0 < Nat.gcd d Pmid := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)
  have hg2 : 0 < Nat.gcd d (Nat.lcm mj Pmid) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)
  have hdiv : Nat.gcd d (Nat.lcm mj Pmid) ≤ mj * Nat.gcd d Pmid := by
    have h1 : Nat.gcd d (Nat.lcm mj Pmid) ∣ mj * Pmid := (Nat.gcd_dvd_right _ _).trans (Nat.lcm_dvd_mul _ _)
    have h2 : Nat.gcd d (Nat.lcm mj Pmid) ∣ mj * d := Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) mj
    have h3 : Nat.gcd d (Nat.lcm mj Pmid) ∣ Nat.gcd (mj * d) (mj * Pmid) := Nat.dvd_gcd h2 h1
    rw [Nat.gcd_mul_left] at h3
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) hg1) h3
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hg1.ne'),
    Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hg2.ne')]
  have hmjr : (0 : ℝ) < mj := by exact_mod_cast hmj
  have hg1r : (0 : ℝ) < Nat.gcd d Pmid := by exact_mod_cast hg1
  have hg2r : (0 : ℝ) < Nat.gcd d (Nat.lcm mj Pmid) := by exact_mod_cast hg2
  rw [div_div, div_le_div_iff₀ (by positivity) hg2r]
  have : (Nat.gcd d (Nat.lcm mj Pmid) : ℝ) ≤ mj * Nat.gcd d Pmid := by exact_mod_cast hdiv
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

/-- **One coordinate.** -/
theorem coord_mid (hBC : BourgainChangCor45) (η ε : ℝ) (r : ℕ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 / 2 ∧ ∀ (N : ℕ) (J : Finset ℕ) (Pmid mj c n ξ : ℕ), 1 < N → 1 ≤ Pmid →
      (∀ p ∈ J, p.Prime ∧ p ≠ 2 ∧ (N : ℝ) ^ (η / 2) ≤ ((ord2 p / Nat.gcd (ord2 p) Pmid : ℕ) : ℝ)) →
      (∏ p ∈ J, (p : ℝ)) ≤ (N : ℝ) ^ (2 * (r : ℝ)) → J.card ≤ r →
      1 ≤ mj → (mj : ℝ) ≤ (N : ℝ) ^ thetaM η ε → (∃ p₀ ∈ J, ¬ p₀ ∣ ξ) →
      ∃ T mr : ℕ, (N : ℝ) ^ (7 * η / 16) ≤ T ∧ (mr : ℝ) ^ deltaM η ε r ≤ (N : ℝ) ^ (ε / 2) ∧
        ‖∑ t ∈ range n, eN (∏ p ∈ J, p) ((ξ * 2 ^ (c + Nat.lcm mj Pmid * t) : ℕ) : ℤ)‖
          ≤ (n : ℝ) * (T : ℝ) ^ (-ε') + (n : ℝ) ^ (1 - ε') + (mr : ℝ) ^ deltaM η ε r + 2 := by
  classical
  set δ := deltaM η ε r with hδdef
  have hδ : 0 < δ := deltaM_pos r hη hε
  obtain ⟨ε', hε', hε'2, hpb⟩ := prog_sum_bc hBC δ hδ (r + 1)
  refine ⟨ε', hε', hε'2, fun N J Pmid mj c n ξ hN hP hJ hprod hJr hmj1 hmj ⟨p₀, hp₀J, hp₀ξ⟩ => ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hθ := thetaM_pos hη hε
  have hθle : thetaM η ε ≤ η / 16 := by
    unfold thetaM; have := min_le_right ε (η / 2); linarith
  set Dv := J.filter (fun q => q ∣ ξ) with hDvdef
  set T' := J.filter (fun q => ¬ q ∣ ξ) with hT'def
  set g := ∏ q ∈ Dv, q with hgdef
  set m := ∏ q ∈ T', q with hmdef
  have hNgm : ∏ q ∈ J, q = g * m := (prod_filter_mul_prod_filter_not J (fun q => q ∣ ξ) (f := fun q => q)).symm
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hJ q (mem_filter.1 hq).1).1.ne_zero)
  have hgξ : g ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hJ q (mem_filter.1 hq).1).1.prime)
    (fun q hq => (mem_filter.1 hq).2)
  obtain ⟨ξ', hξ'⟩ := hgξ
  have hT'J : T' ⊆ J := filter_subset _ _
  have hT'P : ∀ q ∈ T', q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hJ q (hT'J hq)).1, (hJ q (hT'J hq)).2.1⟩
  have hξ'cop : Nat.Coprime ξ' m := by
    apply Nat.Coprime.prod_right
    intro q hq
    rw [mem_filter] at hq
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hJ q hq.1).1]
    intro hd; exact hq.2 (hξ' ▸ Dvd.dvd.mul_left hd g)
  have hred : ∀ y : ℕ, eN (∏ q ∈ J, q) ((ξ * y : ℕ) : ℤ) = eN m ((ξ' * y : ℕ) : ℤ) := by
    intro y
    rw [hNgm, hξ', show ((g * ξ' * y : ℕ) : ℤ) = (g : ℤ) * ((ξ' * y : ℕ) : ℤ) by push_cast; ring]
    exact HU.eN_mul_left g m hg0 _
  have hp₀T' : p₀ ∈ T' := mem_filter.2 ⟨hp₀J, hp₀ξ⟩
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hT'P q hq).1.ne_zero)
  have hp₀m : p₀ ∣ m := Finset.dvd_prod_of_mem _ hp₀T'
  have hm1 : 1 < m := lt_of_lt_of_le (hJ p₀ hp₀J).1.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp₀m)
  -- size of `m`
  have hmle : (m : ℝ) ≤ (N : ℝ) ^ (2 * (r : ℝ)) := by
    have h1 : m ∣ ∏ q ∈ J, q := by rw [hNgm]; exact dvd_mul_left _ _
    have hJpos : 0 < ∏ q ∈ J, q := Finset.prod_pos (fun q hq => (hJ q hq).1.pos)
    have h2 : (m : ℝ) ≤ ((∏ q ∈ J, q : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hJpos h1
    refine h2.trans ?_; push_cast; exact hprod
  have hmδ : (m : ℝ) ^ δ ≤ (N : ℝ) ^ (min ε (η / 2) / 2) := by
    calc (m : ℝ) ^ δ ≤ ((N : ℝ) ^ (2 * (r : ℝ))) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hmle hδ.le
      _ = (N : ℝ) ^ (δ * (2 * (r : ℝ))) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ (N : ℝ) ^ (min ε (η / 2) / 2) := rpow_le_of_le hN (deltaM_mul_le η ε r hη hε)
  -- orders
  set M := Nat.lcm mj Pmid with hMdef
  have hordp : ∀ p ∈ J, (N : ℝ) ^ (7 * η / 16) ≤ (orderOf ((2 ^ M : ℕ) : ZMod p) : ℝ) := by
    intro p hp
    have hd : ord2 p ≠ 0 := (ord2_pos' (hJ p hp).1 (hJ p hp).2.1).ne'
    have h1 := ord_lcm_ge p mj Pmid hmj1 hP hd
    have hmjr : (0 : ℝ) < mj := by exact_mod_cast hmj1
    calc (N : ℝ) ^ (7 * η / 16) ≤ (N : ℝ) ^ (η / 2 - thetaM η ε) := rpow_le_of_le hN (by linarith)
      _ = (N : ℝ) ^ (η / 2) / (N : ℝ) ^ thetaM η ε := Real.rpow_sub hN0 _ _
      _ ≤ ((ord2 p / Nat.gcd (ord2 p) Pmid : ℕ) : ℝ) / mj :=
          div_le_div₀ (by positivity) (hJ p hp).2.2 hmjr hmj
      _ ≤ _ := h1
  have hBC_hyp : ∀ p ∈ m.primeFactors, (m : ℝ) ^ δ < (orderOf ((2 ^ M : ℕ) : ZMod p) : ℝ) := by
    intro p hp
    rw [hmdef, Nat.primeFactors_prod (fun q hq => (hT'P q hq).1)] at hp
    calc (m : ℝ) ^ δ ≤ (N : ℝ) ^ (min ε (η / 2) / 2) := hmδ
      _ < (N : ℝ) ^ (7 * η / 16) := rpow_lt_of_lt hN (by have := min_le_right ε (η / 2); linarith)
      _ ≤ _ := hordp p (hT'J hp)
  have hΩ : (Nat.primeFactorsList m).length < r + 1 := by
    rw [hmdef, card_primeFactorsList_prod T' (fun q hq => (hT'P q hq).1)]
    have := (card_le_card hT'J).trans hJr
    omega
  have hodd : Odd m := odd_prod_primes T' hT'P
  set T := orderOf ((2 ^ M : ℕ) : ZMod m) with hTdef
  have hTge : (N : ℝ) ^ (7 * η / 16) ≤ T := by
    have h1 : orderOf ((2 ^ M : ℕ) : ZMod p₀) ∣ T := by
      rw [hTdef]
      have := orderOf_map_dvd (ZMod.castHom hp₀m (ZMod p₀)).toMonoidHom ((2 ^ M : ℕ) : ZMod m)
      have hmap : (ZMod.castHom hp₀m (ZMod p₀)).toMonoidHom ((2 ^ M : ℕ) : ZMod m) = ((2 ^ M : ℕ) : ZMod p₀) := by
        change (ZMod.castHom hp₀m (ZMod p₀)) ((2 ^ M : ℕ) : ZMod m) = _
        exact map_natCast _ _
      rwa [hmap] at this
    haveI : NeZero m := ⟨hm0⟩
    have hTpos : 0 < T := by
      rw [hTdef]
      apply orderOf_pos_iff.2
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨ord2 m, HU.ord2_pos_of_odd hodd, ?_⟩
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      unfold ord2
      rw [pow_orderOf_eq_one, one_pow]
    exact (hordp p₀ hp₀J).trans (by exact_mod_cast Nat.le_of_dvd hTpos h1)
  have hmδ' : (m : ℝ) ^ δ ≤ (N : ℝ) ^ (ε / 2) :=
    hmδ.trans (rpow_le_of_le hN (by have := min_le_left ε (η / 2); linarith))
  refine ⟨T, m, hTge, hmδ', ?_⟩
  simp only [hred]
  exact hpb m M c n ξ' hm1 hΩ hodd hBC_hyp hξ'cop

/-! ## Numerics of one coordinate -/

/-- The saving exponent. -/
noncomputable def kappaM (η ε ε' : ℝ) : ℝ := min (7 * η / 16) (3 * ε / 4) * ε' / 2

lemma kappaM_pos {η ε ε' : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : 0 < ε') : 0 < kappaM η ε ε' := by
  unfold kappaM; have : 0 < min (7 * η / 16) (3 * ε / 4) := lt_min (by linarith) (by linarith); positivity

lemma coord_num_mid (N n T mr : ℕ) (η ε ε' δ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hε' : 0 < ε') (hε'2 : ε' ≤ 1 / 2)
    (hN : 1 < N) (hn : (N : ℝ) ^ (3 * ε / 4) ≤ n) (hT : (N : ℝ) ^ (7 * η / 16) ≤ T)
    (hmr : (mr : ℝ) ^ δ ≤ (N : ℝ) ^ (ε / 2)) (h5 : 5 ≤ (N : ℝ) ^ (kappaM η ε ε' / 2)) :
    (n : ℝ) * (T : ℝ) ^ (-ε') + (n : ℝ) ^ (1 - ε') + (mr : ℝ) ^ δ + 2
      ≤ (n : ℝ) * (N : ℝ) ^ (-(kappaM η ε ε' / 2)) := by
  set κ := kappaM η ε ε' with hκ
  have hκ0 : 0 < κ := kappaM_pos hη hε hε'
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hmin1 : min (7 * η / 16) (3 * ε / 4) ≤ 7 * η / 16 := min_le_left _ _
  have hmin2 : min (7 * η / 16) (3 * ε / 4) ≤ 3 * ε / 4 := min_le_right _ _
  have hminpos : 0 < min (7 * η / 16) (3 * ε / 4) := lt_min (by linarith) (by linarith)
  set E := (N : ℝ) ^ (-κ) with hE
  -- term 1
  have h1 : (n : ℝ) * (T : ℝ) ^ (-ε') ≤ n * E := by
    apply mul_le_mul_of_nonneg_left _ hn0.le
    calc (T : ℝ) ^ (-ε') ≤ ((N : ℝ) ^ (7 * η / 16)) ^ (-ε') :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hT (by linarith)
      _ = (N : ℝ) ^ (-(7 * η / 16 * ε')) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ E := rpow_le_of_le hN (by rw [hκ]; unfold kappaM; nlinarith)
  -- term 2
  have h2 : (n : ℝ) ^ (1 - ε') ≤ n * E := by
    have e : (n : ℝ) ^ (1 - ε') = n * (n : ℝ) ^ (-ε') := by
      rw [show (1 : ℝ) - ε' = 1 + (-ε') by ring, Real.rpow_add hn0, Real.rpow_one]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    calc (n : ℝ) ^ (-ε') ≤ ((N : ℝ) ^ (3 * ε / 4)) ^ (-ε') :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn (by linarith)
      _ = (N : ℝ) ^ (-(3 * ε / 4 * ε')) := by rw [← Real.rpow_mul hN0.le]; ring_nf
      _ ≤ E := rpow_le_of_le hN (by rw [hκ]; unfold kappaM; nlinarith)
  -- term 3
  have h3 : (mr : ℝ) ^ δ + 2 ≤ 3 * (n * E) := by
    have hb : (mr : ℝ) ^ δ + 2 ≤ 3 * (N : ℝ) ^ (ε / 2) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := Real.one_le_rpow hN1.le (by positivity)
      linarith
    have hκε : κ ≤ ε / 4 := by
      rw [hκ]; unfold kappaM
      have : min (7 * η / 16) (3 * ε / 4) * ε' ≤ 3 * ε / 4 * (1 / 2) :=
        mul_le_mul hmin2 hε'2 hε'.le (by linarith)
      linarith
    have : (N : ℝ) ^ (ε / 2) ≤ n * E := by
      calc (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ (3 * ε / 4) * (N : ℝ) ^ (-(ε / 4)) := by
            rw [← Real.rpow_add hN0]; ring_nf
        _ ≤ n * E := mul_le_mul hn (rpow_le_of_le hN (by linarith)) (by positivity) hn0.le
    linarith
  have hEsplit : E = (N : ℝ) ^ (-(κ / 2)) * (N : ℝ) ^ (-(κ / 2)) := by
    rw [hE, ← Real.rpow_add hN0]; ring_nf
  have h5' : 5 * (N : ℝ) ^ (-(κ / 2)) ≤ 1 := by
    rw [Real.rpow_neg hN0.le]
    have : 0 < (N : ℝ) ^ (κ / 2) := by positivity
    rw [← div_eq_mul_inv, div_le_one this]; exact h5
  have htot : (n : ℝ) * (T : ℝ) ^ (-ε') + (n : ℝ) ^ (1 - ε') + (mr : ℝ) ^ δ + 2 ≤ 5 * (n * E) := by linarith
  refine htot.trans ?_
  rw [hEsplit]
  have hpos : 0 ≤ (n : ℝ) * (N : ℝ) ^ (-(κ / 2)) := by positivity
  nlinarith

/-! ## The main theorem -/

/-- **Theorem S‴, piece (2) (`MidTail`)**, from Bourgain–Chang's Corollary 4.5 (period-reduced). -/
theorem midTail_of_BC (hBC : BourgainChangCor45) : E3.S3.MidTail := by
  classical
  intro η ε hη hη1 hε hε1 r L₀
  obtain ⟨ε', hε', hε'2, hcb⟩ := coord_mid hBC η ε r hη hε
  set κ := kappaM η ε ε' with hκdef
  have hκ : 0 < κ := kappaM_pos hη hε hε'
  set δ₀ := κ / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨⌈L₀ / δ₀⌉₊ + 1, fun K hK hKe => ⟨thetaM η ε, thetaM_pos hη hε, fun A₁ hA₁ => ?_⟩⟩
  refine ⟨max (max A₁ 16) (max ((5 : ℝ) ^ (2 / κ)) ((2 : ℝ) ^ (8 / ε))), fun N hN => ?_⟩
  intro J tJ Pmid m bv hP1 hPN hJr hJ hm hne
  have hK1 : 1 ≤ K := le_trans (by omega) hK
  have hHA : A₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hH16 : (16 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := by exact_mod_cast hH16
  have hN1n : 1 < N := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN1n
  have hN0 : (0 : ℝ) < N := by linarith
  have h5 : 5 ≤ (N : ℝ) ^ (κ / 2) := by
    have hH5 : (5 : ℝ) ^ (2 / κ) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    calc (5 : ℝ) = ((5 : ℝ) ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul (by norm_num), show 2 / κ * (κ / 2) = 1 by field_simp]; simp
      _ ≤ (N : ℝ) ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hH5 (by positivity)
  have h2ε : 2 ≤ (N : ℝ) ^ (ε / 8) := by
    have hH2 : (2 : ℝ) ^ (8 / ε) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    calc (2 : ℝ) = ((2 : ℝ) ^ (8 / ε)) ^ (ε / 8) := by
          rw [← Real.rpow_mul (by norm_num), show 8 / ε * (ε / 8) = 1 by field_simp]; simp
      _ ≤ (N : ℝ) ^ (ε / 8) := Real.rpow_le_rpow (by positivity) hH2 (by positivity)
  -- tail primes
  have hJ' : ∀ p ∈ J, p.Prime ∧ p ≠ 2 ∧ (N : ℝ) ^ (η / 2) ≤ ((ord2 p / Nat.gcd (ord2 p) Pmid : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hpp, _, hord, hrel⟩ := hJ p hp
    refine ⟨hpp, ?_, hrel⟩
    rintro rfl
    rw [ord2_two] at hord
    have : (0 : ℝ) < (N : ℝ) ^ η := by positivity
    push_cast at hord; linarith
  have hprod : (∏ p ∈ J, (p : ℝ)) ≤ (N : ℝ) ^ (2 * (r : ℝ)) :=
    prod_tail_le A₁ N r hHA (by omega) J hJr (fun p hp => (hJ p hp).2.1)
  set Mv : Fin K → ℕ := fun j => Nat.lcm (m j) Pmid with hMv
  have hMv1 : ∀ j, 1 ≤ Mv j := fun j => Nat.lcm_pos (hm j).1 hP1
  set cv : Fin K → ℕ := fun j => bv j % Mv j with hcv
  have hcvlt : ∀ j, cv j < Mv j := fun j => Nat.mod_lt _ (hMv1 j)
  -- progression lengths
  have hθle : thetaM η ε ≤ ε / 8 := by unfold thetaM; have := min_le_left ε (η / 2); linarith
  have hlen : ∀ j, (N : ℝ) ^ (3 * ε / 4) ≤ progLen N (Mv j) (cv j) := by
    intro j
    have hM : (Mv j : ℝ) ≤ (N : ℝ) ^ (1 - ε + thetaM η ε) := by
      have h1 : Mv j ≤ m j * Pmid := Nat.le_of_dvd (Nat.mul_pos (hm j).1 hP1) (Nat.lcm_dvd_mul _ _)
      calc (Mv j : ℝ) ≤ ((m j * Pmid : ℕ) : ℝ) := by exact_mod_cast h1
        _ = (m j : ℝ) * Pmid := by push_cast; ring
        _ ≤ (N : ℝ) ^ thetaM η ε * (N : ℝ) ^ (1 - ε) := mul_le_mul (hm j).2 hPN (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (1 - ε + thetaM η ε) := by rw [← Real.rpow_add hN0]; ring_nf
    have hMr : (0 : ℝ) < Mv j := by exact_mod_cast hMv1 j
    have h1 : ((N / Mv j : ℕ) : ℝ) ≤ progLen N (Mv j) (cv j) := by exact_mod_cast progLen_ge N (Mv j) (cv j) (hcvlt j)
    have h2 : (N : ℝ) / Mv j - 1 ≤ ((N / Mv j : ℕ) : ℝ) := by
      have := Nat.div_add_mod N (Mv j)
      have hmo : N % Mv j < Mv j := Nat.mod_lt _ (hMv1 j)
      have e : (N : ℝ) = Mv j * ((N / Mv j : ℕ) : ℝ) + ((N % Mv j : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hm' : ((N % Mv j : ℕ) : ℝ) < Mv j := by exact_mod_cast hmo
      rw [e, add_div, mul_div_cancel_left₀ _ hMr.ne']
      have : ((N % Mv j : ℕ) : ℝ) / Mv j < 1 := by rw [div_lt_one hMr]; exact hm'
      linarith
    have h3 : (N : ℝ) ^ (7 * ε / 8) ≤ (N : ℝ) / Mv j := by
      rw [le_div_iff₀ hMr]
      calc (N : ℝ) ^ (7 * ε / 8) * Mv j ≤ (N : ℝ) ^ (7 * ε / 8) * (N : ℝ) ^ (1 - ε + thetaM η ε) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = (N : ℝ) ^ (1 - (ε / 8 - thetaM η ε)) := by rw [← Real.rpow_add hN0]; ring_nf
        _ ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_of_le hN1n (by linarith)
        _ = N := Real.rpow_one _
    have h4 : 2 * (N : ℝ) ^ (3 * ε / 4) ≤ (N : ℝ) ^ (7 * ε / 8) := by
      have e : (N : ℝ) ^ (7 * ε / 8) = (N : ℝ) ^ (3 * ε / 4) * (N : ℝ) ^ (ε / 8) := by
        rw [← Real.rpow_add hN0]; ring_nf
      rw [e]
      have : 0 ≤ (N : ℝ) ^ (3 * ε / 4) := by positivity
      nlinarith
    have h6 : (1 : ℝ) ≤ (N : ℝ) ^ (3 * ε / 4) := Real.one_le_rpow hN1.le (by positivity)
    linarith
  -- CRT target
  have hJP : ∀ p ∈ J, p.Prime := fun p hp => (hJ' p hp).1
  obtain ⟨R, hR⟩ := exists_crt_primes J hJP tJ
  have hiff : ∀ x : Fin K → ℕ, xS J tJ x = if (∑ i, 2 ^ x i) % (1 * ∏ p ∈ J, p) = R % (1 * ∏ p ∈ J, p) then 1 else 0 := by
    intro x
    rw [xS_eq_ite, one_mul]
    congr 1
    apply propext
    rw [← prod_primes_modEq_iff J hJP]
    unfold hit
    exact forall₂_congr (fun q hq => by rw [hR q hq])
  have hNJ : NJ J = ((∏ p ∈ J, p : ℕ) : ℝ) := by unfold NJ; push_cast; rfl
  have hJ0 : (∏ p ∈ J, p) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hJP p hp).ne_zero)
  have hNJpos : (0 : ℝ) < ((∏ p ∈ J, p : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ0
  -- the count
  have hcell := cellBox_eq_pi K N Mv bv hMv1
  set S : Fin K → Finset ℕ := fun j => prog N (Mv j) (cv j) with hS
  have hβ0 : (0 : ℝ) ≤ ((N : ℝ) ^ (-δ₀)) ^ K * ∏ j, (progLen N (Mv j) (cv j) : ℝ) := by positivity
  have hcount := count_split S 1 (∏ p ∈ J, p) one_ne_zero hJ0 R _ hβ0 (by
    intro ξ _ hξ
    obtain ⟨p₀, hp₀J, hp₀ξ⟩ : ∃ p₀ ∈ J, ¬ p₀ ∣ ξ := by
      by_contra hcon; push_neg at hcon
      exact hξ (Finset.prod_primes_dvd ξ (fun p hp => (hJP p hp).prime) hcon)
    have hrhs : ((N : ℝ) ^ (-δ₀)) ^ K * ∏ j, (progLen N (Mv j) (cv j) : ℝ)
        = ∏ j, ((N : ℝ) ^ (-δ₀) * (progLen N (Mv j) (cv j) : ℝ)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [hrhs]
    apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
    intro j _
    simp only [hS]
    rw [sum_prog_eq N (Mv j) (cv j) (hMv1 j)]
    have hcast : ∀ t, eN (1 * ∏ p ∈ J, p) ((ξ : ℤ) * 2 ^ (cv j + Mv j * t))
        = eN (∏ p ∈ J, p) ((ξ * 2 ^ (cv j + Nat.lcm (m j) Pmid * t) : ℕ) : ℤ) := by
      intro t; rw [one_mul]; push_cast; rfl
    simp only [hcast]
    obtain ⟨T, mr, hT, hmr, hbd⟩ := hcb N J Pmid (m j) (cv j) (progLen N (Mv j) (cv j)) ξ hN1n hP1 hJ' hprod hJr
      (hm j).1 (hm j).2 ⟨p₀, hp₀J, hp₀ξ⟩
    refine hbd.trans ?_
    have := coord_num_mid N (progLen N (Mv j) (cv j)) T mr η ε ε' (deltaM η ε r) hη hε hε' hε'2 hN1n (hlen j) hT hmr h5
    linarith)
  -- the mean
  have hC : ((Fintype.piFinset S).card : ℝ) = ∏ j, (progLen N (Mv j) (cv j) : ℝ) := by
    rw [Fintype.card_piFinset]; push_cast
    exact prod_congr rfl (fun j _ => by rw [card_prog _ _ _ (hMv1 j)])
  have hCpos : (0 : ℝ) < ((Fintype.piFinset S).card : ℝ) := by
    rw [hS, ← hcell]; exact_mod_cast hne.card_pos
  have hall : ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % 1 = R % 1)) = Fintype.piFinset S := by
    apply filter_true_of_mem; intro x _; simp [Nat.mod_one]
  rw [hall] at hcount
  unfold cellBoxMean
  rw [hcell, sum_congr rfl (fun x _ => hiff x), sum_ite_eq_card, hNJ]
  have hKpow : ((N : ℝ) ^ (-δ₀)) ^ K ≤ (N : ℝ) ^ (-L₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1.le
    have h1 : L₀ / δ₀ ≤ (K : ℝ) := by
      have := Nat.le_ceil (L₀ / δ₀)
      have hK' : ((⌈L₀ / δ₀⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (le_trans (Nat.le_succ _) hK)
      linarith
    rw [div_le_iff₀ hδ₀] at h1
    nlinarith
  have e : (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % (1 * ∏ p ∈ J, p) = R % (1 * ∏ p ∈ J, p))).card : ℝ)
        / ((Fintype.piFinset S).card : ℝ) - 1 / ((∏ p ∈ J, p : ℕ) : ℝ)
      = ((((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % (1 * ∏ p ∈ J, p) = R % (1 * ∏ p ∈ J, p))).card : ℝ)
        - ((Fintype.piFinset S).card : ℝ) / ((∏ p ∈ J, p : ℕ) : ℝ)) / ((Fintype.piFinset S).card : ℝ) := by
    field_simp
  rw [e, abs_div, abs_of_pos hCpos, div_le_iff₀ hCpos]
  calc _ ≤ ((N : ℝ) ^ (-δ₀)) ^ K * ∏ j, (progLen N (Mv j) (cv j) : ℝ) := by
        have := hcount; push_cast at this ⊢; exact this
    _ ≤ (N : ℝ) ^ (-L₀) * ((Fintype.piFinset S).card : ℝ) := by
        rw [hC]; exact mul_le_mul_of_nonneg_right hKpow (prod_nonneg (fun _ _ => Nat.cast_nonneg _))

end MSP

end E3
