import E3.HUTwoPrime

/-!
# Theorem 10.31 (MS♮), piece P_d: the mixed Fourier estimate — analytic core

* `prog_sum_bc`: Bourgain–Chang (Cor 4.5, period-reduced) for sums over an arithmetic progression
  `{b + M j : j < n}` of `e_m(ξ 2^a)`: with `θ = 2^M`, `T = ord_m θ`,
  `|∑_{j<n} e_m(ξ 2^{b+Mj})| ≤ n T^{-ε} + n^{1-ε} + m^δ + 2`.
* `count_split`: Fourier splitting for product sets: the number of `a ∈ ∏ S_i` with
  `∑ 2^{a_i} ≡ R (mod N₁N₂)` is `1/N₂` times the number with `∑ 2^{a_i} ≡ R (mod N₁)`, up to
  the largest product of normalized coordinate sums over the frequencies `ξ (mod N₁N₂)` with
  `N₂ ∤ ξ`.
-/

namespace E3

namespace MSP

open Finset

/-! ## Progression sums -/

lemma eN_nat_eq (m : ℕ) {x y : ℕ} (h : x = y) : eN m (x : ℤ) = eN m (y : ℤ) := by rw [h]

lemma range_shift_sum (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range n, f j = ∑ s ∈ range n, f (s + 1) - f n + f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Period-reduced Bourgain–Chang on a progression.** -/
theorem prog_sum_bc (hBC : BourgainChangCor45) (δ : ℝ) (hδ : 0 < δ) (C₀ : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (m M b n ξ : ℕ), 1 < m → (Nat.primeFactorsList m).length < C₀ →
      Odd m → (∀ p ∈ m.primeFactors, (m : ℝ) ^ δ < (orderOf ((2 ^ M : ℕ) : ZMod p) : ℝ)) →
      Nat.Coprime ξ m →
      ‖∑ j ∈ range n, eN m ((ξ * 2 ^ (b + M * j) : ℕ) : ℤ)‖
        ≤ (n : ℝ) * (orderOf ((2 ^ M : ℕ) : ZMod m) : ℝ) ^ (-ε) + (n : ℝ) ^ (1 - ε) + (m : ℝ) ^ δ + 2 := by
  obtain ⟨ε, hε, hε2, hred⟩ := bc_period_reduction hBC δ hδ C₀
  refine ⟨ε, hε, hε2, fun m M b n ξ hm hΩ hodd hord hξ => ?_⟩
  have h2m : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hodd
  have hθ : Nat.Coprime (2 ^ M) m := Nat.Coprime.pow_left M h2m
  set ξ' := ξ * 2 ^ b with hξ'
  have hξ'c : Nat.Coprime ξ' m := Nat.coprime_mul_iff_left.2 ⟨hξ, Nat.Coprime.pow_left b h2m⟩
  have hterm : ∀ j, eN m ((ξ * 2 ^ (b + M * j) : ℕ) : ℤ) = eN m ((ξ' * (2 ^ M) ^ j : ℕ) : ℤ) := by
    intro j; apply eN_nat_eq; rw [hξ', pow_add, pow_mul]; ring
  simp only [hterm]
  have hb := hred m (2 ^ M) hm hΩ hθ hord n ξ' hξ'c
  -- ∑_{j<n} f j = orbitSum n - f n + f 0
  set f : ℕ → ℂ := fun j => eN m ((ξ' * (2 ^ M) ^ j : ℕ) : ℤ)
  have hsum : ∑ j ∈ range n, f j = orbitSum m (2 ^ M) ξ' n - f n + f 0 := by
    rw [orbitSum_eq_range]
    exact range_shift_sum f n
  have : ‖∑ j ∈ range n, f j‖ ≤ ‖orbitSum m (2 ^ M) ξ' n‖ + 2 := by
    rw [hsum]
    calc ‖orbitSum m (2 ^ M) ξ' n - f n + f 0‖ ≤ ‖orbitSum m (2 ^ M) ξ' n - f n‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ ‖orbitSum m (2 ^ M) ξ' n‖ + ‖f n‖ + ‖f 0‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖orbitSum m (2 ^ M) ξ' n‖ + 2 := by simp only [f, norm_eN]; ring
  exact this.trans (by linarith)

/-! ## Fourier splitting -/

lemma eN_mul_left' (N1 N2 : ℕ) (h2 : N2 ≠ 0) (x : ℤ) : eN (N1 * N2) (N2 * x) = eN N1 x := by
  rw [mul_comm N1 N2]; exact HU.eN_mul_left N2 N1 h2 x

/-- **Fourier splitting for product sets.** -/
theorem count_split {K : ℕ} (S : Fin K → Finset ℕ) (N1 N2 : ℕ) (h1 : N1 ≠ 0) (h2 : N2 ≠ 0) (R : ℕ)
    (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : ∀ ξ ∈ range (N1 * N2), ¬ N2 ∣ ξ → ∏ i, ‖∑ a ∈ S i, eN (N1 * N2) (ξ * 2 ^ a : ℤ)‖ ≤ β) :
    |(((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % (N1 * N2) = R % (N1 * N2))).card : ℝ)
      - (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N1 = R % N1)).card : ℝ) / N2| ≤ β := by
  set N := N1 * N2 with hN
  have hN0 : N ≠ 0 := Nat.mul_ne_zero h1 h2
  set c := (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = R % N)).card : ℝ)
  set c1 := (((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N1 = R % N1)).card : ℝ)
  have hF := count_hits_fourier S N hN0 R
  have hF1 := count_hits_fourier S N1 h1 R
  set g : ℕ → ℂ := fun ξ => eN N (-(ξ * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)
  have hsplit : ∑ ξ ∈ range N, g ξ = ∑ ξ ∈ (range N).filter (fun ξ => N2 ∣ ξ), g ξ
      + ∑ ξ ∈ (range N).filter (fun ξ => ¬ N2 ∣ ξ), g ξ := (sum_filter_add_sum_filter_not _ _ _).symm
  have himg : (range N).filter (fun ξ => N2 ∣ ξ) = (range N1).image (fun ξ' => N2 * ξ') := by
    ext ξ
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hξ, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      rw [hN, mul_comm N2 k] at hξ
      exact Nat.lt_of_mul_lt_mul_right hξ
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      rw [hN, mul_comm N2 k]
      exact Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero h2)
  have hinj : Set.InjOn (fun ξ' : ℕ => N2 * ξ') ((range N1 : Finset ℕ) : Set ℕ) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h2) h
  have hg : ∀ ξ' : ℕ, g (N2 * ξ') = eN N1 (-(ξ' * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N1 (ξ' * 2 ^ a : ℤ) := by
    intro ξ'
    have e1 : eN N (-(((N2 * ξ' : ℕ) : ℤ) * R)) = eN N1 (-(ξ' * R : ℤ)) := by
      rw [show (-(((N2 * ξ' : ℕ) : ℤ) * R) : ℤ) = (N2 : ℤ) * (-(ξ' * R : ℤ)) by push_cast; ring]
      exact eN_mul_left' N1 N2 h2 _
    have e2 : ∀ a : ℕ, eN N (((N2 * ξ' : ℕ) : ℤ) * 2 ^ a) = eN N1 (ξ' * 2 ^ a : ℤ) := by
      intro a
      rw [show (((N2 * ξ' : ℕ) : ℤ) * 2 ^ a : ℤ) = (N2 : ℤ) * (ξ' * 2 ^ a : ℤ) by push_cast; ring]
      exact eN_mul_left' N1 N2 h2 _
    simp only [g, e1, e2]
  have hzero : ∑ ξ ∈ (range N).filter (fun ξ => N2 ∣ ξ), g ξ
      = ∑ ξ' ∈ range N1, eN N1 (-(ξ' * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N1 (ξ' * 2 ^ a : ℤ) := by
    rw [himg, sum_image hinj]
    exact sum_congr rfl (fun ξ' _ => hg ξ')
  set Rest := ∑ ξ ∈ (range N).filter (fun ξ => ¬ N2 ∣ ξ), g ξ
  have hRest : ‖Rest‖ ≤ N * β := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ ξ ∈ (range N).filter (fun ξ => ¬ N2 ∣ ξ), ‖g ξ‖ ≤ β := by
      intro ξ hξ
      rw [mem_filter] at hξ
      simp only [g]
      rw [norm_mul, norm_eN, one_mul, norm_prod]
      exact hβ ξ hξ.1 hξ.2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hβ0
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le
  have hNc : (N : ℂ) * c = (N1 : ℂ) * c1 + Rest := by
    have e1 : (N : ℂ) * c = ∑ ξ ∈ range N, g ξ := by simp only [c]; push_cast; exact hF
    have e2 : (N1 : ℂ) * c1 = ∑ ξ' ∈ range N1, eN N1 (-(ξ' * R : ℤ)) * ∏ i, ∑ a ∈ S i, eN N1 (ξ' * 2 ^ a : ℤ) := by
      simp only [c1]; push_cast; exact hF1
    rw [e1, hsplit, hzero, ← e2]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hN2r : (0 : ℝ) < N2 := by exact_mod_cast Nat.pos_of_ne_zero h2
  have key : ((c - c1 / N2 : ℝ) : ℂ) = Rest / N := by
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
    have hN2C : (N2 : ℂ) ≠ 0 := by exact_mod_cast h2
    rw [eq_div_iff hNC]
    push_cast
    have : (N : ℂ) = (N1 : ℂ) * N2 := by rw [hN]; push_cast; ring
    rw [sub_mul, mul_comm (c : ℂ), hNc, this]
    field_simp
    ring
  have : |c - c1 / N2| = ‖Rest‖ / N := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_div, Complex.norm_natCast]
  rw [this, div_le_iff₀ hNr]
  linarith

/-! ## Subprogressions with an absorbed phase -/

lemma eN_two_pow_congr (m ξ x y : ℕ) (hm : m ≠ 0) (h : x % ord2 m = y % ord2 m) :
    eN m ((ξ * 2 ^ x : ℕ) : ℤ) = eN m ((ξ * 2 ^ y : ℕ) : ℤ) := by
  apply eN_congr m hm
  have := pow_mod_ord (q := m) x y h
  have h2 : ((2 ^ x : ℕ) : ZMod m) = ((2 ^ y : ℕ) : ZMod m) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 this
  push_cast at h2 ⊢
  rw [h2]

/-- The terms of `range n` congruent to `u` modulo `k`. -/
lemma filter_mod_eq_image (n k u : ℕ) (hk : 0 < k) (hu : u < k) :
    (range n).filter (fun t => t % k = u) = (range ((n + k - 1 - u) / k)).image (fun s => u + k * s) := by
  ext t
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨ht, htu⟩
    refine ⟨t / k, ?_, ?_⟩
    · rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hk]
      have h1 := Nat.mod_add_div t k
      generalize t / k = s at h1 ⊢
      have : (s + 1) * k = k * s + k := by ring
      omega
    · have := Nat.mod_add_div t k; omega
  · rintro ⟨s, hs, rfl⟩
    rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hk] at hs
    have : (s + 1) * k = k * s + k := by ring
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

lemma card_mod_class_le (n k u : ℕ) (hk : 0 < k) : ((n + k - 1 - u) / k : ℕ) ≤ n / k + 1 := by
  calc (n + k - 1 - u) / k ≤ (n + k) / k := Nat.div_le_div_right (by omega)
    _ = n / k + 1 := by rw [Nat.add_div_right _ hk]

/-- **Progression sum with an absorbed phase.** Let `m = m_a m_r`, the character `e_m(ξ x)` split as
`e_{m_a}(ξ_a x) e_{m_r}(ξ_r x)`, the absorbed modulus `m_a` with `ord_{m_a} 2 ∣ M k`. Splitting the
progression `{b + M t : t < n}` into the `k` subprogressions modulo `M k`, the absorbed phase is
constant on each, and Bourgain–Chang applies to the remaining factor with step `2^{Mk}`. -/
theorem prog_sum_absorbed (hBC : BourgainChangCor45) (δ : ℝ) (hδ : 0 < δ) (C₀ : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (ma mr ξa ξr M k b n : ℕ), ma ≠ 0 → 1 < mr → 0 < k →
      (Nat.primeFactorsList mr).length < C₀ → Odd mr →
      (∀ p ∈ mr.primeFactors, (mr : ℝ) ^ δ < (orderOf ((2 ^ (M * k) : ℕ) : ZMod p) : ℝ)) →
      Nat.Coprime ξr mr → ord2 ma ∣ M * k →
      ‖∑ t ∈ range n, eN ma ((ξa * 2 ^ (b + M * t) : ℕ) : ℤ) * eN mr ((ξr * 2 ^ (b + M * t) : ℕ) : ℤ)‖
        ≤ (n : ℝ) * (orderOf ((2 ^ (M * k) : ℕ) : ZMod mr) : ℝ) ^ (-ε)
          + k * (((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + (mr : ℝ) ^ δ + 2) := by
  obtain ⟨ε, hε, hε2, hpb⟩ := prog_sum_bc hBC δ hδ C₀
  refine ⟨ε, hε, hε2, fun ma mr ξa ξr M k b n hma hmr hk hΩ hodd hord hξ hdiv => ?_⟩
  set T : ℝ := (orderOf ((2 ^ (M * k) : ℕ) : ZMod mr) : ℝ)
  set f : ℕ → ℂ := fun t => eN ma ((ξa * 2 ^ (b + M * t) : ℕ) : ℤ) * eN mr ((ξr * 2 ^ (b + M * t) : ℕ) : ℤ)
  have hsplit : ∑ t ∈ range n, f t = ∑ u ∈ range k, ∑ t ∈ (range n).filter (fun t => t % k = u), f t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => t % k) (t := range k)
      (fun t _ => mem_range.2 (Nat.mod_lt t hk))]
  rw [hsplit]
  have hinner : ∀ u ∈ range k, ‖∑ t ∈ (range n).filter (fun t => t % k = u), f t‖
      ≤ (((n + k - 1 - u) / k : ℕ) : ℝ) * T ^ (-ε) + (((n + k - 1 - u) / k : ℕ) : ℝ) ^ (1 - ε)
        + (mr : ℝ) ^ δ + 2 := by
    intro u hu
    rw [mem_range] at hu
    rw [filter_mod_eq_image n k u hk hu, sum_image (fun x _ y _ h => by
      exact Nat.eq_of_mul_eq_mul_left hk (by simpa using h))]
    set c := eN ma ((ξa * 2 ^ (b + M * u) : ℕ) : ℤ)
    have hc : ∀ s, eN ma ((ξa * 2 ^ (b + M * (u + k * s)) : ℕ) : ℤ) = c := by
      intro s
      apply eN_two_pow_congr ma ξa _ _ hma
      have : b + M * (u + k * s) = (b + M * u) + (M * k) * s := by ring
      rw [this]
      obtain ⟨w, hw⟩ := hdiv
      rw [hw, mul_assoc, Nat.add_mul_mod_self_left]
    have hr : ∀ s, eN mr ((ξr * 2 ^ (b + M * (u + k * s)) : ℕ) : ℤ)
        = eN mr ((ξr * 2 ^ ((b + M * u) + (M * k) * s) : ℕ) : ℤ) := by
      intro s; congr 3; ring
    have heq : ∑ s ∈ range ((n + k - 1 - u) / k), f (u + k * s)
        = c * ∑ s ∈ range ((n + k - 1 - u) / k), eN mr ((ξr * 2 ^ ((b + M * u) + (M * k) * s) : ℕ) : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      simp only [f, hc, hr]
    rw [heq, norm_mul]
    have hcn : ‖c‖ = 1 := norm_eN _ _
    rw [hcn, one_mul]
    exact hpb mr (M * k) (b + M * u) _ ξr hmr hΩ hodd hord hξ
  refine (norm_sum_le _ _).trans ((sum_le_sum hinner).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul]
  have hcnt : ∑ u ∈ range k, (((n + k - 1 - u) / k : ℕ) : ℝ) = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun t => t % k) (s := range n) (t := range k)
      (fun t _ => mem_range.2 (Nat.mod_lt t hk))
    rw [card_range] at h
    have : ∀ u ∈ range k, ((range n).filter (fun t => t % k = u)).card = (n + k - 1 - u) / k := by
      intro u hu
      rw [filter_mod_eq_image n k u hk (mem_range.1 hu), card_image_of_injective _ (fun x y h => by
        exact Nat.eq_of_mul_eq_mul_left hk (by simpa using h)), card_range]
    rw [sum_congr rfl this] at h
    exact_mod_cast h.symm
  rw [hcnt]
  have hT0 : 0 ≤ T ^ (-ε) := by positivity
  have h2 : ∑ u ∈ range k, (((n + k - 1 - u) / k : ℕ) : ℝ) ^ (1 - ε) ≤ k * ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) := by
    have : ∀ u ∈ range k, (((n + k - 1 - u) / k : ℕ) : ℝ) ^ (1 - ε) ≤ ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) := by
      intro u _
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
      exact_mod_cast card_mod_class_le n k u hk
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
  nlinarith

/-! ## Splitting a character along a coprime factorization; conductor reduction -/

lemma eN_mul_split (ma mr : ℕ) (hma : ma ≠ 0) (hmr : mr ≠ 0) (u v x : ℤ) (huv : u * mr + v * ma = 1) :
    eN (ma * mr) x = eN ma (u * x) * eN mr (v * x) := by
  unfold eN
  rw [← Complex.exp_add]
  congr 1
  have h1 : (ma : ℂ) ≠ 0 := by exact_mod_cast hma
  have h2 : (mr : ℂ) ≠ 0 := by exact_mod_cast hmr
  have huvC : (u : ℂ) * mr + (v : ℂ) * ma = 1 := by exact_mod_cast huv
  push_cast
  have e : 2 * ↑Real.pi * Complex.I * (↑u * ↑x) / (ma : ℂ) + 2 * ↑Real.pi * Complex.I * (↑v * ↑x) / (mr : ℂ)
      = 2 * ↑Real.pi * Complex.I * ↑x * ((u : ℂ) * mr + (v : ℂ) * ma) / ((ma : ℂ) * mr) := by
    field_simp
  rw [e, huvC, mul_one]

/-- **Character splitting.** For coprime `m_a, m_r` and `ξ` coprime to `m_r` there are `ξ_a, ξ_r`
with `ξ_r` coprime to `m_r` and `e_{m_a m_r}(ξ y) = e_{m_a}(ξ_a y) e_{m_r}(ξ_r y)`. -/
lemma char_split (ma mr ξ : ℕ) (hma : ma ≠ 0) (hmr : mr ≠ 0) (hcop : Nat.Coprime ma mr)
    (hξ : Nat.Coprime ξ mr) :
    ∃ ξa ξr : ℕ, Nat.Coprime ξr mr ∧ ∀ y : ℕ,
      eN (ma * mr) ((ξ * y : ℕ) : ℤ) = eN ma ((ξa * y : ℕ) : ℤ) * eN mr ((ξr * y : ℕ) : ℤ) := by
  have hic : IsCoprime (mr : ℤ) (ma : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  obtain ⟨u, v, huv⟩ := hic
  have hmaz : (0 : ℤ) < ma := by exact_mod_cast Nat.pos_of_ne_zero hma
  have hmrz : (0 : ℤ) < mr := by exact_mod_cast Nat.pos_of_ne_zero hmr
  set A : ℤ := (ξ * u) % ma
  set R : ℤ := (ξ * v) % mr
  have hA0 : 0 ≤ A := Int.emod_nonneg _ hmaz.ne'
  have hR0 : 0 ≤ R := Int.emod_nonneg _ hmrz.ne'
  refine ⟨A.toNat, R.toNat, ?_, fun y => ?_⟩
  · -- `v ma ≡ 1 (mod mr)`, so `ξ v` is a unit mod `mr`
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hR0]
    have h1 : IsCoprime ((ξ : ℤ) * v) (mr : ℤ) := by
      apply IsCoprime.mul_left (Nat.isCoprime_iff_coprime.2 hξ)
      exact ⟨ma, u, by linarith⟩
    have : R = ξ * v - mr * ((ξ * v) / mr) := Int.emod_def _ _
    rw [this]
    have h2 := h1.add_mul_right_left (-((ξ : ℤ) * v / mr))
    have e : (ξ : ℤ) * v - mr * ((ξ * v) / mr) = ξ * v + (-((ξ : ℤ) * v / mr)) * mr := by ring
    rw [e]; exact h2
  · have hsplit := eN_mul_split ma mr hma hmr u v ((ξ * y : ℕ) : ℤ) huv
    rw [hsplit]
    have e1 : eN ma (u * ((ξ * y : ℕ) : ℤ)) = eN ma ((A.toNat * y : ℕ) : ℤ) := by
      apply eN_congr ma hma
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have e : (((A.toNat * y : ℕ) : ℤ)) = A * y := by push_cast; rw [Int.toNat_of_nonneg hA0]
      rw [e]
      refine ⟨-(y : ℤ) * ((ξ * u) / ma), ?_⟩
      have := Int.emod_def ((ξ : ℤ) * u) ma
      simp only [A] at this ⊢
      push_cast
      rw [this]; ring
    have e2 : eN mr (v * ((ξ * y : ℕ) : ℤ)) = eN mr ((R.toNat * y : ℕ) : ℤ) := by
      apply eN_congr mr hmr
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have e : (((R.toNat * y : ℕ) : ℤ)) = R * y := by push_cast; rw [Int.toNat_of_nonneg hR0]
      rw [e]
      refine ⟨-(y : ℤ) * ((ξ * v) / mr), ?_⟩
      have := Int.emod_def ((ξ : ℤ) * v) mr
      simp only [R] at this ⊢
      push_cast
      rw [this]; ring
    rw [e1, e2]

end MSP

end E3
