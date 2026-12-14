import E4.Main

/-!
# Theorem 6.5 (`thm:growing-every`): Järviniemi's interval theorem applied to `n - p`

`JarviniemiInput` is Järviniemi's Theorem 3.2 (2022), stated as a named input: for every `ν > 0`
there is `d₀ > 0` such that, for large `x`, among any family of pairwise disjoint intervals
`[t, t + t^{0.45}] ⊆ [x, 2x]` at most `O(x^{0.18+ν})` contain at most `d₀ t^{0.45}/log x` primes.

`growing_every`: under it, for every `c ∈ (0, 0.275)` with `0.55 H₂(c/0.55) > 0.18` and every
`ε > 0`, every large `n` has a prime `p ≤ n` with `wt(n - p) ≤ (0.225 + c + ε) log₂ n`.
The root `c* = 0.0329762…` of `0.55 H₂(c/0.55) = 0.18` is the infimum of the admissible `c`.
-/

namespace E4

open Real Finset Filter

noncomputable section

/-- the number of primes in `[t, t + t^{0.45}]` -/
def primesIn (t : ℝ) : ℕ := ((Finset.Icc ⌈t⌉₊ ⌊t + t ^ (0.45 : ℝ)⌋₊).filter Nat.Prime).card

/-- **Järviniemi, Theorem 3.2** (named input): for every `ν > 0` there are `d₀ > 0`, `C`, `x₀`
such that for `x ≥ x₀` and every finite family `T` of pairwise disjoint intervals
`[t, t + t^{0.45}] ⊆ [x, 2x]`, at most `C x^{0.18+ν}` of them contain `≤ d₀ t^{0.45}/log x` primes.
(O. Järviniemi, *On large differences between consecutive primes*, arXiv:2212.10965v2,
Theorem 3.2, case `c = 0.45`. The source counts disjoint intervals `[n, n + n^c]` with integer
`n ∈ [x, 2x]`; real left endpoints and the extra condition `t + t^c ≤ 2x` reduce to that case at
the cost of a constant factor.) -/
def JarviniemiInput : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ d0 : ℝ, 0 < d0 ∧ ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ T : Finset ℝ,
    (∀ t ∈ T, x ≤ t ∧ t + t ^ (0.45 : ℝ) ≤ 2 * x) →
    (T : Set ℝ).Pairwise (fun t t' =>
      Disjoint (Set.Icc t (t + t ^ (0.45 : ℝ))) (Set.Icc t' (t' + t' ^ (0.45 : ℝ)))) →
    ((T.filter (fun t => (primesIn t : ℝ) ≤ d0 * t ^ (0.45 : ℝ) / Real.log x)).card : ℝ) ≤
      C * x ^ (0.18 + ν)

/-- the argument for one `n`: `M`-bit `a` with `k` ones, intervals starting at
`t_a = n - 2^m (a+1) + 1`; a rich interval contains a prime with `n - p = 2^m a + b`, `b < 2^m`,
and few `b` have more than `T'` ones. -/
theorem jarv_one (d0 C x0 ν : ℝ) (hd0 : 0 < d0)
    (hJ : ∀ x : ℝ, x0 ≤ x → ∀ T : Finset ℝ,
      (∀ t ∈ T, x ≤ t ∧ t + t ^ (0.45 : ℝ) ≤ 2 * x) →
      (T : Set ℝ).Pairwise (fun t t' =>
        Disjoint (Set.Icc t (t + t ^ (0.45 : ℝ))) (Set.Icc t' (t' + t' ^ (0.45 : ℝ)))) →
      ((T.filter (fun t => (primesIn t : ℝ) ≤ d0 * t ^ (0.45 : ℝ) / Real.log x)).card : ℝ) ≤
        C * x ^ (0.18 + ν))
    (n m M k T' : ℕ) (hm : 1 ≤ m) (hfit : 2 ^ m * 2 ^ M * 4 ≤ n)
    (hD : (n : ℝ) ^ (0.45 : ℝ) ≤ (2 : ℝ) ^ m / 2) (hx0 : x0 ≤ (n : ℝ) / 2)
    (hn4 : 4 ≤ n)
    (hcount : C * ((n : ℝ) / 2) ^ (0.18 + ν) < (M.choose k : ℝ))
    (htail : ((((range (2 ^ m)).filter (fun b => T' < wt b)).card : ℕ) : ℝ) <
      d0 * ((n : ℝ) / 2) ^ (0.45 : ℝ) / Real.log ((n : ℝ) / 2)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ wt (n - p) ≤ k + T' := by
  set D := 2 ^ m with hDdef
  set x : ℝ := (n : ℝ) / 2 with hx
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hx2 : 2 ≤ x := by rw [hx]; linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hD2 : 2 ≤ D := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa [hDdef] using this
  have hDR : ((D : ℕ) : ℝ) = (2 : ℝ) ^ m := by simp [hDdef]
  set A := (range (2 ^ M)).filter (fun a => wt a = k) with hA
  have hcardA : A.card = M.choose k := card_wt_eq M k
  -- the start points
  set t : ℕ → ℝ := fun a => ((n - D * (a + 1) + 1 : ℕ) : ℝ) with ht
  have hfitA : ∀ a ∈ A, D * (a + 1) * 4 ≤ n := by
    intro a ha
    simp only [hA, mem_filter, mem_range] at ha
    have h1 : D * (a + 1) ≤ D * 2 ^ M := Nat.mul_le_mul_left _ ha.1
    calc D * (a + 1) * 4 ≤ D * 2 ^ M * 4 := Nat.mul_le_mul_right 4 h1
      _ ≤ n := hfit
  have htR : ∀ a ∈ A, t a = (n : ℝ) - D * (a + 1) + 1 := by
    intro a ha
    have := hfitA a ha
    simp only [ht]
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith)]; push_cast; ring
  -- `t^{0.45} ≤ D/2` for `0 ≤ t ≤ n`
  have hpow : ∀ a ∈ A, (t a) ^ (0.45 : ℝ) ≤ (D : ℝ) / 2 := by
    intro a ha
    have h0 : 0 ≤ t a := Nat.cast_nonneg _
    have h1 : t a ≤ n := by
      rw [htR a ha]
      have : (1 : ℝ) ≤ D * (a + 1) := by
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
        have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        nlinarith
      linarith
    rw [hDR]; exact (Real.rpow_le_rpow h0 h1 (by norm_num)).trans hD
  have hinj : Set.InjOn t A := by
    intro a ha b hb hab
    have := htR a ha; have := htR b hb
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have : (a : ℝ) = b := by
      have h : t a = t b := hab
      rw [htR a ha, htR b hb] at h
      have := mul_left_cancel₀ hD0.ne' (show (D : ℝ) * (a + 1) = D * (b + 1) by linarith)
      linarith
    exact_mod_cast this
  set TT := A.image t with hTT
  have hcardT : TT.card = A.card := Finset.card_image_of_injOn hinj
  have hmem : ∀ s ∈ TT, x ≤ s ∧ s + s ^ (0.45 : ℝ) ≤ 2 * x := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    have h4 : ((D * (a + 1) * 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hfitA a ha
    push_cast at h4
    have hp := hpow a ha
    rw [htR a ha] at hp ⊢
    have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    constructor
    · rw [hx]; nlinarith
    · rw [hx]; nlinarith
  have hdisj : (TT : Set ℝ).Pairwise (fun s s' =>
      Disjoint (Set.Icc s (s + s ^ (0.45 : ℝ))) (Set.Icc s' (s' + s' ^ (0.45 : ℝ)))) := by
    intro s hs s' hs' hss'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs'
    have hab : a ≠ b := fun h => hss' (by rw [h])
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have p1 := hpow a ha; have p2 := hpow b hb
    rw [Set.mem_Icc] at hz1 hz2
    rw [htR a ha] at hz1 p1; rw [htR b hb] at hz2 p2
    have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      nlinarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      nlinarith
  have hpoor := hJ x hx0 TT hmem hdisj
  -- some interval is rich
  have hex : ∃ s ∈ TT, ¬ ((primesIn s : ℝ) ≤ d0 * s ^ (0.45 : ℝ) / Real.log x) := by
    by_contra hcon
    push Not at hcon
    have : TT.filter (fun s => (primesIn s : ℝ) ≤ d0 * s ^ (0.45 : ℝ) / Real.log x) = TT :=
      Finset.filter_true_of_mem (fun s hs => by simpa using hcon s hs)
    rw [this, hcardT, hcardA] at hpoor
    linarith
  obtain ⟨s, hs, hrich⟩ := hex
  push Not at hrich
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
  have hxs : x ≤ t a := (hmem _ hs).1
  have hlow : d0 * x ^ (0.45 : ℝ) / Real.log x ≤ d0 * (t a) ^ (0.45 : ℝ) / Real.log x := by
    gcongr
  have hbig : (((range (2 ^ m)).filter (fun b => T' < wt b)).card : ℝ) < primesIn (t a) := by
    calc _ < d0 * x ^ (0.45 : ℝ) / Real.log x := htail
      _ ≤ _ := hlow
      _ < _ := hrich
  have hbig' : ((range (2 ^ m)).filter (fun b => T' < wt b)).card < primesIn (t a) := by
    exact_mod_cast hbig
  -- the primes of the interval
  have hfa := hfitA a ha
  have hwa : wt a = k := by simp only [hA, mem_filter] at ha; exact ha.2
  have hint : ∀ p ∈ (Finset.Icc ⌈t a⌉₊ ⌊t a + (t a) ^ (0.45 : ℝ)⌋₊).filter Nat.Prime,
      D * a ≤ n - p ∧ n - p - D * a < D ∧ p ≤ n := by
    intro p hp
    simp only [mem_filter, Finset.mem_Icc] at hp
    have h1 : n - D * (a + 1) + 1 ≤ p := by
      have : ⌈t a⌉₊ = n - D * (a + 1) + 1 := by simp only [ht]; exact Nat.ceil_natCast _
      omega
    have h2 : (p : ℝ) ≤ t a + (D : ℝ) / 2 := by
      have := Nat.floor_le (show 0 ≤ t a + (t a) ^ (0.45 : ℝ) by positivity)
      have h3 : (p : ℝ) ≤ ⌊t a + (t a) ^ (0.45 : ℝ)⌋₊ := by exact_mod_cast hp.1.2
      linarith [hpow a ha]
    have h3 : p + D * a < n + 1 := by
      have hD0 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
      rw [htR a ha] at h2
      have : (p : ℝ) + D * a < n + 1 := by nlinarith
      exact_mod_cast this
    have e : D * (a + 1) = D * a + D := by ring
    omega
  by_contra hcon
  push Not at hcon
  apply absurd hbig'
  push Not
  apply Finset.card_le_card_of_injOn (fun p => n - p - D * a)
  · intro p hp
    obtain ⟨i1, i2, i3⟩ := hint p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    refine ⟨i2, ?_⟩
    have hP : p.Prime := (mem_filter.1 hp).2
    have h := hcon p hP i3
    have e : n - p = 2 ^ m * a + (n - p - D * a) := by rw [← hDdef]; omega
    rw [e, wt_two_pow_mul_add m a _ (by rw [← hDdef]; exact i2), hwa] at h
    omega
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨a1, a2, a3⟩ := hint p1 hp1
    obtain ⟨b1, b2, b3⟩ := hint p2 hp2
    simp only at heq
    omega

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.5**, modulo `JarviniemiInput`: for every `c ∈ (0, 0.275)` with
`0.55 H₂(c/0.55) > 0.18` and every `ε > 0`, every large `n` has a prime `p ≤ n` with
`wt(n - p) ≤ (0.225 + c + ε) log₂ n`. -/
theorem growing_every (hJ : JarviniemiInput) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 0.275)
    (hcH : 0.18 < 0.55 * H2 (c / 0.55)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (wt (n - p) : ℝ) ≤ (0.225 + c + ε) * logb 2 n := by
  set u := c / 0.55 with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u < 1 / 2 := by rw [hu, div_lt_iff₀ (by norm_num)]; linarith
  have hlog2 := log_pos one_lt_two
  have h12 : 0 < 1 / 2 - u := by linarith
  have hq : 0 < 2 / (1 / 2 - u) := by positivity
  set g := 0.55 * H2 u - 0.18 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set ν := g / 4 with hν
  have hν0 : 0 < ν := by positivity
  obtain ⟨d0, hd0, C, x0, hJν⟩ := hJ ν hν0
  set η : ℝ := min (ε / 4) (1 / 4) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := min_le_right _ _
  set α := 1 / 2 + η with hαdef
  set γ := log 2 - binEntropy α with hγdef
  have hγ : 0 < γ := by
    have : binEntropy α < log 2 := binEntropy_lt_log_two.2 (by
      intro h; rw [hαdef] at h; linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num])
    linarith
  set hu' := binEntropy u with hhu
  have hhu0 : 0 ≤ hu' := binEntropy_nonneg hu0.le (by linarith)
  have hhuH : 0.55 * hu' = (0.18 + g) * log 2 := by
    rw [hg, hhu, H2]; field_simp; ring
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  -- eventual inequalities in `L`
  have E1 : ∀ᶠ L : ℝ in atTop, 0.55 * L ≥ 8 + 2 / (1 / 2 - u) := by
    filter_upwards [eventually_log_lt 0.55 (8 + 2 / (1 / 2 - u)) 0 (by norm_num)] with L hL
    linarith
  have E2 : ∀ᶠ L : ℝ in atTop,
      log C' + log 2 + log L + 5 * hu' < (g - ν) * L * log 2 := by
    filter_upwards [eventually_log_lt ((g - ν) * log 2) (log C' + log 2 + 5 * hu') 1
      (by rw [hν]; nlinarith)] with L hL
    linarith
  have E3 : ∀ᶠ L : ℝ in atTop, 2 * binEntropy α + log (log 2) - log d0 + 0.45 * log 2 + log L <
      0.45 * γ * L := by
    filter_upwards [eventually_log_lt (0.45 * γ)
      (2 * binEntropy α + log (log 2) - log d0 + 0.45 * log 2) 1 (by positivity)] with L hL
    linarith
  have E4 : ∀ᶠ L : ℝ in atTop, 2 + 2 * η ≤ ε / 2 * L := by
    filter_upwards [eventually_log_lt (ε / 2) (2 + 2 * η) 0 (by positivity)] with L hL; linarith
  have EL := tendsto_logb_nat.eventually (E1.and (E2.and (E3.and (E4.and (eventually_ge_atTop 1)))))
  have EX : ∀ᶠ n : ℕ in atTop, x0 ≤ (n : ℝ) / 2 ∧ 4 ≤ n := by
    have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * x0)
    filter_upwards [h1, eventually_ge_atTop 4] with n hn hn4
    exact ⟨by linarith, hn4⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (EL.and EX)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨F1, F2, F3, F4, F5⟩, F6, hn4⟩ := hn₀ n hn
  set L := logb 2 (n : ℝ) with hL
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hnexp : (n : ℝ) = (2 : ℝ) ^ L := by rw [hL, Real.rpow_logb (by norm_num) (by norm_num) hn0]
  have hlogn : log n = L * log 2 := by
    rw [hnexp, Real.log_rpow (by norm_num)]
  -- parameters
  set m := ⌈0.45 * L⌉₊ + 1 with hm
  have hm1 : (0.45 * L + 1 : ℝ) ≤ m := by
    have := Nat.le_ceil (0.45 * L); rw [hm]; push_cast; linarith
  have hm2 : (m : ℝ) ≤ 0.45 * L + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 0.45 * L by positivity); rw [hm]; push_cast; linarith
  have hm1' : 1 ≤ m := by omega
  set fL := ⌊L⌋₊ with hfL
  have hfL1 : L - 1 < fL := by have := Nat.lt_floor_add_one L; linarith
  have hfL2 : (fL : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hfLm : m + 2 ≤ fL := by
    have : (m : ℝ) + 2 ≤ fL := by linarith
    exact_mod_cast this
  set M := fL - m - 2 with hM
  have hMR : (M : ℝ) = fL - m - 2 := by
    rw [hM, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hM1 : 0.55 * L - 5 ≤ (M : ℝ) := by rw [hMR]; linarith
  have hM2 : (M : ℝ) ≤ 0.55 * L - 3 := by rw [hMR]; linarith
  have hMpos : (0 : ℝ) < M := by linarith
  set k := ⌈u * M⌉₊ with hk
  have hk1 : u * M ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < u * M + 1 := Nat.ceil_lt_add_one (by positivity)
  set T' := ⌊α * m⌋₊ with hT'
  -- `2^m 2^M 4 ≤ n`
  have hfit : 2 ^ m * 2 ^ M * 4 ≤ n := by
    have e : 2 ^ m * 2 ^ M * 4 = 2 ^ fL := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    rw [e]
    have : (2 : ℝ) ^ fL ≤ n := by
      rw [hnexp, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfL2
    exact_mod_cast this
  have hD : (n : ℝ) ^ (0.45 : ℝ) ≤ (2 : ℝ) ^ m / 2 := by
    rw [hnexp, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ ((m : ℝ) - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- the count of intervals
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have hkM2 : (k : ℝ) / M ≤ 1 / 2 := by
    rw [div_le_iff₀ hMpos]
    have : 2 / (1 / 2 - u) ≤ M := by linarith
    have : 2 ≤ (1 / 2 - u) * M := by rwa [div_le_iff₀ h12, mul_comm] at this
    linarith
  have hkMu : u ≤ (k : ℝ) / M := by rw [le_div_iff₀ hMpos]; linarith
  have hent : hu' ≤ binEntropy ((k : ℝ) / M) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hu0.le, by linarith⟩
      ⟨by positivity, by linarith⟩ hkMu
  have hchoose := choose_ge M k hkM
  have hcount : C * ((n : ℝ) / 2) ^ (0.18 + ν) < (M.choose k : ℝ) := by
    refine lt_of_lt_of_le ?_ hchoose
    rw [lt_div_iff₀ (by positivity)]
    have h1 : C * ((n : ℝ) / 2) ^ (0.18 + ν) ≤ C' * exp ((0.18 + ν) * L * log 2) := by
      have : ((n : ℝ) / 2) ^ (0.18 + ν) ≤ (n : ℝ) ^ (0.18 + ν) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have e : (n : ℝ) ^ (0.18 + ν) = exp ((0.18 + ν) * L * log 2) := by
        rw [Real.rpow_def_of_pos hn0, hlogn]; ring_nf
      rw [e] at this
      calc C * ((n : ℝ) / 2) ^ (0.18 + ν) ≤ C' * ((n : ℝ) / 2) ^ (0.18 + ν) := by
            gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    have h2 : ((M : ℝ) + 1) ≤ 2 * L := by linarith
    have h3 : exp (M * hu') ≤ exp (M * binEntropy ((k : ℝ) / M)) := by
      apply exp_le_exp.2; exact mul_le_mul_of_nonneg_left hent hMpos.le
    have h4 : exp ((0.55 * L - 5) * hu') ≤ exp (M * hu') := by
      apply exp_le_exp.2; exact mul_le_mul_of_nonneg_right hM1 hhu0
    have h5 : C' * exp ((0.18 + ν) * L * log 2) * (2 * L) < exp ((0.55 * L - 5) * hu') := by
      apply lt_exp_of_log (by positivity)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_exp, log_mul (by norm_num) (by positivity)]
      have e : (0.55 * L - 5) * hu' = (0.18 + g) * L * log 2 - 5 * hu' := by
        rw [show (0.55 * L - 5) * hu' = L * (0.55 * hu') - 5 * hu' by ring, hhuH]; ring
      rw [e]; nlinarith
    calc C * ((n : ℝ) / 2) ^ (0.18 + ν) * ((M : ℝ) + 1)
        ≤ C' * exp ((0.18 + ν) * L * log 2) * (2 * L) := by
          apply mul_le_mul h1 h2 (by positivity) (by positivity)
      _ < _ := h5
      _ ≤ _ := h4.trans h3
  -- the residues with many ones
  have htail : ((((range (2 ^ m)).filter (fun b => T' < wt b)).card : ℕ) : ℝ) <
      d0 * ((n : ℝ) / 2) ^ (0.45 : ℝ) / Real.log ((n : ℝ) / 2) := by
    have hαm : 0 ≤ α * m := by positivity
    have e1 : (range (2 ^ m)).filter (fun b => T' < wt b) =
        (range (2 ^ m)).filter (fun b => α * m < wt b) := by
      apply Finset.filter_congr; intro b _; rw [hT', Nat.floor_lt hαm]
    rw [e1]
    have hc := card_wt_gt m ⌊α * m⌋₊
    have e2 : (range (2 ^ m)).filter (fun b => α * m < wt b) =
        (range (2 ^ m)).filter (fun b => ⌊α * m⌋₊ < wt b) := by
      apply Finset.filter_congr; intro b _; rw [Nat.floor_lt hαm]
    have e3 : (range (m + 1)).filter (fun j => ⌊α * m⌋₊ < j) =
        (range (m + 1)).filter (fun j : ℕ => α * m < j) := by
      apply Finset.filter_congr; intro j _; rw [Nat.floor_lt hαm]
    rw [e2, hc, e3]
    push_cast
    refine lt_of_le_of_lt (sum_choose_gt_le m α (by linarith) (by linarith)) ?_
    have hlx : 0 < Real.log ((n : ℝ) / 2) := Real.log_pos (by linarith)
    have hlx2 : Real.log ((n : ℝ) / 2) ≤ L * log 2 := by
      rw [← hlogn]; exact Real.log_le_log (by positivity) (by linarith)
    rw [lt_div_iff₀ hlx]
    have e4 : ((n : ℝ) / 2) ^ (0.45 : ℝ) = exp (0.45 * (L - 1) * log 2) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by norm_num), hlogn]
      ring_nf
    rw [e4]
    have h1 : exp (m * binEntropy α) ≤ exp ((0.45 * L + 2) * binEntropy α) := by
      apply exp_le_exp.2
      exact mul_le_mul_of_nonneg_right hm2 (binEntropy_nonneg (by linarith) (by linarith))
    have h2 : exp ((0.45 * L + 2) * binEntropy α) * (L * log 2) <
        d0 * exp (0.45 * (L - 1) * log 2) := by
      rw [← exp_log hd0, ← exp_add]
      apply lt_exp_of_log (by positivity)
      rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) hlog2.ne']
      have e : 0.45 * γ * L = 0.45 * L * log 2 - 0.45 * L * binEntropy α := by rw [hγdef]; ring
      nlinarith
    calc exp (m * binEntropy α) * Real.log ((n : ℝ) / 2)
        ≤ exp ((0.45 * L + 2) * binEntropy α) * (L * log 2) :=
          mul_le_mul h1 hlx2 hlx.le (by positivity)
      _ < _ := h2
  obtain ⟨p, hp, hpn, hw⟩ := jarv_one d0 C x0 ν hd0 (hJν) n m M k T' hm1' hfit hD F6 hn4 hcount htail
  refine ⟨p, hp, hpn, ?_⟩
  have hw' : (wt (n - p) : ℝ) ≤ k + T' := by exact_mod_cast hw
  have hT'R : (T' : ℝ) ≤ α * m := Nat.floor_le (by positivity)
  have hcM : u * M ≤ c * L - 3 * u := by
    have := mul_le_mul_of_nonneg_left hM2 hu0.le
    have e : u * (0.55 * L - 3) = c * L - 3 * u := by rw [hu]; field_simp
    linarith
  have hαm : α * m ≤ (1 / 2 + η) * (0.45 * L + 2) := by
    rw [hαdef]; exact mul_le_mul_of_nonneg_left hm2 (by positivity)
  have hL0 : 0 ≤ L := by linarith
  have hη45 : 0.45 * η * L ≤ ε / 2 * L := by
    have : 0.45 * η ≤ ε / 2 := by linarith
    exact mul_le_mul_of_nonneg_right this hL0
  have e2 : (1 / 2 + η) * (0.45 * L + 2) = 0.225 * L + 1 + 0.45 * η * L + 2 * η := by ring
  have e3 : (0.225 + c + ε) * L = 0.225 * L + c * L + ε / 2 * L + ε / 2 * L := by ring
  rw [e3]
  linarith only [hw', hk2, hT'R, hcM, hαm, e2, hη45, F4, hu0]

/-- `0.55 H₂(0.035/0.55) > 0.18` -/
lemma H2_035 : 0.18 < 0.55 * H2 (0.035 / 0.55) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : (0.035 / 0.55 : ℝ) = 7 / 110 := by norm_num
  rw [hu, H2]
  have e : binEntropy (7 / 110) = 7 / 110 * Real.log (110 / 7) + 103 / 110 * Real.log (110 / 103) := by
    rw [Real.binEntropy]; norm_num
  rw [e]
  have h1 : 7 / 110 ≤ Real.log (110 / 103) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 103 / 110 by norm_num)
    rw [show (110 : ℝ) / 103 = (103 / 110)⁻¹ by norm_num, Real.log_inv]; linarith
  have h2 : 4 * Real.log 2 - 1 / 55 ≤ Real.log (110 / 7) := by
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 112 / 110 by norm_num)
    have e2 : Real.log (110 / 7) = 4 * Real.log 2 - Real.log (112 / 110) := by
      rw [show (110 : ℝ) / 7 = 2 ^ 4 / (112 / 110) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    rw [e2]; linarith
  have h4 := Real.log_two_lt_d9
  have key : 0.18 * Real.log 2 <
      0.55 * (7 / 110 * Real.log (110 / 7) + 103 / 110 * Real.log (110 / 103)) := by
    nlinarith
  calc (0.18 : ℝ) = 0.18 * Real.log 2 / Real.log 2 := by field_simp
    _ < 0.55 * (7 / 110 * Real.log (110 / 7) + 103 / 110 * Real.log (110 / 103)) / Real.log 2 :=
        div_lt_div_of_pos_right key hl2
    _ = _ := by ring

/-- **Theorem 6.5, numerical form** (`c = 0.035`): modulo Järviniemi's theorem, every large `n`
has a prime `p ≤ n` with `wt(n - p) ≤ 0.2601 log₂ n`. -/
theorem growing_every_02601 (hJ : JarviniemiInput) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ 0.2601 * logb 2 n := by
  obtain ⟨n₀, h⟩ := growing_every hJ 0.035 (by norm_num) (by norm_num) H2_035 0.0001 (by norm_num)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := h n hn
  exact ⟨p, hp, h1, by rwa [show (0.225 : ℝ) + 0.035 + 0.0001 = 0.2601 by norm_num] at h2⟩

end

end E4
