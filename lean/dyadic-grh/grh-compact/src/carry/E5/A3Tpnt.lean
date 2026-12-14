import E5.A3Tdecay

/-!
# Theorem 6.14 for complex tilts: the weighted sum
-/

namespace E5

open Real Finset ArithmeticFunction

lemma decay_point_r (r x : ℝ) (hr0' : 0 < r) (hr1' : r ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ r) (L : ℕ) (hL : 16 ≤ L) :
    (2 : ℝ) ^ (Nat.sqrt L / 2) * x ^ ((L - 1) / (Nat.sqrt L / 2)) ≤
      (√2 * r ^ 2) ^ Nat.sqrt L / r ^ 2 := by
  set s := Nat.sqrt L
  set t := s / 2
  have hs4 : 4 ≤ s := by
    have : 4 ≤ Nat.sqrt 16 := by norm_num [Nat.sqrt]
    exact this.trans (Nat.sqrt_le_sqrt hL)
  have ht1 : 1 ≤ t := by omega
  have hss : s * s ≤ L := Nat.sqrt_le L
  have hdiv : 2 * s - 2 ≤ (L - 1) / t := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (2 * s - 2) * t ≤ s * (s - 1) := by
      have h2t : 2 * t ≤ s := Nat.mul_div_le s 2
      calc (2 * s - 2) * t = 2 * t * (s - 1) := by
            rw [show 2 * s - 2 = 2 * (s - 1) by omega]; ring
        _ ≤ s * (s - 1) := Nat.mul_le_mul_right _ h2t
    have : s * (s - 1) ≤ L - 1 := by
      have : s * (s - 1) + s = s * s := by
        cases s with
        | zero => omega
        | succ k => simp [Nat.succ_sub_one]; ring
      omega
    omega
  have hr0 : 0 ≤ x := hx0
  have hrm := hx
  have hm0 := hr0'
  have hrm1 : r ≤ 1 := hr1'
  have h1 : x ^ ((L - 1) / t) ≤ r ^ (2 * s - 2) := by
    calc x ^ ((L - 1) / t) ≤ r ^ ((L - 1) / t) := pow_le_pow_left₀ hr0 hrm _
      _ ≤ r ^ (2 * s - 2) := pow_le_pow_of_le_one hm0.le hrm1 hdiv
  have h2 : (2 : ℝ) ^ t ≤ (√2) ^ s := by
    calc (2 : ℝ) ^ t = (√2) ^ (2 * t) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
      _ ≤ (√2) ^ s := pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (Nat.mul_div_le s 2)
  have h3 : r ^ (2 * s - 2) = (r ^ 2) ^ s / r ^ 2 := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_mul, show 2 * s - 2 + 2 = 2 * s by omega]
  calc (2 : ℝ) ^ t * x ^ ((L - 1) / t) ≤ (√2) ^ s * r ^ (2 * s - 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = (√2 * r ^ 2) ^ s / r ^ 2 := by rw [h3, mul_pow]; ring



set_option maxHeartbeats 1000000 in
theorem weighted_pnt3T (hG : LemmaGcharRestricted) (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ ψ : ℝ, |ψ| ≤ D0 / √L →
      ‖∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n -
          (2 : ℂ) ^ L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1))‖ ≤
        C * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3p ^ Nat.sqrt L := by
  obtain ⟨CG, hCG⟩ := hG
  have hC : TiltGBoundRestricted CG := hCG
  set KF : ℝ := (hMax HF : ℝ) / hMin HF
  set KG : ℝ := (hMax HG : ℝ) / hMin HG
  have hKF : 0 ≤ KF := by positivity
  have hKG : 0 ≤ KG := by positivity
  set κ32 : ℝ := ((2 ^ PF.m : ℕ) : ℝ) * KF
  set κ1 : ℝ := ((2 ^ PG.m : ℕ) : ℝ) * KG
  have hκ1 : 0 ≤ κ1 := by positivity
  -- the slack: for `|ψ| ≤ δ` the perturbed rates stay below `λ₊`
  have hl32 : lam32 < lam32p := by rw [lam32_val, lam32_valp]; norm_num
  have hl1 : lam1 < lam1p := by rw [lam1_val, lam1_valp]; norm_num
  have hr4 : r4m Q3 < 8 / 10 := by
    have h2 := r4m_sq Q3
    have h0 := r4m_pos Q3
    have : r4m Q3 ^ 2 < (8 / 10) ^ 2 := by rw [h2]; simp only [Q3]; norm_num
    nlinarith
  set δ : ℝ := min (min ((lam32p - lam32) / (6 * π * (KF + 1))) ((lam1p - lam1) / (4 * π * (KG + 1))))
    ((8 / 10 - r4m Q3) / (2 * π))
  have hδ : 0 < δ := by
    simp only [δ]
    refine lt_min (lt_min ?_ ?_) ?_
    · apply div_pos (by linarith); positivity
    · apply div_pos (by linarith); positivity
    · apply div_pos (by linarith); positivity
  have hslack : ∀ ψ : ℝ, |ψ| ≤ δ →
      lam32 + 2 * (2 * π * (3 / 2) * |ψ|) * KF ≤ lam32p ∧
      lam1 + 2 * (2 * π * |ψ|) * KG ≤ lam1p ∧ r4m Q3 + 2 * π * |ψ| ≤ 8 / 10 := by
    intro ψ hψ
    have h1 : |ψ| ≤ (lam32p - lam32) / (6 * π * (KF + 1)) := hψ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |ψ| ≤ (lam1p - lam1) / (4 * π * (KG + 1)) := hψ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : |ψ| ≤ (8 / 10 - r4m Q3) / (2 * π) := hψ.trans (min_le_right _ _)
    have hp := Real.pi_pos
    have ha := abs_nonneg ψ
    refine ⟨?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)] at h1; nlinarith
    · rw [le_div_iff₀ (by positivity)] at h2; nlinarith
    · rw [le_div_iff₀ (by positivity)] at h3; nlinarith
  have h32 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ ψ : ℝ, |ψ| ≤ δ → ∀ L : ℕ,
      ∑ h ∈ range (2 ^ L), ‖whatT q (-ψ) L (h / 2 ^ L)‖ ^ (3 / 2 : ℝ) ≤ κ32 * lam32p ^ L := by
    intro q h1 h2 ψ hψ L
    have := sum_whatT_le PF _ _ _ _ certF_ok (by rw [PF_p]; norm_num) (by rw [Q3_PF]; simp only [Q3]; norm_num)
      q (-ψ) (by rw [Q3_PF]; exact h1) (by rw [Q3_PF]; exact h2) L
    rw [PF_p, abs_neg] at this
    refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) (by positivity))
    have := (hslack ψ hψ).1
    simpa [lam32] using this
  have h1 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ ψ : ℝ, |ψ| ≤ δ → ∀ L : ℕ,
      ∑ h ∈ range (2 ^ L), ‖whatT q (-ψ) L (h / 2 ^ L)‖ ≤ κ1 * lam1p ^ L := by
    intro q h1 h2 ψ hψ L
    have := sum_whatT_le PG _ _ _ _ certG_ok (by simp [PG]) (by rw [Q3_PG]; simp only [Q3]; norm_num)
      q (-ψ) (by rw [Q3_PG]; exact h1) (by rw [Q3_PG]; exact h2) L
    have hp1 : ((PG.pa : ℝ) / PG.pb) = 1 := by simp [PG]
    rw [hp1, abs_neg] at this
    simp only [Real.rpow_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) (by positivity))
    have := (hslack ψ hψ).2.1
    have e : 2 * (2 * π * 1 * |ψ|) = 2 * (2 * π * |ψ|) := by ring
    simpa [lam1, e] using this
  obtain ⟨c, hc, hφ⟩ := Erdos10.Totient.totient_ge (1 / 100) (by norm_num)
  obtain ⟨c', hc', hφ'⟩ := Erdos10.Totient.totient_ge (1 / 10) (by norm_num)
  set A := 1 / c'
  have hA : 0 ≤ A := by positivity
  have hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρTp ^ t := by
    intro r t hr
    have hr1 : 1 ≤ r := by have := Nat.one_le_two_pow (n := t); omega
    have h := hφ' r hr1
    have hrt : ((2 : ℝ) ^ t) ≤ r := by exact_mod_cast hr.le
    have hpow : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t ≤ (r : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      norm_num
      exact Real.rpow_le_rpow (by positivity) hrt (by norm_num)
    have hφpos : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hρ : ρTp ^ t = 1 / ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t := by
      unfold ρTp; rw [Real.rpow_neg (by norm_num), inv_pow, one_div]
    rw [hρ, div_le_iff₀ hφpos]
    have h2 : c' * ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t ≤ Nat.totient r :=
      (mul_le_mul_of_nonneg_left hpow hc'.le).trans h
    have hb : 0 < ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t := by positivity
    simp only [A]
    rw [show 1 / c' * (1 / ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t) * (Nat.totient r : ℝ) =
      (Nat.totient r : ℝ) / (c' * ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t) by field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith
  set M : ℝ := ((2 ^ PG.m : ℕ) : ℝ) * ((hMax HG : ℝ) / hMin HG)
  have hM : 0 ≤ M := by positivity
  set KA := (κ32 ^ 4 * (|CG| + 2) ^ 6 * (16 * (√2) ^ 5) * ((1 + 8 * π) * 1704) ^ 2 * 2 ^ 12) ^ (1 / (6 : ℝ))
  set KC := (κ32 ^ 2 * (2 / c ^ 3) * 9 * (2 : ℝ) ^ ((97 / 100 : ℝ) * (24 / 25))) ^ (1 / (3 : ℝ))
  set KB := κ1 * (2 + 3 * √2 + 14)
  set KT := 1 / (8 / 10 : ℝ) ^ 2 + A * M * lam1p ^ 2 / ((1 - g3p) * √g3p)
  have hKA : 0 ≤ KA := by positivity
  have hKC : 0 ≤ KC := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hKT : 0 ≤ KT := by
    have := g3_posp; have : 0 < 1 - g3p := by linarith [g3_ltp]
    have := lam1_posp
    positivity
  refine ⟨KA + KC + KB + KT, by positivity, max 40 (⌈(D0 / δ) ^ 2⌉₊ + 1), fun L hL' q hlo hhi ψ hψ => ?_⟩
  have hL : 40 ≤ L := le_trans (le_max_left _ _) hL'
  have hψδ : |ψ| ≤ δ := by
    refine hψ.trans ?_
    have hL2 : (D0 / δ) ^ 2 < L := by
      have := Nat.le_ceil ((D0 / δ) ^ 2)
      have : ((⌈(D0 / δ) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL'
      push_cast at this; linarith
    have hsq : D0 / δ < √L := by
      rw [Real.lt_sqrt (by positivity)]; exact hL2
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hsq
    linarith
  obtain ⟨hs1, hs2, hs3⟩ := hslack ψ hψδ
  set G := mkGrid L hL
  set Am := 8 * L / 25
  have hGL : G.L = L := rfl
  have hAm1 : 1 ≤ Am := by omega
  have hAmQ : 2 * 2 ^ Am ≤ G.QD := by
    simp only [Grid.QD, G, mkGrid]
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAmL : 2 * Am + 2 ≤ G.L := by simp only [G, mkGrid]; omega
  have hrho : rho4 q + 2 * π * |ψ| ≤ 8 / 10 := by
    have := rho4_le_r4m Q3 (by simp only [Q3]; norm_num) (by simp only [Q3]; norm_num) hlo hhi
    linarith
  obtain ⟨TA, TC, hTA0, hTC0, hTA, hTC, hmain⟩ := weighted_raw3T CG hC (κ32 * lam32p ^ G.L) (κ1 * lam1p ^ G.L)
    c hc hφ A ρTp hA ρT_posp.le hinv G Am hAm1 hAmQ hAmL (by simp only [G, mkGrid]; omega) q ψ hlo hhi
    (by linarith) (h32 q hlo hhi ψ hψδ G.L) (h1 q hlo hhi ψ hψδ G.L)
  have hA' := TA_decayp κ32 CG G TA hTA0 hTA
  have hC' := TC_decayp κ32 c hc G Am (by simp only [G, mkGrid]; omega) TC hTC0 hTC
  have hB' := TB_decayp κ1 hκ1 G Am (by simp only [G, mkGrid]; omega)
  have hdp := decay_point_r (8 / 10) (rho4 q + 2 * π * |ψ|) (by norm_num) (by norm_num)
    (by have := Real.sqrt_nonneg (1 - 2 * q * (1 - q)); unfold rho4; positivity) hrho L (by omega)
  have hts := tail_sum3p L Am (by omega) A M hA hM
  -- everything in terms of `N = 2^L`, `s = ⌊√L⌋`
  rw [hGL] at hmain hA' hC' hB'
  have hN : ((G.N : ℕ) : ℝ) = (2 : ℝ) ^ L := by simp [Grid.N, G, mkGrid]
  rw [hN] at hA' hC' hB'
  set s := Nat.sqrt L
  set N : ℝ := (2 : ℝ) ^ L
  have hN0 : 0 ≤ N := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hγ0 : 0 ≤ γ3p ^ s := pow_nonneg γ3_posp.le _
  have hp4 : ∀ k ≤ 4, ((L : ℝ) + 1) ^ k ≤ ((L : ℝ) + 1) ^ 4 := fun k hk => pow_le_pow_right₀ hL1 hk
  have hp0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 4 := one_le_pow₀ hL1
  have tA : TA ≤ KA * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s := by
    refine hA'.trans ?_
    have h1 := pow_le_γ3p _ (by have := μA_posp; positivity) le_γ3Ap L
    calc N * KA * ((L : ℝ) + 1) ^ 3 * (μAp ^ (1 / (6 : ℝ))) ^ L ≤ N * KA * ((L : ℝ) + 1) ^ 4 * γ3p ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp4 3 (by norm_num)) (by positivity)) h1
            (by have := μA_posp; positivity) (by positivity)
      _ = _ := by ring
  have tC : TC ≤ KC * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s := by
    refine hC'.trans ?_
    have h1 := pow_le_γ3p _ (by have := μC_posp; positivity) le_γ3Cp L
    have hl : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ 4 := by
      have := hp4 1 (by norm_num); rwa [pow_one] at this
    calc N * KC * ((L : ℝ) + 1) * (μCp ^ (1 / (3 : ℝ))) ^ L ≤ N * KC * ((L : ℝ) + 1) ^ 4 * γ3p ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) h1
            (by have := μC_posp; positivity) (by positivity)
      _ = _ := by ring
  have tB : G.KB Am * (κ1 * lam1p ^ L) ≤ KB * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s := by
    refine hB'.trans ?_
    have hμB : max (max (lam1p / 2) μB1p) μB2p = μBp := rfl
    rw [hμB]
    have h1 := pow_le_γ3p _ (by have := μB2_posp; exact le_trans this.le (le_max_right _ _)) le_γ3Bp L
    have hμB0 : 0 ≤ μBp := le_trans μB2_posp.le (le_max_right _ _)
    calc N * KB * ((L : ℝ) + 1) ^ 3 * μBp ^ L ≤ N * KB * ((L : ℝ) + 1) ^ 4 * γ3p ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp4 3 (by norm_num)) (by positivity)) h1
            (pow_nonneg hμB0 _) (by positivity)
      _ = _ := by ring
  have tT : N * (2 ^ (s / 2) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / (s / 2)) +
      ∑ t ∈ Ico (s / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2))) ≤
      KT * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s := by
    have hP : (√2 * (8 / 10 : ℝ) ^ 2) ^ s ≤ γ3p ^ s := pow_le_pow_left₀ γP_posp.le le_γ3Pp s
    have hr2 : (0 : ℝ) < (8 / 10) ^ 2 := by norm_num
    have e1 : 2 ^ (s / 2) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / (s / 2)) ≤ 1 / (8 / 10 : ℝ) ^ 2 * γ3p ^ s := by
      refine hdp.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hP (by positivity)
    have e2 : ∑ t ∈ Ico (s / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2)) ≤
        A * M * lam1p ^ 2 / ((1 - g3p) * √g3p) * γ3p ^ s := hts
    calc N * (2 ^ (s / 2) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / (s / 2)) +
          ∑ t ∈ Ico (s / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2)))
        ≤ N * (KT * γ3p ^ s) := by
          apply mul_le_mul_of_nonneg_left _ hN0
          simp only [KT]; rw [add_mul]; exact add_le_add e1 e2
      _ = KT * N * 1 * γ3p ^ s := by ring
      _ ≤ KT * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp0 (by positivity)) hγ0
  have hM' : ((2 ^ PG.m : ℕ) : ℝ) * ((hMax HG : ℝ) / hMin HG) = M := rfl
  refine hmain.trans ?_
  simp only [hM'] at tT ⊢
  have : TA + G.KB Am * (κ1 * lam1p ^ L) + TC +
      N * (2 ^ (s / 2) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / (s / 2)) +
        ∑ t ∈ Ico (s / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2))) ≤
      (KA + KC + KB + KT) * N * ((L : ℝ) + 1) ^ 4 * γ3p ^ s := by
    have := add_le_add (add_le_add (add_le_add tA tB) tC) tT
    linarith
  refine le_trans ?_ this
  have hsum : ∑ x ∈ Ico (s / 2) (Am + 1),
      A * ρTp ^ x * (M * (lam1 + 2 * (2 * π * |ψ|) * ((hMax HG : ℝ) / (hMin HG : ℝ))) ^ (2 * x + 2)) ≤
      ∑ t ∈ Ico (s / 2) (Am + 1), A * ρTp ^ t * (M * lam1p ^ (2 * t + 2)) := by
    apply sum_le_sum; intro t _
    apply mul_le_mul_of_nonneg_left _ (by have := ρT_posp; positivity)
    apply mul_le_mul_of_nonneg_left _ hM
    apply pow_le_pow_left₀ (by have := lam1_pos; positivity)
    exact hs2
  have hN0' : 0 ≤ N := hN0
  have := mul_le_mul_of_nonneg_left
    (add_le_add_left hsum (2 ^ (s / 2) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / (s / 2)))) hN0'
  linarith



end E5
