import E5.A3decay

/-!
# Theorem 6.14 (A‴): the weighted prime number theorem on `[0.4159, 0.5841]`
-/

namespace E5

open Real Finset ArithmeticFunction

noncomputable def g3 : ℝ := ρT * lam1 ^ 2
noncomputable def μB : ℝ := max (max (lam1 / 2) μB1) μB2
noncomputable def γ3 : ℝ :=
  max (max (μA ^ (1 / (6 : ℝ))) (μC ^ (1 / (3 : ℝ)))) (max μB (max γP (max (√g3) ρ33)))

lemma g3_pos : 0 < g3 := by unfold g3; have := ρT_pos; have := lam1_pos; positivity
lemma g3_lt : g3 < 1 := ρT_lam

lemma rpow_frac_lt_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (k : ℝ) (hk : 0 < k) : x ^ (1 / k) < 1 :=
  Real.rpow_lt_one h0 h1 (by positivity)

lemma μB_lt : μB < 1 := by
  unfold μB
  exact max_lt (max_lt (by have := lam1_lt_two; linarith) μB1_lt) μB2_lt

lemma γ3_lt : γ3 < 1 := by
  unfold γ3
  refine max_lt (max_lt (rpow_frac_lt_one _ μA_pos.le μA_lt 6 (by norm_num))
    (rpow_frac_lt_one _ μC_pos.le μC_lt 3 (by norm_num))) (max_lt μB_lt (max_lt γP_lt (max_lt ?_ ρ33_lt)))
  rw [Real.sqrt_lt' one_pos]; simpa using g3_lt

lemma γ3_pos : 0 < γ3 := lt_of_lt_of_le ρ33_pos
  ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

lemma le_γ3A : μA ^ (1 / (6 : ℝ)) ≤ γ3 := (le_max_left _ _).trans (le_max_left _ _)
lemma le_γ3C : μC ^ (1 / (3 : ℝ)) ≤ γ3 := (le_max_right _ _).trans (le_max_left _ _)
lemma le_γ3B : μB ≤ γ3 := (le_max_left _ _).trans (le_max_right _ _)
lemma le_γ3P : γP ≤ γ3 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
lemma le_γ3g : √g3 ≤ γ3 :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
lemma le_γ33 : ρ33 ≤ γ3 :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- `ν^L ≤ γ3^{⌊√L⌋}` for `0 ≤ ν ≤ γ3` -/
lemma pow_le_γ3 (ν : ℝ) (h0 : 0 ≤ ν) (h : ν ≤ γ3) (L : ℕ) : ν ^ L ≤ γ3 ^ Nat.sqrt L := by
  have h1 : ν ≤ 1 := h.trans γ3_lt.le
  calc ν ^ L ≤ ν ^ Nat.sqrt L := pow_le_pow_of_le_one h0 h1 (Nat.sqrt_le_self L)
    _ ≤ γ3 ^ Nat.sqrt L := pow_le_pow_left₀ h0 h _

lemma tail_sum3 (L Am : ℕ) (hL : 16 ≤ L) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∑ t ∈ Ico (Nat.sqrt L / 2) (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2)) ≤
      A * M * lam1 ^ 2 / ((1 - g3) * √g3) * γ3 ^ Nat.sqrt L := by
  set s := Nat.sqrt L
  set t₁ := s / 2
  have e : ∀ t ∈ Ico t₁ (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2)) = A * M * lam1 ^ 2 * g3 ^ t := by
    intro t _; unfold g3; rw [mul_pow, pow_add, pow_mul]; ring
  rw [sum_congr rfl e, ← mul_sum]
  have hg := geom_Ico_le g3 g3_pos.le g3_lt t₁ (Am + 1)
  have hρs : g3 ^ t₁ ≤ γ3 ^ s / √g3 := by
    have hsq : (√g3) ^ 2 = g3 := Real.sq_sqrt g3_pos.le
    have h2t : s ≤ 2 * t₁ + 1 := by omega
    have hsg : 0 < √g3 := Real.sqrt_pos.2 g3_pos
    have hsg1 : √g3 < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using g3_lt
    rw [le_div_iff₀ hsg]
    calc g3 ^ t₁ * √g3 = (√g3) ^ (2 * t₁ + 1) := by rw [pow_succ, pow_mul, hsq]
      _ ≤ (√g3) ^ s := pow_le_pow_of_le_one hsg.le hsg1.le h2t
      _ ≤ γ3 ^ s := pow_le_pow_left₀ hsg.le le_γ3g s
  have hc : 0 ≤ A * M * lam1 ^ 2 := by have := lam1_pos; positivity
  have h1g : 0 < 1 - g3 := by linarith [g3_lt]
  calc A * M * lam1 ^ 2 * ∑ t ∈ Ico t₁ (Am + 1), g3 ^ t ≤ A * M * lam1 ^ 2 * (g3 ^ t₁ / (1 - g3)) :=
        mul_le_mul_of_nonneg_left hg hc
    _ ≤ A * M * lam1 ^ 2 * (γ3 ^ s / √g3 / (1 - g3)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact div_le_div_of_nonneg_right hρs h1g.le
    _ = _ := by field_simp

/-- the grid at `L` -/
def mkGrid (L : ℕ) (hL : 40 ≤ L) : Grid := ⟨L, L / 2 - 2, by omega, by omega, by omega⟩

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- **Weighted PNT on the A‴ window** `[0.4159, 0.5841]`, modulo Lemma 6.13 (character form). -/
theorem weighted_pnt3 (hG : LemmaGcharRestricted) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 40 ≤ L → ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 →
      |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| ≤
        C * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3 ^ Nat.sqrt L := by
  obtain ⟨CG, hCG⟩ := hG
  have hC : TiltGBoundRestricted CG := hCG
  obtain ⟨κ32, hκ32⟩ := window_bound_p PF _ _ _ _ certF_ok
  have h32 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ b : ℕ, Bsum q (3 / 2) b 0 ≤ κ32 * lam32 ^ b := by
    intro q h1 h2 b
    have := hκ32 q (by rw [Q3_PF]; exact h1) (by rw [Q3_PF]; exact h2) b 0 le_rfl one_pos
    rwa [PF_p] at this
  obtain ⟨κ1, hκ1⟩ := window_bound PG _ _ _ _ certG_ok ⟨rfl, rfl⟩
  have h1 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ b : ℕ, Bsum q 1 b 0 ≤ κ1 * lam1 ^ b := by
    intro q h1 h2 b
    exact hκ1 q (by rw [Q3_PG]; exact h1) (by rw [Q3_PG]; exact h2) b 0 le_rfl one_pos
  have hκ1 : 0 ≤ κ1 := by
    have := h1 (1 / 2) (by simp only [Q3]; norm_num) (by simp only [Q3]; norm_num) 0
    rw [Bsum_zero, pow_zero, mul_one] at this; linarith
  obtain ⟨c, hc, hφ⟩ := Erdos10.Totient.totient_ge (1 / 100) (by norm_num)
  obtain ⟨c', hc', hφ'⟩ := Erdos10.Totient.totient_ge (1 / 10) (by norm_num)
  set A := 1 / c'
  have hA : 0 ≤ A := by positivity
  have hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρT ^ t := by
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
    have hρ : ρT ^ t = 1 / ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ t := by
      unfold ρT; rw [Real.rpow_neg (by norm_num), inv_pow, one_div]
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
  set KT := 1 / r4m Q3 ^ 2 + A * M * lam1 ^ 2 / ((1 - g3) * √g3)
  have hKA : 0 ≤ KA := by positivity
  have hKC : 0 ≤ KC := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hKT : 0 ≤ KT := by
    have := g3_pos; have : 0 < 1 - g3 := by linarith [g3_lt]
    have := lam1_pos; have := r4m_pos Q3
    positivity
  refine ⟨KA + KC + KB + KT, by positivity, fun L hL q hlo hhi => ?_⟩
  set G := mkGrid L hL
  set Am := 8 * L / 25
  have hGL : G.L = L := rfl
  have hAm1 : 1 ≤ Am := by omega
  have hAmQ : 2 * 2 ^ Am ≤ G.QD := by
    simp only [Grid.QD, G, mkGrid]
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAmL : 2 * Am + 2 ≤ G.L := by simp only [G, mkGrid]; omega
  obtain ⟨TA, TC, hTA0, hTC0, hTA, hTC, hmain⟩ := weighted_raw3 CG hC κ32 κ1 h32 h1 c hc hφ A ρT hA ρT_pos.le
    hinv G Am hAm1 hAmQ hAmL (by simp only [G, mkGrid]; omega) q hlo hhi
  have hA' := TA_decay κ32 CG G TA hTA0 hTA
  have hC' := TC_decay κ32 c hc G Am (by simp only [G, mkGrid]; omega) TC hTC0 hTC
  have hB' := TB_decay κ1 hκ1 G Am (by simp only [G, mkGrid]; omega)
  have hdp := decay_point_gen Q3 (by simp only [Q3]; norm_num) (by simp only [Q3]; norm_num) hlo hhi L (by omega)
  have hts := tail_sum3 L Am (by omega) A M hA hM
  -- everything in terms of `N = 2^L`, `s = ⌊√L⌋`
  rw [hGL] at hmain hA' hC' hB'
  have hN : ((G.N : ℕ) : ℝ) = (2 : ℝ) ^ L := by simp [Grid.N, G, mkGrid]
  rw [hN] at hA' hC' hB'
  set s := Nat.sqrt L
  set N : ℝ := (2 : ℝ) ^ L
  have hN0 : 0 ≤ N := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hγ0 : 0 ≤ γ3 ^ s := pow_nonneg γ3_pos.le _
  have hp4 : ∀ k ≤ 4, ((L : ℝ) + 1) ^ k ≤ ((L : ℝ) + 1) ^ 4 := fun k hk => pow_le_pow_right₀ hL1 hk
  have hp0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 4 := one_le_pow₀ hL1
  have tA : TA ≤ KA * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
    refine hA'.trans ?_
    have h1 := pow_le_γ3 _ (by have := μA_pos; positivity) le_γ3A L
    calc N * KA * ((L : ℝ) + 1) ^ 3 * (μA ^ (1 / (6 : ℝ))) ^ L ≤ N * KA * ((L : ℝ) + 1) ^ 4 * γ3 ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp4 3 (by norm_num)) (by positivity)) h1
            (by have := μA_pos; positivity) (by positivity)
      _ = _ := by ring
  have tC : TC ≤ KC * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
    refine hC'.trans ?_
    have h1 := pow_le_γ3 _ (by have := μC_pos; positivity) le_γ3C L
    have hl : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ 4 := by
      have := hp4 1 (by norm_num); rwa [pow_one] at this
    calc N * KC * ((L : ℝ) + 1) * (μC ^ (1 / (3 : ℝ))) ^ L ≤ N * KC * ((L : ℝ) + 1) ^ 4 * γ3 ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) h1
            (by have := μC_pos; positivity) (by positivity)
      _ = _ := by ring
  have tB : G.KB Am * (κ1 * lam1 ^ L) ≤ KB * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
    refine hB'.trans ?_
    have hμB : max (max (lam1 / 2) μB1) μB2 = μB := rfl
    rw [hμB]
    have h1 := pow_le_γ3 _ (by have := μB2_pos; exact le_trans this.le (le_max_right _ _)) le_γ3B L
    have hμB0 : 0 ≤ μB := le_trans μB2_pos.le (le_max_right _ _)
    calc N * KB * ((L : ℝ) + 1) ^ 3 * μB ^ L ≤ N * KB * ((L : ℝ) + 1) ^ 4 * γ3 ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp4 3 (by norm_num)) (by positivity)) h1
            (pow_nonneg hμB0 _) (by positivity)
      _ = _ := by ring
  have tT : N * (2 ^ (s / 2) * rho4 q ^ ((L - 1) / (s / 2)) +
      ∑ t ∈ Ico (s / 2) (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2))) ≤
      KT * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
    have hP : (√2 * r4m Q3 ^ 2) ^ s ≤ γ3 ^ s := pow_le_pow_left₀ γP_pos.le le_γ3P s
    have hr2 : 0 < r4m Q3 ^ 2 := by have := r4m_pos Q3; positivity
    have e1 : 2 ^ (s / 2) * rho4 q ^ ((L - 1) / (s / 2)) ≤ 1 / r4m Q3 ^ 2 * γ3 ^ s := by
      refine hdp.trans ?_
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hP (by positivity)
    have e2 : ∑ t ∈ Ico (s / 2) (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2)) ≤
        A * M * lam1 ^ 2 / ((1 - g3) * √g3) * γ3 ^ s := hts
    calc N * (2 ^ (s / 2) * rho4 q ^ ((L - 1) / (s / 2)) +
          ∑ t ∈ Ico (s / 2) (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2)))
        ≤ N * (KT * γ3 ^ s) := by
          apply mul_le_mul_of_nonneg_left _ hN0
          simp only [KT]; rw [add_mul]; exact add_le_add e1 e2
      _ = KT * N * 1 * γ3 ^ s := by ring
      _ ≤ KT * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp0 (by positivity)) hγ0
  have hM' : ((2 ^ PG.m : ℕ) : ℝ) * ((hMax HG : ℝ) / hMin HG) = M := rfl
  refine hmain.trans ?_
  simp only [hM'] at tT ⊢
  have : TA + G.KB Am * (κ1 * lam1 ^ L) + TC +
      N * (2 ^ (s / 2) * rho4 q ^ ((L - 1) / (s / 2)) +
        ∑ t ∈ Ico (s / 2) (Am + 1), A * ρT ^ t * (M * lam1 ^ (2 * t + 2))) ≤
      (KA + KC + KB + KT) * N * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
    have := add_le_add (add_le_add (add_le_add tA tB) tC) tT
    linarith
  exact this


open Real Finset ArithmeticFunction in
/-- **Theorem 6.14, version A‴** (paper v24; real tilts), modulo Lemma 6.13 (character form):
`TiltPNT 0.4159 0.5841`, i.e. the certified window `[0.416, 0.584]` with the paper's endpoint slack. -/
theorem thm_A3_of_restricted (hG : LemmaGcharRestricted) : TiltPNT (4159 / 10000) (5841 / 10000) := by
  intro A hA
  obtain ⟨C, hC0, hC⟩ := weighted_pnt3 hG
  set k := ⌈A⌉₊
  obtain ⟨Cd, hCd⟩ := poly_geom_bdd γ3 γ3_pos γ3_lt (2 * k + 8)
  have hQ3 : Q3 = 5841 / 10000 := rfl
  have hCd0 : 0 ≤ Cd := le_trans (by have := γ3_pos; positivity) (hCd 0)
  refine ⟨(C + 2) / (2 * (1 - Q3)) * Cd + 81 * 40 ^ A, fun L hL z hz hlo hhi => ?_⟩
  set q := z / (1 + z) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hz' : q / (1 - q) = z := by
    simp only [q]; field_simp; ring
  have hm := mainT_pos (l := q) hq0 hq1 L
  rw [hz'] at hm
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLA : 0 < (L : ℝ) ^ (-A) := Real.rpow_pos_of_pos (by linarith) _
  have hmT : mainT L z = 2 * q * (1 + z) ^ L := by unfold mainT; simp only [q]; ring
  by_cases hL16 : 40 ≤ L
  · -- the main range
    have hlo' : 1 - Q3 ≤ q := by rw [hQ3]; norm_num at hlo ⊢; linarith
    have hhi' : q ≤ Q3 := by rw [hQ3]; exact hhi
    have hw := hC L hL16 q hlo' hhi'
    have hsplit := lam_w_split hq0 hq1 L
    rw [hz'] at hsplit
    have hrel := mainT_rel hq0 hq1 L
    rw [hz'] at hrel
    obtain ⟨hP0, hP1⟩ := PPs_bound (q := q) (q₁ := Q3) (by rw [hQ3]; norm_num) (by rw [hQ3]; norm_num) hlo' hhi' L
    set s := Nat.sqrt L
    set D := (2 : ℝ) ^ L * (1 - q) ^ L
    have hD : 0 < D := by have : 0 < 1 - q := by linarith
                          positivity
    have hN : (0 : ℝ) < 2 ^ L := by positivity
    -- the prime-power part in the same shape
    have hPP : PPs q L ≤ 2 * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
      refine hP1.trans ?_
      have hsq : √((2 : ℝ) ^ L) = (√2) ^ L := by
        rw [show (2 : ℝ) ^ L = ((√2) ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
          Real.sqrt_sq (by positivity)]
      have h1 : 1 ≤ √((2 : ℝ) ^ L) := by rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
      have h2 : √((2 : ℝ) ^ L) * (2 * Q3) ^ L = 2 ^ L * ρ33 ^ L := by
        rw [hsq, ← mul_pow, ← mul_pow]; congr 1; simp only [ρ33]; ring
      have h3 : ρ33 ^ L ≤ γ3 ^ s :=
        (pow_le_pow_of_le_one ρ33_pos.le ρ33_lt.le (Nat.sqrt_le_self L)).trans (pow_le_pow_left₀ ρ33_pos.le le_γ33 s)
      have h4 : ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) ^ 4 := by
        have : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by
          calc (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
            _ = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have hq1p : 0 ≤ (2 * Q3) ^ L := by rw [hQ3]; positivity
      calc (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * (2 * Q3) ^ L
          ≤ (2 * √((2 : ℝ) ^ L)) * (((L : ℝ) + 1) * L) * (2 * Q3) ^ L := by
            rw [mul_assoc (√((2 : ℝ) ^ L) + 1)]
            apply mul_le_mul_of_nonneg_right _ hq1p
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (((L : ℝ) + 1) * L) * (√((2 : ℝ) ^ L) * (2 * Q3) ^ L) := by ring
        _ = 2 * (((L : ℝ) + 1) * L) * (2 ^ L * ρ33 ^ L) := by rw [h2]
        _ ≤ 2 * (((L : ℝ) + 1) ^ 4) * (2 ^ L * γ3 ^ s) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num))
              (mul_le_mul_of_nonneg_left h3 hN.le) (by have := ρ33_pos; positivity) (by positivity)
        _ = _ := by ring
    -- relative error
    have hdiff : D * (tiltSum L z - mainT L z) =
        (∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L) - PPs q L := by
      rw [mul_sub, ← hrel, hsplit]; ring
    have hbound : D * |tiltSum L z - mainT L z| ≤ (C + 2) * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
      have e : D * |tiltSum L z - mainT L z| = |D * (tiltSum L z - mainT L z)| := by
        rw [abs_mul, abs_of_pos hD]
      rw [e, hdiff]
      calc |(∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L) - PPs q L|
          ≤ |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| + |PPs q L| := abs_sub _ _
        _ ≤ C * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3 ^ s + 2 * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by
            rw [abs_of_nonneg hP0]; exact add_le_add hw hPP
        _ = _ := by ring
    -- decay: (L+1)^4 γ3^s ≤ Cd L^{-A}
    have hdec : ((L : ℝ) + 1) ^ 4 * γ3 ^ s ≤ Cd * (L : ℝ) ^ (-A) := by
      have hLs : (L : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt L
        have : L + 1 ≤ (s + 1) * (s + 1) := this
        have : ((L + 1 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; nlinarith
      have hAk : (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ k := by
        calc (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) hA.le
          _ ≤ ((L : ℝ) + 1) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
          _ = ((L : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      have hkey : (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) ≤ Cd := by
        calc (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) ≤ ((L : ℝ) + 1) ^ k * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) :=
              mul_le_mul_of_nonneg_right hAk (by have := γ3_pos; positivity)
          _ = ((L : ℝ) + 1) ^ (k + 4) * γ3 ^ s := by ring
          _ ≤ (((s : ℝ) + 1) ^ 2) ^ (k + 4) * γ3 ^ s :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLs _) (by have := γ3_pos; positivity)
          _ = ((s : ℝ) + 1) ^ (2 * k + 8) * γ3 ^ s := by rw [← pow_mul]; ring_nf
          _ ≤ Cd := hCd s
      have hLA' : (L : ℝ) ^ (-A) = 1 / (L : ℝ) ^ A := by rw [Real.rpow_neg (by linarith), one_div]
      rw [hLA', ← div_eq_mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    -- conclude
    have hNm : (2 : ℝ) ^ L = D * mainT L z / (2 * q) := by rw [hrel]; field_simp
    have h2q : 2 * (1 - Q3) ≤ 2 * q := by linarith
    have h2q0 : 0 < 2 * (1 - Q3) := by rw [hQ3]; norm_num
    have : |tiltSum L z - mainT L z| ≤ (C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) * mainT L z := by
      have hb2 := hbound
      rw [hNm] at hb2
      rw [← mul_le_mul_iff_of_pos_left hD]
      calc D * |tiltSum L z - mainT L z| ≤ (C + 2) * (D * mainT L z / (2 * q)) * ((L : ℝ) + 1) ^ 4 * γ3 ^ s := hb2
        _ = D * ((C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) * mainT L z) := by field_simp
    refine this.trans ?_
    have hg0 : 0 ≤ ((L : ℝ) + 1) ^ 4 * γ3 ^ s := by have := γ3_pos; positivity
    calc (C + 2) / (2 * q) * (((L : ℝ) + 1) ^ 4 * γ3 ^ s) * mainT L z
        ≤ (C + 2) / (2 * (1 - Q3)) * (Cd * (L : ℝ) ^ (-A)) * mainT L z := by
          apply mul_le_mul_of_nonneg_right _ hm.le
          apply mul_le_mul (div_le_div_of_nonneg_left (by linarith) h2q0 h2q) hdec hg0 (by positivity)
      _ ≤ ((C + 2) / (2 * (1 - Q3)) * Cd + 81 * 40 ^ A) * (L : ℝ) ^ (-A) * mainT L z := by
          apply mul_le_mul_of_nonneg_right _ hm.le
          have : 0 ≤ 81 * 40 ^ A * (L : ℝ) ^ (-A) := by positivity
          nlinarith
  · -- small L: trivial bound
    push Not at hL16
    obtain ⟨ht0, ht1⟩ := tiltSum_le L z hz
    have h1z : 0 < (1 + z) ^ L := by positivity
    have h2q : (1 / 2 : ℝ) ≤ 2 * q := by norm_num at hlo; linarith
    have hLs : (L : ℝ) ≤ 40 := by exact_mod_cast hL16.le
    have htriv : |tiltSum L z - mainT L z| ≤ 81 * mainT L z := by
      have : tiltSum L z ≤ 80 * mainT L z := by
        rw [hmT]
        calc tiltSum L z ≤ L * (1 + z) ^ L := ht1
          _ ≤ 40 * (1 + z) ^ L := mul_le_mul_of_nonneg_right hLs h1z.le
          _ ≤ 80 * (2 * q * (1 + z) ^ L) := by nlinarith
      rw [abs_le]; constructor <;> linarith
    refine htriv.trans ?_
    apply mul_le_mul_of_nonneg_right _ hm.le
    have hA16 : (L : ℝ) ^ A ≤ 40 ^ A := Real.rpow_le_rpow (by linarith) hLs hA.le
    have : 1 ≤ 40 ^ A * (L : ℝ) ^ (-A) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      linarith
    have hc : 0 ≤ (C + 2) / (2 * (1 - Q3)) * Cd * (L : ℝ) ^ (-A) := by
      have : 0 < 1 - Q3 := by rw [hQ3]; norm_num
      positivity
    nlinarith


end E5

namespace E5

/-- **Corollary 6.15 (paper v24 window)**: for `λ ∈ (1/2, 0.584]` and `λ ∈ [0.416, 1/2)`, the counts of
primes `p < 2^L` with `s₂(p) ≥ λL` (resp. `≤ λL`) are `2^{L H₂(λ) + O(√(L log L))}`, modulo Lemma 6.13
(character form) only. -/
theorem cor_6_15_v24_of_restricted (hG : LemmaGcharRestricted) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 584 / 1000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 416 / 1000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15_paper (thm_A3_of_restricted hG)

/-- A′ also follows from Lemma 6.13 alone (the A‴ window contains the A′ window). -/
theorem thm_Aprime_of_A3_restricted (hG : LemmaGcharRestricted) : TiltPNT (46674 / 100000) (53326 / 100000) := by
  intro A hA
  obtain ⟨C, hC⟩ := thm_A3_of_restricted hG A hA
  exact ⟨C, fun L hL z hz h1 h2 => hC L hL z hz (by linarith) (by linarith)⟩

/-- Compatibility with the original unrestricted hypothesis. -/
theorem thm_A3 (hG : LemmaGchar) : TiltPNT (4159 / 10000) (5841 / 10000) :=
  thm_A3_of_restricted (lemmaGchar_to_restricted hG)

/-- Compatibility with the original unrestricted hypothesis. -/
theorem cor_6_15_v24 (hG : LemmaGchar) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 584 / 1000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 416 / 1000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15_v24_of_restricted (lemmaGchar_to_restricted hG)

/-- Compatibility with the original unrestricted hypothesis. -/
theorem thm_Aprime_of_A3 (hG : LemmaGchar) : TiltPNT (46674 / 100000) (53326 / 100000) :=
  thm_Aprime_of_A3_restricted (lemmaGchar_to_restricted hG)

end E5
