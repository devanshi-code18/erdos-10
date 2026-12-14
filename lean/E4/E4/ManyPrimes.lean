import E4.FewOnes

/-!
# Theorem 6.9 (`thm:growing-ldev`): many primes with few ones

`many_primes_few_ones`: from the mean value for `X^θ ≤ h ≤ X`, for `λ`, `ϑ ∈ (θ, 1/2]` with
`a = (λ - ϑ/2)/(1 - ϑ) ∈ (0, 1/2]` and `(1 - ϑ) H₂(a) > 1 - 2ϑ`, and every `ε > 0`,
`#{p < X : wt p ≤ λ log₂ X} ≥ X^{ϑ + (1-ϑ) H₂(a) - ε}` for large `X`. Maximizing over `ϑ` gives
the paper's `e_RH(λ)`.

`core_count` is the counting form of `core_up`: every rich upward window contributes all its primes
except those whose residue is heavy.
-/

namespace E4

open Real Finset Chebyshev Filter

noncomputable section

/-- the counting form of the upward block argument -/
theorem core_count (C : ℝ) (k n l L' k0 T R L0 : ℕ) (hn : n = 2 * 2 ^ L0) (hl : 1 ≤ l)
    (hfit : 2 ^ l * 2 ^ L' * 8 ≤ n)
    (hsel : ∫ x in ((n : ℝ) / 2)..2 * ((n : ℝ) / 2),
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k)
    (htail : ((R : ℝ) + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log n ≤ (2 : ℝ) ^ l / 4) :
    ∃ P : ℕ, (P : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k ∧
      (L'.choose k0 - P) * (R + 1 - ((range (2 ^ l)).filter (fun r => T < wt r)).card) ≤
        ((range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧ wt p ≤ k0 + T + 2)).card := by
  set y : ℕ := 2 ^ l with hy
  set M := 2 ^ L0 with hM
  have hyl : 2 ^ l = y := rfl
  have hy2 : 2 ≤ y := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    simpa using this
  have hyR : ((y : ℕ) : ℝ) = (2 : ℝ) ^ l := by simp [hy]
  have hnM : (n : ℝ) / 2 = M := by rw [hn]; push_cast; ring
  set S' := (range (2 ^ L')).filter (fun s => wt s = k0) with hS'
  have hcardS : S'.card = L'.choose k0 := card_wt_eq L' k0
  set RT := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hRT
  have hfit' : ∀ u ∈ S', y * (u + 1) * 8 ≤ n := by
    intro u hu
    simp only [hS', mem_filter, mem_range] at hu
    have h1 : y * (u + 1) ≤ y * 2 ^ L' := Nat.mul_le_mul_left _ hu.1
    exact le_trans (Nat.mul_le_mul_right 8 h1) hfit
  set A : ℕ → ℕ := fun u => M + y * u with hA
  set W : ℕ → Finset ℕ := fun u => (Ioc (A u) (A u + y)).filter Nat.Prime with hW
  set Poor := S'.filter (fun u => (W u).card ≤ R) with hPoor
  set Rich := S'.filter (fun u => ¬ (W u).card ≤ R) with hRich
  refine ⟨Poor.card, ?_, ?_⟩
  · -- the poor windows
    set h : ℝ := (2 : ℝ) ^ l / 2 with hh
    have hh1 : 1 ≤ h := by
      have : (2 : ℝ) ≤ 2 ^ l := by exact_mod_cast hy2
      rw [hh]; linarith
    apply card_le_of_selberg C ((n : ℝ) / 2) h k (by positivity) (by linarith) hsel Poor
      (fun u => ((A u : ℕ) : ℝ))
    · intro u hu x hx
      have hf := hfit' u (mem_filter.1 hu).1
      have h8 : ((y * (u + 1) * 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast hf
      push_cast at h8
      simp only [hA, Set.mem_Icc] at hx ⊢
      push_cast at hx
      rw [hnM]
      have hnM2 : (n : ℝ) = 2 * M := by linarith [hnM]
      rw [hyR] at hx h8
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      constructor <;> nlinarith
    · intro u _ v _ huv
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxu hxv
      simp only [hA, Set.mem_Icc] at hxu hxv
      push_cast at hxu hxv
      rw [hyR] at hxu hxv
      have hy0 : (0 : ℝ) < 2 ^ l := by positivity
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have : (u : ℝ) + 1 ≤ v := by exact_mod_cast hlt
        rw [hh] at hxu; nlinarith
      · have : (v : ℝ) + 1 ≤ u := by exact_mod_cast hlt
        rw [hh] at hxv; nlinarith
    · intro u hu x hx
      have hu' := mem_filter.1 hu
      have hf := hfit' u hu'.1
      have hyn : 2 ^ l ≤ A u + y := by simp only [hA]; omega
      have hnN : A u + y ≤ n := by
        have e : y * (u + 1) = y * u + y := by ring
        simp only [hA]; rw [hn] at hf ⊢; omega
      have hbad := hu'.2
      have hwin : (Ioc (A u + y - 2 ^ l) (A u + y)).filter Nat.Prime = W u := by
        simp only [hW]; rw [show A u + y - 2 ^ l = A u by omega]
      rw [← hwin] at hbad
      exact poor_psi (A u + y) l R n hyn hnN hbad htail x (by
        have e : (((A u + y : ℕ) : ℝ) - 2 ^ l) = ((A u : ℕ) : ℝ) := by push_cast; rw [hyR]; ring
        rw [e]; exact hx)
  · -- the rich windows
    have hsplit : Rich.card = S'.card - Poor.card := by
      have := Finset.card_filter_add_card_filter_not (s := S') (p := fun u => (W u).card ≤ R)
      rw [← hPoor, ← hRich] at this; omega
    set G : ℕ → Finset ℕ := fun u => (W u).filter (fun p => wt (p - 1 - A u) ≤ T) with hG
    -- each rich window has at least `R + 1 - RT` good primes
    have hGu : ∀ u ∈ Rich, R + 1 - RT ≤ (G u).card := by
      intro u hu
      have hR := (mem_filter.1 hu).2
      have hheavy : ((W u).filter (fun p => ¬ wt (p - 1 - A u) ≤ T)).card ≤ RT := by
        apply Finset.card_le_card_of_injOn (fun p => p - 1 - A u)
        · intro p hp
          simp only [hW, coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ioc] at hp
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
          refine ⟨?_, by omega⟩
          rw [hyl]; omega
        · intro p1 hp1 p2 hp2 heq
          simp only [hW, coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ioc] at hp1 hp2
          simp only at heq
          omega
      have := Finset.card_filter_add_card_filter_not (s := W u)
        (p := fun p => wt (p - 1 - A u) ≤ T)
      have hGeq : G u = (W u).filter (fun p => wt (p - 1 - A u) ≤ T) := rfl
      rw [← hGeq] at this
      omega
    -- the good primes of distinct windows are distinct and good overall
    have hGsub : Rich.biUnion G ⊆
        (range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧ wt p ≤ k0 + T + 2) := by
      intro p hp
      simp only [mem_biUnion] at hp
      obtain ⟨u, hu, hpu⟩ := hp
      have hu' := mem_filter.1 hu
      have hwu : wt u = k0 := by simp only [hS', mem_filter] at hu'; exact hu'.1.2
      have hf := hfit' u hu'.1
      have hyuM : y * u + y < M := by
        have e : y * (u + 1) = y * u + y := by ring
        rw [hn] at hf; omega
      simp only [hG, hW, mem_filter, mem_Ioc] at hpu
      have hAu : A u = M + y * u := rfl
      rw [hAu] at hpu
      simp only [mem_filter, mem_range]
      refine ⟨by rw [pow_succ]; omega, hpu.1.2, by omega, ?_⟩
      set r := p - 1 - (M + y * u) with hr
      have hr_lt : r < y := by omega
      have e1 : p - 1 = 2 ^ L0 * 1 + (y * u + r) := by rw [← hM]; omega
      have h1 : wt (p - 1) = wt 1 + wt (y * u + r) := by
        rw [e1]; exact wt_two_pow_mul_add L0 1 _ (by rw [← hM]; omega)
      have h2 : wt (y * u + r) = wt u + wt r := by rw [← hyl]; exact wt_two_pow_mul_add l u r hr_lt
      have h3 : wt 1 = 1 := by rw [wt_def]; norm_num [wt_zero]
      have h4 : wt p ≤ wt (p - 1) + 1 := by
        have := wt_succ_le (p - 1)
        rwa [show p - 1 + 1 = p by have := hpu.1.2.one_lt; omega] at this
      have := hpu.2
      omega
    have hdisj : (Rich : Set ℕ).PairwiseDisjoint G := by
      intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpu hpv
      simp only [hG, hW, mem_filter, mem_Ioc] at hpu hpv
      have hAu : A u = M + y * u := rfl
      have hAv : A v = M + y * v := rfl
      rw [hAu] at hpu; rw [hAv] at hpv
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have : y * u + y ≤ y * v := by
          have := Nat.mul_le_mul_left y (show u + 1 ≤ v by omega); rw [mul_add, mul_one] at this; exact this
        omega
      · have : y * v + y ≤ y * u := by
          have := Nat.mul_le_mul_left y (show v + 1 ≤ u by omega); rw [mul_add, mul_one] at this; exact this
        omega
    calc (L'.choose k0 - Poor.card) * (R + 1 - RT) = Rich.card * (R + 1 - RT) := by
          rw [hsplit, hcardS]
      _ = ∑ u ∈ Rich, (R + 1 - RT) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ Rich, (G u).card := Finset.sum_le_sum hGu
      _ = (Rich.biUnion G).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hGsub

lemma rpow_le_of_log2 (X t : ℝ) (L : ℕ) (hX1 : (2 : ℝ) ^ L ≤ X) (hX2 : X < (2 : ℝ) ^ (L + 1)) :
    X ^ t ≤ Real.exp ((|t| + t * L) * log 2) := by
  have hlog2 := log_pos one_lt_two
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have h1 : (L : ℝ) * log 2 ≤ log X := by
    rw [← Real.log_pow]; exact log_le_log (by positivity) hX1
  have h2 : log X ≤ ((L : ℝ) + 1) * log 2 := by
    have := log_le_log hX0 hX2.le
    rw [Real.log_pow] at this; push_cast at this; linarith
  rw [Real.rpow_def_of_pos hX0]
  apply exp_le_exp.2
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_left h2 ht
    nlinarith
  · rw [abs_of_nonpos ht]
    have := mul_le_mul_of_nonpos_left h1 ht
    nlinarith

/-- the good residues of a rich window: `R + 1 - R_T ≥ 2^l/(16 L log 2)` -/
lemma heavy_bound (l T : ℕ) (α γ LR : ℝ) (hα1 : 1 / 2 < α) (hα2 : α < 1) (hT : T = ⌊α * l⌋₊)
    (hγdef : γ = log 2 - binEntropy α) (hLR : 1 ≤ LR)
    (F4 : 32 * LR * log 2 ≤ exp (γ * l)) :
    ((range (2 ^ l)).filter (fun r => T < wt r)).card ≤ ⌊(2 : ℝ) ^ l / (8 * LR * log 2)⌋₊ + 1 ∧
    (2 : ℝ) ^ l / (16 * LR * log 2) ≤
      ((⌊(2 : ℝ) ^ l / (8 * LR * log 2)⌋₊ + 1 - ((range (2 ^ l)).filter (fun r => T < wt r)).card
        : ℕ) : ℝ) := by
  set RT := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hRT
  set R := ⌊(2 : ℝ) ^ l / (8 * LR * log 2)⌋₊ with hR
  have hlog2 := log_pos one_lt_two
  have hyR : (2 : ℝ) ^ l = exp (l * log 2) := two_pow_eq_exp l
  have hRTle : (RT : ℝ) ≤ exp (l * binEntropy α) := by
    rw [hRT, card_wt_gt]
    push_cast
    refine le_trans ?_ (sum_choose_gt_le l α hα1.le hα2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have := Nat.lt_floor_add_one (α * l)
      have h2 : (T : ℝ) + 1 ≤ j := by exact_mod_cast hj.2
      rw [hT] at h2; linarith
    · intro j _ _; positivity
  have hyL : 0 < 16 * LR * log 2 := by positivity
  have hRTsmall : (RT : ℝ) + 1 ≤ (2 : ℝ) ^ l / (16 * LR * log 2) := by
    rw [le_div_iff₀ hyL]
    have e : exp (l * binEntropy α) * exp (γ * l) = (2 : ℝ) ^ l := by
      rw [← exp_add, hyR]; congr 1; rw [hγdef]; ring
    have h1 : 1 ≤ exp (l * binEntropy α) := one_le_exp (by
      have := binEntropy_nonneg (show 0 ≤ α by linarith) (show α ≤ 1 by linarith); positivity)
    calc ((RT : ℝ) + 1) * (16 * LR * log 2) ≤ 2 * exp (l * binEntropy α) * (16 * LR * log 2) := by
          gcongr; linarith
      _ = exp (l * binEntropy α) * (32 * LR * log 2) := by ring
      _ ≤ exp (l * binEntropy α) * exp (γ * l) := by gcongr
      _ = _ := e
  have hRlow : (2 : ℝ) ^ l / (8 * LR * log 2) < R + 1 := Nat.lt_floor_add_one _
  have hhalf : (2 : ℝ) ^ l / (8 * LR * log 2) = 2 * ((2 : ℝ) ^ l / (16 * LR * log 2)) := by
    field_simp; ring
  have hRT_R : RT ≤ R + 1 := by
    have : (RT : ℝ) ≤ R + 1 := by
      have : 0 ≤ (2 : ℝ) ^ l / (16 * LR * log 2) := by positivity
      linarith
    exact_mod_cast this
  refine ⟨hRT_R, ?_⟩
  rw [Nat.cast_sub hRT_R]; push_cast
  linarith

/-- the number of windows: `C(L', k₀) ≥ exp(((1-ϑ)L - 4) H(a''))/L` -/
lemma choose_bound (L' k0 : ℕ) (a' a'' δ1 ϑ LR : ℝ) (hδ1 : 0 < δ1) (ha'' : a'' = a' - δ1)
    (ha''0 : 0 < a'') (ha'2 : a' ≤ 1 / 2) (hk0 : k0 = ⌊a' * L'⌋₊) (hL'δ : 1 / δ1 ≤ L')
    (hL'1 : (1 - ϑ) * LR - 4 ≤ L') (hL'2 : (L' : ℝ) + 1 ≤ LR) :
    exp (((1 - ϑ) * LR - 4) * binEntropy a'') / LR ≤ (L'.choose k0 : ℝ) := by
  have hL'pos : (0 : ℝ) < L' := lt_of_lt_of_le (by positivity) hL'δ
  have ha'0 : 0 ≤ a' := by linarith
  have hk0a : (k0 : ℝ) ≤ a' * L' := by rw [hk0]; exact Nat.floor_le (by positivity)
  have hk0b : a' * L' - 1 ≤ (k0 : ℝ) := by
    have := Nat.lt_floor_add_one (a' * (L' : ℝ)); rw [hk0]; linarith
  have hk0L : k0 ≤ L' := by
    have : (k0 : ℝ) ≤ L' := by
      have : a' * L' ≤ 1 * L' := mul_le_mul_of_nonneg_right (by linarith) hL'pos.le
      linarith
    exact_mod_cast this
  have hratio1 : a'' ≤ (k0 : ℝ) / L' := by
    rw [le_div_iff₀ hL'pos]
    have : 1 ≤ δ1 * L' := by rwa [div_le_iff₀ hδ1, mul_comm] at hL'δ
    rw [ha'']
    have : (a' - δ1) * L' = a' * L' - δ1 * L' := by ring
    linarith
  have hratio2 : (k0 : ℝ) / L' ≤ 2⁻¹ := by
    rw [div_le_iff₀ hL'pos]
    have : a' * L' ≤ 1 / 2 * L' := mul_le_mul_of_nonneg_right ha'2 hL'pos.le
    linarith
  have hb0 : 0 ≤ binEntropy a'' := binEntropy_nonneg ha''0.le (by linarith)
  have hHmono : binEntropy a'' ≤ binEntropy ((k0 : ℝ) / L') :=
    binEntropy_strictMonoOn.monotoneOn ⟨ha''0.le, by linarith⟩ ⟨by positivity, hratio2⟩ hratio1
  refine le_trans ?_ (choose_ge L' k0 hk0L)
  have h1 : exp (((1 - ϑ) * LR - 4) * binEntropy a'') ≤ exp (L' * binEntropy ((k0 : ℝ) / L')) := by
    apply exp_le_exp.2
    calc ((1 - ϑ) * LR - 4) * binEntropy a'' ≤ L' * binEntropy a'' :=
          mul_le_mul_of_nonneg_right hL'1 hb0
      _ ≤ L' * binEntropy ((k0 : ℝ) / L') := mul_le_mul_of_nonneg_left hHmono hL'pos.le
  calc exp (((1 - ϑ) * LR - 4) * binEntropy a'') / LR
      ≤ exp (L' * binEntropy ((k0 : ℝ) / L')) / LR := by
        apply div_le_div_of_nonneg_right h1 (by linarith)
    _ ≤ exp (L' * binEntropy ((k0 : ℝ) / L')) / (L' + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL'2

/-- the poor windows: `P ≤ 32 C' L^k 2^{(1-2ϑ)L}` -/
lemma poor_bound (P k l L : ℕ) (C' ϑ : ℝ) (hC' : 0 ≤ C') (hL : 1 ≤ L)
    (hl1 : ϑ * L - 1 ≤ l)
    (hP : (P : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
      C' * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k) :
    (P : ℝ) ≤ 32 * C' * (L : ℝ) ^ k * exp ((1 - 2 * ϑ) * L * log 2) := by
  have hlog2 := log_pos one_lt_two
  have hlog21 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hyR : (2 : ℝ) ^ l = exp (l * log 2) := two_pow_eq_exp l
  have h2L : (2 : ℝ) ^ L = exp (L * log 2) := two_pow_eq_exp L
  have hpos : 0 < (2 : ℝ) ^ l / 2 := by positivity
  have h3 : (P : ℝ) * (((2 : ℝ) ^ l) ^ 2 / 16) ≤ C' * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k := by
    have e1 : (P : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 =
        ((2 : ℝ) ^ l / 2) * ((P : ℝ) * (((2 : ℝ) ^ l) ^ 2 / 16)) := by ring
    have e2 : C' * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k =
        ((2 : ℝ) ^ l / 2) * (C' * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k) := by ring
    rw [e1, e2] at hP
    exact le_of_mul_le_mul_left hP hpos
  have hy2l : exp ((2 * ϑ * L - 2) * log 2) ≤ ((2 : ℝ) ^ l) ^ 2 := by
    rw [hyR, ← exp_nat_mul]; push_cast
    apply exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hl1 hlog2.le
    nlinarith
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogk : ((L : ℝ) * log 2) ^ k ≤ (L : ℝ) ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    have : (L : ℝ) * log 2 ≤ L * 1 := mul_le_mul_of_nonneg_left hlog21 (by positivity)
    linarith
  have hpos2 : 0 < exp ((2 * ϑ * L - 2) * log 2) / 16 := by positivity
  have h4 : (P : ℝ) * (exp ((2 * ϑ * L - 2) * log 2) / 16) ≤
      C' * (exp (L * log 2) / 2) * (L : ℝ) ^ k := by
    calc (P : ℝ) * (exp ((2 * ϑ * L - 2) * log 2) / 16) ≤ (P : ℝ) * (((2 : ℝ) ^ l) ^ 2 / 16) := by
          gcongr
      _ ≤ C' * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k := h3
      _ ≤ C' * (exp (L * log 2) / 2) * (L : ℝ) ^ k := by rw [h2L]; gcongr
  rw [← le_div_iff₀ hpos2] at h4
  refine h4.trans (le_of_eq ?_)
  have e3 : exp (L * log 2) = exp ((1 - 2 * ϑ) * L * log 2) * exp ((2 * ϑ * L - 2) * log 2) *
      exp (2 * log 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e4 : exp (2 * log 2) = 4 := by
    rw [show 2 * log 2 = log 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num,
      exp_log (by norm_num)]
  rw [e3, e4]
  field_simp; ring

lemma final_exp (ϑ Ha κ ε b LR t lg A : ℝ) (ht : t = ϑ + (1 - ϑ) * Ha - ε) (hlg : 0 < lg)
    (hLR : 0 < LR) (h1ϑ : 0 < 1 - ϑ) (hε : 0 < ε) (hb : (Ha - κ) * lg ≤ b)
    (hκ : (1 - ϑ) * κ ≤ ε / 4)
    (hE8 : A + 4 * b + lg + |t| * lg + 2 * log LR < ε / 2 * lg * LR)
    (hA : log 32 + log lg ≤ A) :
    (|t| + t * LR) * lg + (log 32 + 2 * log LR + log lg) ≤ ((1 - ϑ) * LR - 4) * b + (ϑ * LR - 1) * lg := by
  have h1 : (1 - ϑ) * LR * ((Ha - κ) * lg) ≤ (1 - ϑ) * LR * b :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : (1 - ϑ) * κ * (LR * lg) ≤ ε / 4 * (LR * lg) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  have h5 : 0 ≤ ε / 4 * LR * lg := by positivity
  have e : ((1 - ϑ) * LR - 4) * b + (ϑ * LR - 1) * lg - ((|t| + t * LR) * lg +
      (log 32 + 2 * log LR + log lg)) =
      ((1 - ϑ) * LR * b - (1 - ϑ) * LR * ((Ha - κ) * lg)) +
      (ε / 4 * (LR * lg) - (1 - ϑ) * κ * (LR * lg)) +
      (ε / 2 * lg * LR - (A + 4 * b + lg + |t| * lg + 2 * log LR)) +
      (A - (log 32 + log lg)) + ε / 4 * LR * lg := by
    rw [ht]; ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **Theorem 6.9**, from the mean value for `X^θ ≤ h ≤ X`: for `ϑ ∈ (θ, 1/2]`, `λ` with
`a = (λ - ϑ/2)/(1 - ϑ) ∈ (0, 1/2]` and `(1 - ϑ) H₂(a) > 1 - 2ϑ`, and `ε > 0`, for large `X`
`#{p < X prime : wt p ≤ λ log₂ X} ≥ X^{ϑ + (1-ϑ) H₂(a) - ε}`. -/
theorem many_primes_few_ones (k : ℕ) (th : ℝ) (hth0 : 0 ≤ th) (hS : SelbergMeanValueR k th)
    (lam ϑ : ℝ) (hϑ : th < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        (((range ⌊X⌋₊).filter (fun p => p.Prime ∧ (wt p : ℝ) ≤ lam * logb 2 X)).card : ℝ) := by
  obtain ⟨C, X₀, hC⟩ := hS
  set a := (lam - ϑ / 2) / (1 - ϑ) with hadef
  have hϑ0 : 0 < ϑ := by linarith
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hlam : lam = a * (1 - ϑ) + ϑ / 2 := by rw [hadef]; field_simp; ring
  have hlog2 := log_pos one_lt_two
  have hlog21 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  set e := ϑ + (1 - ϑ) * H2 a with he
  set t := e - ε with ht
  set D0 := (1 - ϑ) * H2 a - (1 - 2 * ϑ) with hD0
  have hD0p : 0 < D0 := by rw [hD0]; linarith
  set κ := min ε D0 / (4 * (1 - ϑ)) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (lt_min hε hD0p) (by positivity)
  have hκ1 : (1 - ϑ) * κ ≤ ε / 4 := by
    rw [hκ]; field_simp
    have := min_le_left ε D0; linarith
  have hκ2 : (1 - ϑ) * κ ≤ D0 / 4 := by
    rw [hκ]; field_simp
    have := min_le_right ε D0; linarith
  -- continuity of `H₂` at `a`
  have hcont : Continuous H2 := Real.binEntropy_continuous.div_const _
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.continuousAt (x := a)).eventually (lt_mem_nhds (show H2 a - κ < H2 a by linarith)))
  set δ1 := min (δ / 3) (a / 3) with hδ1
  have hδ10 : 0 < δ1 := lt_min (by positivity) (by positivity)
  have hδ1a : δ1 ≤ a / 3 := min_le_right _ _
  have hδ1d : δ1 ≤ δ / 3 := min_le_left _ _
  set a' := a - δ1 with ha'
  set a'' := a - 2 * δ1 with ha''
  have ha''0 : 0 < a'' := by rw [ha'']; linarith
  have hHa'' : H2 a - κ < H2 a'' := hball (by
    rw [Real.dist_eq, ha'', abs_lt]; constructor <;> linarith)
  set b := binEntropy a'' with hb
  have hb_ge : (H2 a - κ) * log 2 ≤ b := by
    have : H2 a'' * log 2 = b := by rw [H2, hb]; field_simp
    nlinarith
  have hb0 : 0 ≤ b := binEntropy_nonneg ha''0.le (by linarith)
  set η := min (1 / 4) (δ1 * (1 - ϑ) / (2 * ϑ)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hηϑ : η * ϑ ≤ δ1 * (1 - ϑ) / 2 := by
    have : η ≤ δ1 * (1 - ϑ) / (2 * ϑ) := min_le_right _ _
    calc η * ϑ ≤ δ1 * (1 - ϑ) / (2 * ϑ) * ϑ := mul_le_mul_of_nonneg_right this hϑ0.le
      _ = δ1 * (1 - ϑ) / 2 := by field_simp
  set α := 1 / 2 + η with hαdef
  have hα1 : 1 / 2 < α := by linarith
  have hα2 : α < 1 := by have : η ≤ 1 / 4 := min_le_left _ _; linarith
  set γ := log 2 - binEntropy α with hγdef
  have hγ : 0 < γ := by
    have : binEntropy α < log 2 := binEntropy_lt_log_two.2 (by
      intro h; rw [h] at hα1; norm_num at hα1)
    linarith
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hgap : 3 * D0 / 4 * log 2 ≤ (1 - ϑ) * b - (1 - 2 * ϑ) * log 2 := by
    have := mul_le_mul_of_nonneg_left hb_ge h1ϑ.le
    have e1 : (1 - ϑ) * ((H2 a - κ) * log 2) = ((1 - 2 * ϑ) + D0 - (1 - ϑ) * κ) * log 2 := by
      rw [hD0]; ring
    nlinarith
  -- eventual inequalities in `L`
  have E1 : ∀ᶠ L : ℝ in atTop, 2 ≤ ϑ * L := by
    filter_upwards [eventually_log_lt ϑ 2 0 hϑ0] with L hL; linarith
  have E2 : ∀ᶠ L : ℝ in atTop, 8 + 1 / δ1 ≤ (1 - ϑ) * L := by
    filter_upwards [eventually_log_lt (1 - ϑ) (8 + 1 / δ1) 0 h1ϑ] with L hL; linarith
  have E3 : ∀ᶠ L : ℝ in atTop, 3 ≤ (ϑ - th) * L := by
    filter_upwards [eventually_log_lt (ϑ - th) 3 0 (by linarith)] with L hL; linarith
  have E4 : ∀ᶠ L : ℝ in atTop, 32 * L * log 2 ≤ exp (γ * (ϑ * L - 1)) := by
    filter_upwards [eventually_log_lt (γ * ϑ) (log (32 * log 2) + γ) 1 (by positivity),
      eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    rw [show 32 * L * log 2 = (32 * log 2) * L by ring, log_mul (by positivity) (by positivity)]
    have e2 : γ * (ϑ * L - 1) = γ * ϑ * L - γ := by ring
    rw [e2]; linarith
  have E5 : ∀ᶠ L : ℝ in atTop, 16 * L ^ 2 * log 2 ≤ exp (log 2 / 2 * (ϑ * L - 1)) := by
    filter_upwards [eventually_log_lt (log 2 / 2 * ϑ) (log (16 * log 2) + log 2 / 2) 2
      (by positivity), eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    rw [show 16 * L ^ 2 * log 2 = (16 * log 2) * L ^ 2 by ring,
      log_mul (by positivity) (by positivity), log_pow]
    have e2 : log 2 / 2 * (ϑ * L - 1) = log 2 / 2 * ϑ * L - log 2 / 2 := by ring
    rw [e2]; push_cast; linarith
  have E6 : ∀ᶠ L : ℝ in atTop,
      64 * C' * L ^ (k + 1) * exp ((1 - 2 * ϑ) * L * log 2) ≤ exp (((1 - ϑ) * L - 4) * b) := by
    filter_upwards [eventually_log_lt (3 * D0 / 4 * log 2) (log (64 * C') + 4 * b) ((k : ℝ) + 1)
      (by positivity), eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
      log_pow]
    have : 3 * D0 / 4 * log 2 * L ≤ ((1 - ϑ) * b - (1 - 2 * ϑ) * log 2) * L :=
      mul_le_mul_of_nonneg_right hgap (by linarith)
    push_cast
    nlinarith
  have E7 : ∀ᶠ L : ℝ in atTop, 2 ≤ δ1 * (1 - ϑ) / 2 * L := by
    filter_upwards [eventually_log_lt (δ1 * (1 - ϑ) / 2) 2 0 (by positivity)] with L hL; linarith
  have E8 : ∀ᶠ L : ℝ in atTop,
      log (64 * log 2) + 4 * b + log 2 + |t| * log 2 + 2 * log L < ε / 2 * log 2 * L := by
    filter_upwards [eventually_log_lt (ε / 2 * log 2) (log (64 * log 2) + 4 * b + log 2 +
      |t| * log 2) 2 (by positivity)] with L hL; linarith
  have EL := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and (eventually_ge_atTop 1)))))))))
  have EX : ∀ᶠ L : ℕ in atTop, X₀ ≤ (2 : ℝ) ^ L / 2 := by
    have := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop
      (2 * X₀)
    filter_upwards [this] with L hL; linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (EL.and (EX.and (eventually_ge_atTop 1)))
  refine ⟨(2 : ℝ) ^ L₀, fun X hX => ?_⟩
  -- `L = ⌊log₂ X⌋`
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ (by norm_num)) hX
  have hX0 : 0 < X := by linarith
  set N := ⌊X⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  set L := Nat.log 2 N with hL
  have h2L : (2 : ℝ) ^ L ≤ X := by
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have : ((2 ^ L : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this; exact this.trans (Nat.floor_le hX0.le)
  have h2L' : X < (2 : ℝ) ^ (L + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    have h1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (N : ℝ) + 1 ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2; linarith
  have hLL0 : L₀ ≤ L := by
    have : (2 : ℝ) ^ L₀ < 2 ^ (L + 1) := lt_of_le_of_lt hX h2L'
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  obtain ⟨⟨F1, F2, F3, F4, F5, F6, F7, F8, F9⟩, FX, hL1⟩ := hL₀ L hLL0
  set LR := (L : ℝ) with hLR
  -- parameters
  set n := 2 ^ L with hndef
  set L0 := L - 1 with hL0
  have hnpow : n = 2 * 2 ^ L0 := by rw [hndef, ← pow_succ']; congr 1; omega
  set l := ⌊ϑ * LR⌋₊ with hl
  set L' := ⌊(1 - ϑ) * LR⌋₊ - 3 with hL'
  set k0 := ⌊a' * L'⌋₊ with hk0
  set T := ⌊α * l⌋₊ with hT
  set R := ⌊(2 : ℝ) ^ l / (8 * LR * log 2)⌋₊ with hR
  have hl1 : ϑ * LR - 1 ≤ l := by have := Nat.lt_floor_add_one (ϑ * LR); linarith
  have hl2 : (l : ℝ) ≤ ϑ * LR := Nat.floor_le (by positivity)
  have hlge1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hfl3 : 3 ≤ ⌊(1 - ϑ) * LR⌋₊ := by
    have : (3 : ℝ) ≤ ⌊(1 - ϑ) * LR⌋₊ := by
      have := Nat.lt_floor_add_one ((1 - ϑ) * LR)
      have : 0 < 1 / δ1 := by positivity
      linarith
    exact_mod_cast this
  have hL'R : (L' : ℝ) = ⌊(1 - ϑ) * LR⌋₊ - 3 := by rw [hL', Nat.cast_sub hfl3]; norm_num
  have hL'1 : (1 - ϑ) * LR - 4 ≤ L' := by
    have := Nat.lt_floor_add_one ((1 - ϑ) * LR); rw [hL'R]; linarith
  have hL'2 : (L' : ℝ) ≤ (1 - ϑ) * LR - 3 := by
    have := Nat.floor_le (show 0 ≤ (1 - ϑ) * LR by positivity); rw [hL'R]; linarith
  have hL'δ : 1 / δ1 ≤ L' := by linarith
  have hL'pos : (0 : ℝ) < L' := lt_of_lt_of_le (by positivity) hL'δ
  have hfit : 2 ^ l * 2 ^ L' * 8 ≤ n := by
    have hle : l + L' + 3 ≤ L := by
      have : (l : ℝ) + L' + 3 ≤ L := by linarith
      exact_mod_cast this
    rw [hndef, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hle
  have hnR : (n : ℝ) = (2 : ℝ) ^ L := by rw [hndef]; push_cast; rfl
  have hX' : (n : ℝ) / 2 = (2 : ℝ) ^ L / 2 := by rw [hnR]
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hlge1
    simpa using this
  have hyR : (2 : ℝ) ^ l = exp (l * log 2) := two_pow_eq_exp l
  -- the mean value at `X' = n/2`
  have hthh : ((n : ℝ) / 2) ^ th ≤ (2 : ℝ) ^ l / 2 := by
    rw [hX', ← Real.rpow_natCast, show (2 : ℝ) ^ (L : ℝ) / 2 = (2 : ℝ) ^ ((L : ℝ) - 1) by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one], ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) ^ (((L : ℝ) - 1) * th) ≤ (2 : ℝ) ^ ((l : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at this
    exact this
  have hhX : (2 : ℝ) ^ l / 2 ≤ (n : ℝ) / 2 := by
    rw [hnR]
    have : (2 : ℝ) ^ l ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by
      have : (l : ℝ) ≤ L := by nlinarith
      exact_mod_cast this)
    linarith
  have hsel := hC ((n : ℝ) / 2) ((2 : ℝ) ^ l / 2) (by rw [hX']; exact FX) hthh (by linarith) hhX
  -- `log n = L log 2`
  have hlogn : log (n : ℝ) = LR * log 2 := by rw [hnR, Real.log_pow]
  have hlogN : (Nat.log 2 n : ℝ) = LR := by rw [hndef, Nat.log_pow (by norm_num)]
  -- the tail with threshold `R`
  have hRle : (R : ℝ) * (LR * log 2) ≤ (2 : ℝ) ^ l / 8 := by
    have h := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ l / (8 * LR * log 2) by positivity)
    rw [← hR] at h
    calc (R : ℝ) * (LR * log 2) ≤ (2 : ℝ) ^ l / (8 * LR * log 2) * (LR * log 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (2 : ℝ) ^ l / 8 := by field_simp
  have hpp : (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1) * log n ≤ (2 : ℝ) ^ l / 8 := by
    have hsq : (Nat.sqrt (2 ^ l) : ℝ) ≤ exp (l * log 2 / 2) := by
      have := Real.nat_sqrt_le_real_sqrt (a := 2 ^ l)
      push_cast at this
      rwa [hyR, ← Real.exp_half] at this
    have hone : (1 : ℝ) ≤ exp (l * log 2 / 2) := one_le_exp (by positivity)
    have h5 : 16 * LR ^ 2 * log 2 ≤ exp (l * log 2 / 2) := by
      refine F5.trans (exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ log 2 / 2 by positivity)
      linarith
    have hE : exp (l * log 2) = exp (l * log 2 / 2) * exp (l * log 2 / 2) := by
      rw [← exp_add]; ring_nf
    rw [hlogN, hlogn, hyR]
    calc LR * ((Nat.sqrt (2 ^ l) : ℝ) + 1) * (LR * log 2)
        ≤ LR * (2 * exp (l * log 2 / 2)) * (LR * log 2) := by gcongr; linarith
      _ = (16 * LR ^ 2 * log 2) * exp (l * log 2 / 2) / 8 := by ring
      _ ≤ exp (l * log 2 / 2) * exp (l * log 2 / 2) / 8 := by gcongr
      _ = exp (l * log 2) / 8 := by rw [hE]
  have htail : ((R : ℝ) + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log n ≤ (2 : ℝ) ^ l / 4 := by
    rw [add_mul, hlogn]; rw [hlogn] at hpp; linarith
  obtain ⟨P, hP, hcnt⟩ := core_count C k n l L' k0 T R L0 hnpow hlge1 hfit hsel htail
  set RT := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hRT
  -- good residues per rich window
  obtain ⟨hRT_R, hgood⟩ := heavy_bound l T α γ LR hα1 hα2 hT hγdef F9
    (F4.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hl1 hγ.le)))
  rw [← hR] at hRT_R hgood
  -- the number of windows
  have hch := choose_bound L' k0 a' a'' δ1 ϑ LR hδ10 (by rw [ha'', ha']; ring) ha''0
    (by rw [ha']; linarith) hk0 hL'δ hL'1 (by linarith)
  rw [← hb] at hch
  -- the poor windows
  have hP' : (P : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
      C' * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ L / 2) * ((L : ℝ) * log 2) ^ k := by
    refine hP.trans ?_
    have h2L2 : (2 : ℝ) ≤ 2 ^ L := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL1
      simpa using this
    have hlogX : log ((2 : ℝ) ^ L / 2) ≤ (L : ℝ) * log 2 := by
      rw [← Real.log_pow]; exact log_le_log (by positivity) (by linarith)
    have hlogX0 : 0 ≤ log ((2 : ℝ) ^ L / 2) := log_nonneg (by linarith)
    have h1 : log ((2 : ℝ) ^ L / 2) ^ k ≤ ((L : ℝ) * log 2) ^ k := pow_le_pow_left₀ hlogX0 hlogX k
    have h2 : C ≤ C' := le_max_left _ _
    have h3 : 0 ≤ log ((2 : ℝ) ^ L / 2) ^ k := pow_nonneg hlogX0 k
    rw [hX']
    calc C * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ L / 2) * log ((2 : ℝ) ^ L / 2) ^ k
        ≤ C' * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ L / 2) * log ((2 : ℝ) ^ L / 2) ^ k := by gcongr
      _ ≤ _ := by gcongr
  have hPle := poor_bound P k l L C' ϑ (by linarith) hL1 hl1 hP'
  have hLRpos : (0 : ℝ) < LR := by linarith
  have hPhalf : (P : ℝ) ≤ (L'.choose k0 : ℝ) / 2 := by
    have h6 : 32 * C' * LR ^ k * exp ((1 - 2 * ϑ) * LR * log 2) ≤
        exp (((1 - ϑ) * LR - 4) * b) / LR / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have e : 32 * C' * LR ^ k * exp ((1 - 2 * ϑ) * LR * log 2) * (LR * 2) =
          64 * C' * LR ^ (k + 1) * exp ((1 - 2 * ϑ) * LR * log 2) := by ring
      rw [e]; exact F6
    linarith
  have hPc : P ≤ L'.choose k0 := by
    have : (P : ℝ) ≤ L'.choose k0 := by
      have : (0 : ℝ) ≤ L'.choose k0 := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  -- the weight bound
  have hlam0 : 0 ≤ lam := by rw [hlam]; have := ha0.le; positivity
  have hLX : LR ≤ logb 2 X := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hX0, Real.rpow_natCast]; exact h2L
  have hwt : ((k0 + T + 2 : ℕ) : ℝ) ≤ lam * logb 2 X := by
    push_cast
    have hk0a : (k0 : ℝ) ≤ a' * L' := Nat.floor_le (by
      have : 0 ≤ a' := by rw [ha']; linarith
      positivity)
    have hTa : (T : ℝ) ≤ α * l := Nat.floor_le (by positivity)
    have ha'0 : 0 ≤ a' := by rw [ha']; linarith
    have h1 : a' * L' ≤ a' * ((1 - ϑ) * LR) := mul_le_mul_of_nonneg_left (by linarith) ha'0
    have h2 : α * l ≤ α * (ϑ * LR) := mul_le_mul_of_nonneg_left hl2 (by linarith)
    have h3 : lam * LR ≤ lam * logb 2 X := mul_le_mul_of_nonneg_left hLX hlam0
    have e : a' * ((1 - ϑ) * LR) + α * (ϑ * LR) =
        lam * LR - δ1 * (1 - ϑ) * LR + η * ϑ * LR := by
      rw [hlam, ha', hαdef]; ring
    have h4 : η * ϑ * LR ≤ δ1 * (1 - ϑ) / 2 * LR := mul_le_mul_of_nonneg_right hηϑ hLRpos.le
    have e2 : δ1 * (1 - ϑ) * LR = 2 * (δ1 * (1 - ϑ) / 2 * LR) := by ring
    linarith
  -- the good primes lie in the final set
  have h2LN : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsub : (range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧ wt p ≤ k0 + T + 2) ⊆
      (range N).filter (fun p => p.Prime ∧ (wt p : ℝ) ≤ lam * logb 2 X) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    have hL0' : L0 + 1 = L := by omega
    rw [hL0'] at hp
    refine ⟨by omega, hp.2.1, ?_⟩
    have : (wt p : ℝ) ≤ ((k0 + T + 2 : ℕ) : ℝ) := by exact_mod_cast hp.2.2.2
    linarith
  have hcard := (Nat.mul_le_mul_left _ (le_refl _)).trans (hcnt.trans (Finset.card_le_card hsub))
  have hcardR : ((L'.choose k0 - P : ℕ) : ℝ) * ((R + 1 - RT : ℕ) : ℝ) ≤
      (((range N).filter (fun p => p.Prime ∧ (wt p : ℝ) ≤ lam * logb 2 X)).card : ℝ) := by
    exact_mod_cast hcard
  -- the final estimate
  have hX'' := rpow_le_of_log2 X t L h2L h2L'
  refine hX''.trans (le_trans ?_ hcardR)
  have hc1 : (L'.choose k0 : ℝ) / 2 ≤ ((L'.choose k0 - P : ℕ) : ℝ) := by
    rw [Nat.cast_sub hPc]; linarith
  have hc2 : exp (((1 - ϑ) * LR - 4) * b) / LR / 2 ≤ (L'.choose k0 : ℝ) / 2 := by linarith
  have hy : exp ((ϑ * LR - 1) * log 2) ≤ (2 : ℝ) ^ l := by
    rw [hyR]; apply exp_le_exp.2; exact mul_le_mul_of_nonneg_right hl1 hlog2.le
  have hc3 : exp ((ϑ * LR - 1) * log 2) / (16 * LR * log 2) ≤ ((R + 1 - RT : ℕ) : ℝ) :=
    le_trans (by gcongr) hgood
  have hmain : exp ((|t| + t * L) * log 2) ≤
      exp (((1 - ϑ) * LR - 4) * b) / LR / 2 * (exp ((ϑ * LR - 1) * log 2) / (16 * LR * log 2)) := by
    have e : exp (((1 - ϑ) * LR - 4) * b) / LR / 2 * (exp ((ϑ * LR - 1) * log 2) / (16 * LR * log 2)) =
        exp (((1 - ϑ) * LR - 4) * b + (ϑ * LR - 1) * log 2) / (32 * LR ^ 2 * log 2) := by
      rw [exp_add]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    apply le_trans _ (le_of_eq (exp_log (show (0 : ℝ) < exp (((1 - ϑ) * LR - 4) * b +
      (ϑ * LR - 1) * log 2) by positivity)))
    rw [log_exp]
    have hpos : 0 < exp ((|t| + t * L) * log 2) * (32 * LR ^ 2 * log 2) := by positivity
    rw [← exp_log hpos]
    apply exp_le_exp.2
    rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow]
    -- the exponents
    have h32 : log 32 + log (log 2) ≤ log (64 * log 2) := by
      rw [log_mul (by norm_num) hlog2.ne']
      have : log 32 ≤ log 64 := log_le_log (by norm_num) (by norm_num)
      linarith
    have := final_exp ϑ (H2 a) κ ε b LR t (log 2) (log (64 * log 2)) (by rw [ht, he])
      hlog2 hLRpos h1ϑ hε hb_ge hκ1 F8 h32
    rw [hLR] at this ⊢
    push_cast at this ⊢
    linarith
  calc exp ((|t| + t * L) * log 2)
      ≤ exp (((1 - ϑ) * LR - 4) * b) / LR / 2 * (exp ((ϑ * LR - 1) * log 2) / (16 * LR * log 2)) :=
        hmain
    _ ≤ ((L'.choose k0 - P : ℕ) : ℝ) * ((R + 1 - RT : ℕ) : ℝ) := by
        apply mul_le_mul (hc2.trans hc1) hc3 (by positivity) (Nat.cast_nonneg _)

end

end E4
