import E4.ManyPrimes

/-!
# Theorem 6.9, few zeros

The paper (proof of Thm 6.9): "For zeros, use the same argument at `n = 2^L - 1`". Here the windows
sit at the top of `[2^{L0}, 2^{L0+1})`: `A_u = 2^{L0+1} - 2^l 2^{L'} + 2^l u`, with `u` having
exactly `k0` zeros in `L'` bits. A prime `p` in such a window has
`#zeros(p) = (zeros of u) + (zeros of its residue)` (`core_count_top`), and the rest of the proof of
`many_primes_few_ones` is unchanged (`many_primes_few_zeros`).

`nzeros p` is the number of zero binary digits of `p` (`(digits 2 p).length - wt p`).
-/

namespace E4

open Real Finset Chebyshev Filter

noncomputable section

/-- the number of zero binary digits of `p` -/
def nzeros (p : ℕ) : ℕ := (Nat.digits 2 p).length - wt p

lemma nzeros_eq (L0 p : ℕ) (h1 : 2 ^ L0 ≤ p) (h2 : p < 2 ^ (L0 + 1)) :
    nzeros p = wt (2 ^ (L0 + 1) - 1 - p) := by
  unfold nzeros
  have hp0 : p ≠ 0 := by have := Nat.one_le_two_pow (n := L0); omega
  rw [Nat.length_digits 2 p (by norm_num) hp0, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]
  have := wt_compl (L0 + 1) p h2
  omega

/-- `#{s < 2^L : s has exactly k zeros in L bits} = C(L, k)` -/
lemma card_zeros_eq (L k : ℕ) :
    ((range (2 ^ L)).filter (fun s => wt (2 ^ L - 1 - s) = k)).card = L.choose k := by
  rw [← card_wt_eq L k]
  apply Finset.card_nbij' (fun s => 2 ^ L - 1 - s) (fun s => 2 ^ L - 1 - s)
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range] at hs ⊢
    exact ⟨by have := Nat.one_le_two_pow (n := L); omega, hs.2⟩
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range] at hs ⊢
    refine ⟨by have := Nat.one_le_two_pow (n := L); omega, ?_⟩
    rw [show 2 ^ L - 1 - (2 ^ L - 1 - s) = s by omega]; exact hs.2
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range] at hs
    simp only; omega
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range] at hs
    simp only; omega

/-- the counting form of the block argument, windows at the top -/
theorem core_count_top (C : ℝ) (k n l L' k0 T R L0 : ℕ) (hn : n = 2 * 2 ^ L0) (hl : 1 ≤ l)
    (hfit : 2 ^ l * 2 ^ L' * 8 ≤ n)
    (hsel : ∫ x in ((n : ℝ) / 2)..2 * ((n : ℝ) / 2),
        (ψ (x + (2 : ℝ) ^ l / 2) - ψ x - (2 : ℝ) ^ l / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k)
    (htail : ((R : ℝ) + (Nat.log 2 n : ℝ) * (Nat.sqrt (2 ^ l) + 1)) * log n ≤ (2 : ℝ) ^ l / 4) :
    ∃ P : ℕ, (P : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 ≤
        C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ k ∧
      (L'.choose k0 - P) * (R + 1 - ((range (2 ^ l)).filter (fun r => T < wt r)).card) ≤
        ((range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧
          wt (2 ^ (L0 + 1) - 1 - p) ≤ k0 + T)).card := by
  set y : ℕ := 2 ^ l with hy
  set M := 2 ^ L0 with hM
  have hyl : 2 ^ l = y := rfl
  have hy2 : 2 ≤ y := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    simpa using this
  have hyR : ((y : ℕ) : ℝ) = (2 : ℝ) ^ l := by simp [hy]
  have hnM : (n : ℝ) / 2 = M := by rw [hn]; push_cast; ring
  set S' := (range (2 ^ L')).filter (fun s => wt (2 ^ L' - 1 - s) = k0) with hS'
  have hcardS : S'.card = L'.choose k0 := card_zeros_eq L' k0
  set off := M - y * 2 ^ L' with hoff
  have hyM : y * 2 ^ L' * 4 ≤ M := by rw [hn] at hfit; omega
  have hoffe : off + y * 2 ^ L' = M := by omega
  set RT := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hRT
  have hfit' : ∀ u ∈ S', y * (u + 1) ≤ y * 2 ^ L' := by
    intro u hu
    simp only [hS', mem_filter, mem_range] at hu
    exact Nat.mul_le_mul_left _ hu.1
  set A : ℕ → ℕ := fun u => M + off + y * u with hA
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
      have hA1 : M ≤ A u := by simp only [hA]; omega
      have hA2 : A u + y ≤ 2 * M := by
        have e : y * (u + 1) = y * u + y := by ring
        simp only [hA]; omega
      have hA1' : (M : ℝ) ≤ ((A u : ℕ) : ℝ) := by exact_mod_cast hA1
      have hA2' : ((A u : ℕ) : ℝ) + ((y : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hA2
      rw [hyR] at hA2'
      simp only [Set.mem_Icc] at hx ⊢
      rw [hnM]
      have hhy : h ≤ (2 : ℝ) ^ l := by
        rw [hh]; have : (0 : ℝ) < 2 ^ l := by positivity
        linarith
      constructor <;> linarith [hx.1, hx.2]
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
        simp only [hA]; rw [hn]; omega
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
    -- `A u + y` is even, so not prime
    have hL0 : L0 ≠ 0 := by
      intro h0; rw [h0] at hM
      have : 2 ≤ y * 2 ^ L' := le_trans hy2 (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    have hMe : M % 2 = 0 := by
      rw [hM]; obtain ⟨t, ht⟩ : ∃ t, L0 = t + 1 := ⟨L0 - 1, by omega⟩
      rw [ht, pow_succ]; simp
    have hye : y % 2 = 0 := by
      rw [hy]; obtain ⟨t, ht⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
      rw [ht, pow_succ]; simp
    have hy2L : (y * 2 ^ L') % 2 = 0 := by rw [Nat.mul_mod, hye]; simp
    have hnp : ∀ u, ¬ (A u + y).Prime := by
      intro u hp
      have hyu2 : (y * u) % 2 = 0 := by rw [Nat.mul_mod, hye]; simp
      have h2 : 2 ∣ A u + y := by
        apply Nat.dvd_of_mod_eq_zero; simp only [hA]; omega
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2)
      have : 8 ≤ M := by
        have : 2 ≤ y * 2 ^ L' := le_trans hy2 (Nat.le_mul_of_pos_right _ (by positivity))
        omega
      simp only [hA] at *; omega
    set G : ℕ → Finset ℕ := fun u => (W u).filter (fun p => wt (A u + y - 1 - p) ≤ T) with hG
    -- each rich window has at least `R + 1 - RT` good primes
    have hGu : ∀ u ∈ Rich, R + 1 - RT ≤ (G u).card := by
      intro u hu
      have hR := (mem_filter.1 hu).2
      have hheavy : ((W u).filter (fun p => ¬ wt (A u + y - 1 - p) ≤ T)).card ≤ RT := by
        apply Finset.card_le_card_of_injOn (fun p => A u + y - 1 - p)
        · intro p hp
          simp only [hW, coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ioc] at hp
          have hne : p ≠ A u + y := fun h => hnp u (h ▸ hp.1.2)
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
          refine ⟨?_, by omega⟩
          rw [hyl]; omega
        · intro p1 hp1 p2 hp2 heq
          simp only [hW, coe_filter, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ioc] at hp1 hp2
          have hne1 : p1 ≠ A u + y := fun h => hnp u (h ▸ hp1.1.2)
          have hne2 : p2 ≠ A u + y := fun h => hnp u (h ▸ hp2.1.2)
          simp only at heq
          omega
      have := Finset.card_filter_add_card_filter_not (s := W u)
        (p := fun p => wt (A u + y - 1 - p) ≤ T)
      have hGeq : G u = (W u).filter (fun p => wt (A u + y - 1 - p) ≤ T) := rfl
      rw [← hGeq] at this
      omega
    -- the good primes of distinct windows are distinct and good overall
    have hGsub : Rich.biUnion G ⊆
        (range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧
          wt (2 ^ (L0 + 1) - 1 - p) ≤ k0 + T) := by
      intro p hp
      simp only [mem_biUnion] at hp
      obtain ⟨u, hu, hpu⟩ := hp
      have hu' := mem_filter.1 hu
      have hwu : wt (2 ^ L' - 1 - u) = k0 := by simp only [hS', mem_filter] at hu'; exact hu'.1.2
      have hul : u < 2 ^ L' := by simp only [hS', mem_filter, mem_range] at hu'; exact hu'.1.1
      have hf := hfit' u hu'.1
      simp only [hG, hW, mem_filter, mem_Ioc] at hpu
      have hne : p ≠ A u + y := fun h => hnp u (h ▸ hpu.1.2)
      have hAu : A u = M + off + y * u := rfl
      have hmul : y * (2 ^ L' - 1 - u) + y * (u + 1) = y * 2 ^ L' := by
        rw [← mul_add]; congr 1; omega
      have e1 : y * (u + 1) = y * u + y := by ring
      have hA2 : A u + y ≤ 2 * M := by rw [hAu]; omega
      have h2M : 2 ^ (L0 + 1) = 2 * M := by rw [pow_succ, hM]; ring
      simp only [mem_filter, mem_range]
      refine ⟨by rw [h2M]; omega, hpu.1.2, by rw [← hM]; omega, ?_⟩
      set r := A u + y - 1 - p with hr
      have hr_lt : r < 2 ^ l := by rw [hyl]; omega
      have e2 : 2 ^ (L0 + 1) - 1 - p = 2 ^ l * (2 ^ L' - 1 - u) + r := by
        rw [h2M, hyl]; rw [hAu] at hr hne hpu; omega
      rw [e2, wt_two_pow_mul_add l _ _ hr_lt, hwu]
      have := hpu.2
      omega
    have hdisj : (Rich : Set ℕ).PairwiseDisjoint G := by
      intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpu hpv
      simp only [hG, hW, mem_filter, mem_Ioc] at hpu hpv
      have hAu : A u = M + off + y * u := rfl
      have hAv : A v = M + off + y * v := rfl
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

set_option maxHeartbeats 4000000 in
/-- **Theorem 6.9, few zeros**: under the same hypotheses as `many_primes_few_ones`,
`#{p < X : p has at most λ log₂ X zero binary digits} ≥ X^{ϑ + (1-ϑ) H₂(a) - ε}`. -/
theorem many_primes_few_zeros (k : ℕ) (th : ℝ) (hth0 : 0 ≤ th) (hS : SelbergMeanValueR k th)
    (lam ϑ : ℝ) (hϑ : th < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        (((range ⌊X⌋₊).filter (fun p => p.Prime ∧ (nzeros p : ℝ) ≤ lam * logb 2 X)).card : ℝ) := by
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
  obtain ⟨P, hP, hcnt⟩ := core_count_top C k n l L' k0 T R L0 hnpow hlge1 hfit hsel htail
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
  have hsub : (range (2 ^ (L0 + 1))).filter (fun p => p.Prime ∧ 2 ^ L0 ≤ p ∧
      wt (2 ^ (L0 + 1) - 1 - p) ≤ k0 + T) ⊆
      (range N).filter (fun p => p.Prime ∧ (nzeros p : ℝ) ≤ lam * logb 2 X) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    have hnz := nzeros_eq L0 p hp.2.2.1 hp.1
    have hL0' : L0 + 1 = L := by omega
    rw [hL0'] at hp
    refine ⟨by omega, hp.2.1, ?_⟩
    have : (nzeros p : ℝ) ≤ ((k0 + T + 2 : ℕ) : ℝ) := by
      have : nzeros p ≤ k0 + T + 2 := by rw [hnz]; rw [hL0']; omega
      exact_mod_cast this
    linarith
  have hcard := (Nat.mul_le_mul_left _ (le_refl _)).trans (hcnt.trans (Finset.card_le_card hsub))
  have hcardR : ((L'.choose k0 - P : ℕ) : ℝ) * ((R + 1 - RT : ℕ) : ℝ) ≤
      (((range N).filter (fun p => p.Prime ∧ (nzeros p : ℝ) ≤ lam * logb 2 X)).card : ℝ) := by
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
