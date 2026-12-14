import E5.Model
import E5.Cert

/-!
# The certificate with moving base points, and sums over separated points

* `cert_sound_var`: if `certOK` accepts, then for every `q ∈ [1−q₁, q₁]`, every `b` and every family of
  base points `u : ℕ → [0,1)`, `Σ_{k<2^b} Π_{i=1}^{b} |g_q((k+u_k)/2^i)|^p ≤ n·(hHi/hLo)·λ^b`.
* `sum_separated`: for any finite set `P ⊂ [0,1)` whose points are pairwise `≥ 2^{−b}` apart,
  `Σ_{x∈P} Π_{j<b} |g_q(2^j x)| ≤ n (hHi/hLo) λ^b` (`p = 1`). This replaces Gallagher's lemma and
  Bernstein's inequality in Step 3.
-/

namespace E5

open Real Finset

/-- the generalized transfer sum with base points depending on `k` -/
noncomputable def Bvar (q p : ℝ) (b : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ b), ∏ i ∈ range b, ‖g q ((k + u k) / 2 ^ (i + 1))‖ ^ p

lemma Bvar_nonneg (q p : ℝ) (b : ℕ) (u : ℕ → ℝ) : 0 ≤ Bvar q p b u := by
  unfold Bvar; apply sum_nonneg; intro k _; apply prod_nonneg; intro i _
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- recursion for `Bvar` -/
theorem Bvar_succ (q p : ℝ) (b : ℕ) (u : ℕ → ℝ) :
    Bvar q p (b + 1) u =
      ∑ k ∈ range (2 ^ b), ‖g q (u (2 * k) / 2)‖ ^ p *
        ∏ i ∈ range b, ‖g q ((k + u (2 * k) / 2) / 2 ^ (i + 1))‖ ^ p +
      ∑ k ∈ range (2 ^ b), ‖g q ((1 + u (2 * k + 1)) / 2)‖ ^ p *
        ∏ i ∈ range b, ‖g q ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (i + 1))‖ ^ p := by
  unfold Bvar
  rw [show 2 ^ (b + 1) = 2 * 2 ^ b by ring, sum_range_two_mul]
  congr 1
  · apply sum_congr rfl; intro k _
    rw [prod_split q p b k 0 (u (2 * k)) _ (by push_cast; ring), zero_add, mul_comm]
  · apply sum_congr rfl; intro k _
    rw [prod_split q p b k 1 (u (2 * k + 1)) _ (by push_cast; ring), mul_comm]

/-- **Certificate soundness with moving base points.** -/
theorem cert_sound_var (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd) (b : ℕ) (u : ℕ → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k < 1) :
    Bvar q ((P.pa : ℝ) / P.pb) b u ≤ (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD) ^ b := by
  have hc' := hc
  unfold certOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hq2⟩, hqn⟩, hpb⟩, hS⟩, hlamD⟩, hLo1⟩, hent⟩, hrow⟩ := hc
  set n := 2 ^ P.m with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set q₁ : ℝ := (P.qn : ℝ) / P.qd
  set p : ℝ := (P.pa : ℝ) / P.pb
  set lam : ℝ := (P.lamN : ℝ) / P.lamD
  have hp0 : 0 ≤ p := by positivity
  have hqd : (0 : ℝ) < P.qd := by have : 1 ≤ P.qd := by omega
                                  exact_mod_cast this
  have hq₁ : 1 / 2 ≤ q₁ := by
    simp only [q₁]; rw [le_div_iff₀ hqd]; have : (P.qd : ℝ) ≤ 2 * P.qn := by exact_mod_cast hq
    linarith
  have hLo' : (0 : ℝ) < hLo := by exact_mod_cast hLo1
  have hlam0 : 0 ≤ lam := by positivity
  have hSpos : (0 : ℝ) < P.S := by exact_mod_cast hS
  have hlamD' : (0 : ℝ) < P.lamD := by exact_mod_cast hlamD
  have entry : ∀ t : ℝ, ∀ u : ℕ, u < 2 * n → (u : ℝ) / (2 * n) ≤ t →
      t ≤ ((u : ℝ) + 1) / (2 * n) →
      ‖g q₁ t‖ ^ p ≤ (E (if u < n then u else 2 * n - 1 - u) : ℝ) / P.S := by
    intro t u hu ht0 ht1
    have ha : (if u < n then u else 2 * n - 1 - u) < n := by split_ifs <;> omega
    exact entry_bound P E _ hm ha hq hq2 hqn hpb hS (hent _ ha) t (sin_sq_interval n u hn1 hu t ht0 ht1)
  -- generalized main induction: base points all in one interval `I_i`
  have main : ∀ b : ℕ, ∀ i < n, ∀ u : ℕ → ℝ, (∀ k, (i : ℝ) / n ≤ u k ∧ u k < ((i : ℝ) + 1) / n) →
      Bvar q₁ p b u ≤ lam ^ b * (h i : ℝ) / hLo := by
    intro b
    induction b with
    | zero =>
      intro i hi u _
      simp only [Bvar, pow_zero, range_one, sum_singleton, range_zero, prod_empty, one_mul]
      rw [le_div_iff₀ hLo', one_mul]
      exact_mod_cast (hrow _ hi).1.2
    | succ b ih =>
      intro i hi u hu
      rw [Bvar_succ]
      -- the two families of new base points
      set u0 : ℕ → ℝ := fun k => u (2 * k) / 2
      set u1 : ℕ → ℝ := fun k => (1 + u (2 * k + 1)) / 2
      have hu0 : ∀ k, ((i / 2 : ℕ) : ℝ) / n ≤ u0 k ∧ u0 k < (((i / 2 : ℕ) : ℝ) + 1) / n := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k)
        simp only [u0]
        have hd : ((i / 2 : ℕ) : ℝ) * 2 ≤ i := by
          have := Nat.div_mul_le_self i 2; exact_mod_cast this
        have hd2 : (i : ℝ) + 1 ≤ ((i / 2 : ℕ) + 1 : ℝ) * 2 := by
          have : i + 1 ≤ (i / 2 + 1) * 2 := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn'] at a1; rw [lt_div_iff₀ hn'] at a2
        constructor
        · rw [div_le_iff₀ hn']; nlinarith
        · rw [lt_div_iff₀ hn']; nlinarith
      have hu1' : ∀ k, (((n + i) / 2 : ℕ) : ℝ) / n ≤ u1 k ∧ u1 k < ((((n + i) / 2 : ℕ) : ℝ) + 1) / n := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k + 1)
        simp only [u1]
        have hd : (((n + i) / 2 : ℕ) : ℝ) * 2 ≤ n + i := by
          have := Nat.div_mul_le_self (n + i) 2; exact_mod_cast this
        have hd2 : (n : ℝ) + i + 1 ≤ (((n + i) / 2 : ℕ) + 1 : ℝ) * 2 := by
          have : n + i + 1 ≤ ((n + i) / 2 + 1) * 2 := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn'] at a1; rw [lt_div_iff₀ hn'] at a2
        rw [div_le_iff₀ hn', lt_div_iff₀ hn']
        constructor <;> nlinarith
      have ih0 := ih (i / 2) (by omega) u0 hu0
      have ih1 := ih ((n + i) / 2) (by omega) u1 hu1'
      -- entries
      have e0 : ∀ k, ‖g q₁ (u (2 * k) / 2)‖ ^ p ≤ (E i : ℝ) / P.S := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k)
        have := entry (u (2 * k) / 2) i (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [div_le_iff₀ hn'] at a1; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [lt_div_iff₀ hn'] at a2; nlinarith)
        simpa [show i < n from hi] using this
      have e1 : ∀ k, ‖g q₁ ((1 + u (2 * k + 1)) / 2)‖ ^ p ≤ (E (n - 1 - i) : ℝ) / P.S := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k + 1)
        have := entry ((1 + u (2 * k + 1)) / 2) (n + i) (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [div_le_iff₀ hn'] at a1; push_cast; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [lt_div_iff₀ hn'] at a2; push_cast; nlinarith)
        have hif : ¬ (n + i < n) := by omega
        simp only [hif, if_false] at this
        rwa [show 2 * n - 1 - (n + i) = n - 1 - i by omega] at this
      have s0 : ∑ k ∈ range (2 ^ b), ‖g q₁ (u (2 * k) / 2)‖ ^ p *
          ∏ j ∈ range b, ‖g q₁ ((k + u (2 * k) / 2) / 2 ^ (j + 1))‖ ^ p ≤
          (E i : ℝ) / P.S * Bvar q₁ p b u0 := by
        unfold Bvar; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e0 k)
        apply prod_nonneg; intro j _; exact Real.rpow_nonneg (norm_nonneg _) _
      have s1 : ∑ k ∈ range (2 ^ b), ‖g q₁ ((1 + u (2 * k + 1)) / 2)‖ ^ p *
          ∏ j ∈ range b, ‖g q₁ ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (j + 1))‖ ^ p ≤
          (E (n - 1 - i) : ℝ) / P.S * Bvar q₁ p b u1 := by
        unfold Bvar; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e1 k)
        apply prod_nonneg; intro j _; exact Real.rpow_nonneg (norm_nonneg _) _
      have r := (hrow i hi).1.1
      simp only [rowOK, decide_eq_true_eq] at r
      have r' : (P.lamD : ℝ) * ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) ≤
          (P.lamN : ℝ) * P.S * h i := by exact_mod_cast r
      calc _ ≤ (E i : ℝ) / P.S * Bvar q₁ p b u0 + (E (n - 1 - i) : ℝ) / P.S * Bvar q₁ p b u1 :=
            add_le_add s0 s1
        _ ≤ (E i : ℝ) / P.S * (lam ^ b * (h (i / 2) : ℝ) / hLo) +
            (E (n - 1 - i) : ℝ) / P.S * (lam ^ b * (h ((n + i) / 2) : ℝ) / hLo) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left ih0 (by positivity)
            · exact mul_le_mul_of_nonneg_left ih1 (by positivity)
        _ = lam ^ b / (P.S * hLo) * ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) := by
            field_simp
        _ ≤ lam ^ b / (P.S * hLo) * (lam * P.S * h i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simp only [lam]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlamD']; linarith
        _ = lam ^ (b + 1) * (h i : ℝ) / hLo := by field_simp; ring
  -- arbitrary base points: split by intervals
  have hBq : Bvar q p b u ≤ Bvar q₁ p b u := by
    have hc0 : q₁ * (1 - q₁) ≤ q * (1 - q) := by nlinarith
    unfold Bvar
    apply sum_le_sum; intro k _
    apply Finset.prod_le_prod₀
    · intro i _; exact Real.rpow_nonneg (norm_nonneg _) _
    · intro i _; exact Real.rpow_le_rpow (norm_nonneg _) (norm_g_le q q₁ _ hc0) hp0
  refine hBq.trans ?_
  -- for each interval, replace the base points outside it by `i/n` (terms are nonnegative)
  set F : ℕ → ℝ → ℝ := fun k x => ∏ j ∈ range b, ‖g q₁ ((k + x) / 2 ^ (j + 1))‖ ^ p
  have hF0 : ∀ k x, 0 ≤ F k x := fun k x => prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hidx : ∀ k, ⌊u k * n⌋₊ < n ∧ (⌊u k * n⌋₊ : ℝ) / n ≤ u k ∧ u k < ((⌊u k * n⌋₊ : ℝ) + 1) / n :=
    fun k => floor_idx n hn1 (u k) (hu0 k) (hu1 k)
  have hsplit : Bvar q₁ p b u = ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), F k (u k) := by
    unfold Bvar
    rw [sum_comm' (t' := range (2 ^ b)) (s' := fun k => {⌊u k * n⌋₊})]
    · apply sum_congr rfl; intro k _; simp [F]
    · intro i k; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, hk, he⟩; exact ⟨he.symm, hk⟩
      · rintro ⟨he, hk⟩; exact ⟨he ▸ (hidx k).1, hk, he.symm⟩
  rw [hsplit]
  have hblock : ∀ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), F k (u k) ≤
      lam ^ b * (hHi : ℝ) / hLo := by
    intro i hi
    have hi' := mem_range.1 hi
    set v : ℕ → ℝ := fun k => if ⌊u k * n⌋₊ = i then u k else (i : ℝ) / n
    have hv : ∀ k, (i : ℝ) / n ≤ v k ∧ v k < ((i : ℝ) + 1) / n := by
      intro k; simp only [v]
      split_ifs with he
      · obtain ⟨-, a, b'⟩ := hidx k; rw [he] at a b'; exact ⟨a, b'⟩
      · exact ⟨le_rfl, by apply div_lt_div_of_pos_right (by linarith) hn'⟩
    have hm := main b i hi' v hv
    calc ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), F k (u k)
        = ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), F k (v k) := by
          apply sum_congr rfl; intro k hk; simp only [mem_filter] at hk; simp [v, hk.2]
      _ ≤ ∑ k ∈ range (2 ^ b), F k (v k) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun k _ _ => hF0 k _)
      _ = Bvar q₁ p b v := rfl
      _ ≤ lam ^ b * (h i : ℝ) / hLo := hm
      _ ≤ lam ^ b * (hHi : ℝ) / hLo := by
          apply div_le_div_of_nonneg_right _ hLo'.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (hrow i hi').2
  calc ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), F k (u k)
      ≤ ∑ i ∈ range n, lam ^ b * (hHi : ℝ) / hLo := sum_le_sum hblock
    _ = (n : ℝ) * ((hHi : ℝ) / hLo) * lam ^ b := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end E5
