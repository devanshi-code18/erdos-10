import E5.Fixed.CertFCore

/-!
# Proposition 8.10 (level-set rates): a certificate for general (non-symmetric) periodic weights
-/

namespace E5

open Real Finset

/-- **Certificate soundness for a general periodic weight** (entries need not be symmetric): rows
`λ h_i ≥ (E_i h_{i/2} + E_{n+i} h_{(n+i)/2})/S`, and `F ≤ E_a/S` on the `a`-th interval of the `2n`-grid. -/
theorem cert_sound_gen (mm : ℕ) (E h : ℕ → ℕ) (S lamN lamD hLo hHi : ℕ) (hS : 1 ≤ S) (hlamD : 1 ≤ lamD)
    (hLo1 : 1 ≤ hLo)
    (hrow : ∀ i < 2 ^ mm, lamD * (E i * h (i / 2) + E (2 ^ mm + i) * h ((2 ^ mm + i) / 2)) ≤ lamN * S * h i ∧
      hLo ≤ h i ∧ h i ≤ hHi)
    (F : ℝ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF : ∀ a : ℕ, a < 2 * 2 ^ mm → ∀ t : ℝ, (a : ℝ) / (2 * ((2 ^ mm : ℕ) : ℝ)) ≤ t → t ≤ ((a : ℝ) + 1) / (2 * ((2 ^ mm : ℕ) : ℝ)) →
      F t ≤ (E a : ℝ) / S)
    (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b : ℕ) (u : ℕ → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k < 1) :
    BvarF F b u ≤ (2 ^ mm : ℕ) * ((hHi : ℝ) / hLo) * ((lamN : ℝ) / lamD) ^ b := by
  set n := 2 ^ mm with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set lam : ℝ := (lamN : ℝ) / lamD
  set lam' : ℝ := lam
  have hLo' : (0 : ℝ) < hLo := by exact_mod_cast hLo1
  have hlam0 : 0 ≤ lam := by positivity
  have hlam'0 : 0 ≤ lam' := hlam0
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hlamD' : (0 : ℝ) < lamD := by exact_mod_cast hlamD
  have hHiLo : ∀ i < n, (hLo : ℝ) ≤ h i ∧ (h i : ℝ) ≤ hHi := by
    intro i hi
    exact ⟨by exact_mod_cast (hrow i hi).2.1, by exact_mod_cast (hrow i hi).2.2⟩
  have hn2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have main : ∀ b : ℕ, ∀ i < n, ∀ u : ℕ → ℝ, (∀ k, (i : ℝ) / n ≤ u k ∧ u k < ((i : ℝ) + 1) / n) →
      BvarF F b u ≤ lam' ^ b * (h i : ℝ) / hLo := by
    intro b
    induction b with
    | zero =>
      intro i hi u _
      simp only [BvarF, pow_zero, range_one, sum_singleton, range_zero, prod_empty, one_mul]
      rw [le_div_iff₀ hLo', one_mul]
      exact (hHiLo i hi).1
    | succ b ih =>
      intro i hi u hu
      rw [BvarF_succ F hper]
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
      have e0 : ∀ k, F (u (2 * k) / 2) ≤ (E i : ℝ) / S := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k)
        refine hF i (by omega) _ ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ hn'] at a1; nlinarith
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [lt_div_iff₀ hn'] at a2; nlinarith
      have e1 : ∀ k, F ((1 + u (2 * k + 1)) / 2) ≤ (E (n + i) : ℝ) / S := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k + 1)
        refine hF (n + i) (by omega) _ ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ hn'] at a1; push_cast; nlinarith
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [lt_div_iff₀ hn'] at a2; push_cast; nlinarith
      have s0 : ∑ k ∈ range (2 ^ b), F (u (2 * k) / 2) *
          ∏ j ∈ range b, F ((k + u (2 * k) / 2) / 2 ^ (j + 1)) ≤
          (E i : ℝ) / S * BvarF F b u0 := by
        unfold BvarF; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e0 k)
        apply prod_nonneg; intro j _; exact hF0 _
      have s1 : ∑ k ∈ range (2 ^ b), F ((1 + u (2 * k + 1)) / 2) *
          ∏ j ∈ range b, F ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (j + 1)) ≤
          (E (n + i) : ℝ) / S * BvarF F b u1 := by
        unfold BvarF; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e1 k)
        apply prod_nonneg; intro j _; exact hF0 _
      have r' : (lamD : ℝ) * ((E i : ℝ) * h (i / 2) + (E (n + i) : ℝ) * h ((n + i) / 2)) ≤
          (lamN : ℝ) * S * h i := by exact_mod_cast (hrow i hi).1
      have hr2 : ((E i : ℝ) * h (i / 2) + (E (n + i) : ℝ) * h ((n + i) / 2)) / S ≤ lam * h i := by
        simp only [lam]
        rw [div_le_iff₀ hSpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlamD']; linarith
      calc _ ≤ (E i : ℝ) / S * BvarF F b u0 + (E (n + i) : ℝ) / S * BvarF F b u1 :=
            add_le_add s0 s1
        _ ≤ (E i : ℝ) / S * (lam' ^ b * (h (i / 2) : ℝ) / hLo) +
            (E (n + i) : ℝ) / S * (lam' ^ b * (h ((n + i) / 2) : ℝ) / hLo) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left ih0 (by positivity)
            · exact mul_le_mul_of_nonneg_left ih1 (by positivity)
        _ = lam' ^ b / hLo * (((E i : ℝ) * h (i / 2) + (E (n + i) : ℝ) * h ((n + i) / 2)) / S) := by
            field_simp
        _ ≤ lam' ^ b / hLo * (lam * h i) := by
            apply mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = lam' ^ (b + 1) * (h i : ℝ) / hLo := by simp only [lam']; ring
  -- arbitrary base points: split by intervals
  set G : ℕ → ℝ → ℝ := fun k x => ∏ j ∈ range b, F ((k + x) / 2 ^ (j + 1))
  have hG0 : ∀ k x, 0 ≤ G k x := fun k x => prod_nonneg fun j _ => hF0 _
  have hidx : ∀ k, ⌊u k * n⌋₊ < n ∧ (⌊u k * n⌋₊ : ℝ) / n ≤ u k ∧ u k < ((⌊u k * n⌋₊ : ℝ) + 1) / n :=
    fun k => floor_idx n hn1 (u k) (hu0 k) (hu1 k)
  have hsplit : BvarF F b u = ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k) := by
    unfold BvarF
    rw [sum_comm' (t' := range (2 ^ b)) (s' := fun k => {⌊u k * n⌋₊})]
    · apply sum_congr rfl; intro k _; simp [G]
    · intro i k; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, hk, he⟩; exact ⟨he.symm, hk⟩
      · rintro ⟨he, hk⟩; exact ⟨he ▸ (hidx k).1, hk, he.symm⟩
  rw [hsplit]
  have hblock : ∀ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k) ≤
      lam' ^ b * (hHi : ℝ) / hLo := by
    intro i hi
    have hi' := mem_range.1 hi
    set v : ℕ → ℝ := fun k => if ⌊u k * n⌋₊ = i then u k else (i : ℝ) / n
    have hv : ∀ k, (i : ℝ) / n ≤ v k ∧ v k < ((i : ℝ) + 1) / n := by
      intro k; simp only [v]
      split_ifs with he
      · obtain ⟨-, a, b'⟩ := hidx k; rw [he] at a b'; exact ⟨a, b'⟩
      · exact ⟨le_rfl, by apply div_lt_div_of_pos_right (by linarith) hn'⟩
    have hm := main b i hi' v hv
    calc ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k)
        = ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (v k) := by
          apply sum_congr rfl; intro k hk; simp only [mem_filter] at hk; simp [v, hk.2]
      _ ≤ ∑ k ∈ range (2 ^ b), G k (v k) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun k _ _ => hG0 k _)
      _ = BvarF F b v := rfl
      _ ≤ lam' ^ b * (h i : ℝ) / hLo := hm
      _ ≤ lam' ^ b * (hHi : ℝ) / hLo := by
          apply div_le_div_of_nonneg_right _ hLo'.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (hHiLo i hi').2
  calc ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k)
      ≤ ∑ i ∈ range n, lam' ^ b * (hHi : ℝ) / hLo := sum_le_sum hblock
    _ = (n : ℝ) * ((hHi : ℝ) / hLo) * lam' ^ b := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end E5
