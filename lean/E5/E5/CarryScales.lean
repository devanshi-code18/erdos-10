import E5.Vendor.E4Weight

/-! # Size of the dyadic blocks and elementary logarithmic bounds -/

namespace E5.Carry

open Filter Real
open scoped Topology

lemma natCast_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma logTwo_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h
  exact h

lemma pow_two_nat_log_le {n : ℕ} (hn : 0 < n) : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn.ne'

lemma nat_lt_next_log_pow (n : ℕ) : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) n

lemma binary_length_lower {n : ℕ} (hn : 0 < n) : (Nat.log 2 n:ℝ) ≤ Real.logb 2 (n:ℝ) := by
  rw [Real.logb,le_div_iff₀ logTwo_pos]
  have hpow : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by exact_mod_cast pow_two_nat_log_le hn
  have h := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 n)) hpow
  rwa [Real.log_pow] at h

lemma binary_length_upper (n : ℕ) : Real.log (2*(n:ℝ)) ≤ (Nat.log 2 n+2:ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : (2:ℝ) * n ≤ (2:ℝ)^(Nat.log 2 n+2) := by
    rw [show Nat.log 2 n+2=Nat.log 2 n+1+1 by omega,pow_succ,mul_comm]
    gcongr
    exact_mod_cast (nat_lt_next_log_pow n).le
  have hh := Real.log_le_log (show 0<(2:ℝ)*n by positivity) h
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hh
  have he := mul_le_mul_of_nonneg_left logTwo_le_one (show 0≤(Nat.log 2 n:ℝ)+2 by positivity)
  exact hh.trans (by simpa only [mul_one] using he)

lemma sigma_atTop {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun L : ℕ => (L:ℝ)^k*Real.exp (-b*(L:ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).comp natCast_atTop
  change Tendsto (fun L : ℕ => (L:ℝ)^(k:ℝ)*Real.exp (-b*(L:ℝ))) atTop (𝓝 0) at h
  simpa only [Real.rpow_natCast] using h

lemma polynomial_exp_eventually {b : ℝ} (hb : 0 < b) (k : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, C*(L:ℝ)^k*Real.exp (-b*(L:ℝ)) < δ := by
  have h := (tendsto_const_nhds (x := C)).mul (sigma_atTop hb k)
  rw [mul_zero] at h
  simpa only [mul_assoc] using (h.eventually_lt_const hδ)

lemma floor_block_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) :
    ρ*(L:ℝ)-1 ≤ (⌊ρ*(L:ℝ)⌋₊:ℝ) ∧ (⌊ρ*(L:ℝ)⌋₊:ℝ) ≤ ρ*(L:ℝ) := by
  exact ⟨by linarith [Nat.lt_floor_add_one (ρ*(L:ℝ))],Nat.floor_le (by positivity)⟩

/-- The exponent in the character error is strictly negative if the proposed power comparison
has positive entropy slack. -/
lemma entropy_scale_pos {E ρ : ℝ} (h : ρ*(2-E/Real.log 2) < 1/2) :
    0 < Real.log 2/2 - ρ*(2*Real.log 2-E) := by
  have h' := mul_lt_mul_of_pos_right h logTwo_pos
  have h'' : (ρ*(2-E/Real.log 2))*Real.log 2 = ρ*(2*Real.log 2-E) := by
    field_simp [logTwo_pos.ne']
  rw [h''] at h'
  linarith

lemma wt_succ_le (n : ℕ) : E4.wt (n+1) ≤ E4.wt n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [E4.wt]
    · let k := n/2
      have hd : n = 2*k+n%2 := by have h := Nat.mod_add_div n 2; omega
      have hl : k<n := Nat.div_lt_self hn (by decide)
      have hb := Nat.mod_lt n (show 0<2 by decide)
      rcases (show n%2=0 ∨ n%2=1 by omega) with he|ho
      · rw [he,add_zero] at hd
        rw [hd,E4.wt_two_mul_add k 1 (by decide),show E4.wt (2*k)=E4.wt k by
          simpa using E4.wt_two_mul_add k 0 (by decide)]
        omega
      · rw [ho] at hd
        rw [hd,show 2*k+1+1=2*(k+1) by omega,E4.wt_two_mul_add k 1 (by decide),
          show E4.wt (2*(k+1))=E4.wt (k+1) by simpa using E4.wt_two_mul_add (k+1) 0 (by decide)]
        exact (ih k hl).trans (by omega)

end E5.Carry
