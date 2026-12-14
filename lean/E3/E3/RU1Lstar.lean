import E3.RU1Mertens

/-!
# Theorem R, U1: the `ℓ*`-sum

`lstar_sum_U1`: `∑_{ℓ ≤ Y prime} θ_ℓ/(ℓ − 1) · exp(−a log Y/log ℓ) ≤ 8 (log 4 + (2|C_m| + 1)/log 2) e^{−a}`
for `0 ≤ θ_ℓ ≤ 2` and `a ≥ 1`, from Mertens' second theorem (with constants `B_m`, `C_m`).

Fibres `k = ⌊log₂ ⌊log Y/log ℓ⌋⌋`: there `exp(−a log Y/log ℓ) ≤ e^{−a} e^{−k}`, and the fibre lies in
`[max(2, e^{log Y/2^{k+1}}), 2 e^{log Y/2^k})`, whose reciprocal prime sum is at most
`log 4 + (2|C_m| + 1)/log 2` (`msum_Ico_le`).
-/

namespace E3

namespace R

open Finset Real

/-- `∑_{k ∈ S} e^{-k} ≤ 2` for any finite set of naturals. -/
lemma sum_exp_neg_le_two (S : Finset ℕ) : ∑ k ∈ S, Real.exp (-(k : ℝ)) ≤ 2 := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.add_one_le_exp 1; linarith
  have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hrw : ∀ k : ℕ, Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    intro k; rw [← Real.exp_nat_mul]; ring_nf
  set N := S.sup id + 1
  have hsub : S ⊆ range N := by
    intro k hk; rw [mem_range]
    have : k ≤ S.sup id := le_sup (f := id) hk
    omega
  calc ∑ k ∈ S, Real.exp (-(k : ℝ)) ≤ ∑ k ∈ range N, Real.exp (-(k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∑ k ∈ Ico 0 N, Real.exp (-1) ^ k := by
        rw [range_eq_Ico]; exact sum_congr rfl (fun k _ => hrw k)
    _ ≤ Real.exp (-1) ^ 0 / (1 - Real.exp (-1)) :=
        geom_sum_Ico_le_of_lt_one he0 (by linarith)
    _ ≤ 2 := by
        rw [pow_zero, div_le_iff₀ (by linarith)]; linarith

section

variable (Bm Cm : ℝ)
  (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
include hM

/-- **The `ℓ*`-sum (U1.4).** -/
theorem lstar_sum_U1
    (θl : ℕ → ℝ) (hθ0 : ∀ l, 0 ≤ θl l) (hθ2 : ∀ l, θl l ≤ 2)
    (Y : ℕ) (hY : 2 ≤ Y) (a : ℝ) (ha : 1 ≤ a) (Ls : Finset ℕ) (hLs : ∀ l ∈ Ls, l.Prime ∧ l ≤ Y) :
    ∑ l ∈ Ls, θl l / ((l : ℝ) - 1) * Real.exp (-(a * (Real.log Y / Real.log l))) ≤
      8 * (Real.log 4 + (2 * |Cm| + 1) / Real.log 2) * Real.exp (-a) := by
  set B := Real.log 4 + (2 * |Cm| + 1) / Real.log 2 with hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 ≤ B := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 ≤ (2 * |Cm| + 1) / Real.log 2 := div_nonneg (by positivity) hl2.le
    linarith
  set LY := Real.log Y with hLY
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  -- per-prime data
  have hbasic : ∀ l ∈ Ls, 2 ≤ (l : ℝ) ∧ (l : ℝ) ≤ Y ∧ 0 < Real.log l ∧ Real.log l ≤ LY := by
    intro l hl
    obtain ⟨hp, hlY⟩ := hLs l hl
    have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hp.two_le
    have h3 : (l : ℝ) ≤ Y := by exact_mod_cast hlY
    exact ⟨h2, h3, Real.log_pos (by linarith), Real.log_le_log (by linarith) h3⟩
  let kf : ℕ → ℕ := fun l => Nat.log 2 ⌊LY / Real.log l⌋₊
  have hk : ∀ l ∈ Ls, (2 : ℝ) ^ kf l ≤ LY / Real.log l ∧ LY / Real.log l < (2 : ℝ) ^ (kf l + 1) := by
    intro l hl
    obtain ⟨_, _, hlog, hlogY⟩ := hbasic l hl
    have hu1 : 1 ≤ LY / Real.log l := by rw [le_div_iff₀ hlog]; linarith
    have hm1 : 1 ≤ ⌊LY / Real.log l⌋₊ := Nat.one_le_floor_iff _ |>.2 hu1
    have hm0 : ⌊LY / Real.log l⌋₊ ≠ 0 := by omega
    have h1 : 2 ^ kf l ≤ ⌊LY / Real.log l⌋₊ := Nat.pow_log_le_self 2 hm0
    have h2 : ⌊LY / Real.log l⌋₊ < 2 ^ (kf l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    constructor
    · calc (2 : ℝ) ^ kf l = ((2 ^ kf l : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊LY / Real.log l⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ LY / Real.log l := Nat.floor_le (by linarith)
    · calc LY / Real.log l < (⌊LY / Real.log l⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ ((2 ^ (kf l + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        _ = (2 : ℝ) ^ (kf l + 1) := by push_cast; ring
  -- fibre containment
  let w₁ : ℕ → ℝ := fun k => max 2 (Real.exp (LY / 2 ^ (k + 1)))
  let w' : ℕ → ℝ := fun k => 2 * Real.exp (LY / 2 ^ k)
  have hLY0 : 0 ≤ LY := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hfib : ∀ l ∈ Ls, l ∈ primesIco (w₁ (kf l)) (w' (kf l)) := by
    intro l hl
    obtain ⟨h2, _, hlog, _⟩ := hbasic l hl
    obtain ⟨hk1, hk2⟩ := hk l hl
    rw [mem_primesIco (le_trans (by norm_num) (le_max_left _ _))]
    refine ⟨(hLs l hl).1, max_le h2 ?_, ?_⟩
    · have : LY / 2 ^ (kf l + 1) < Real.log l := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hlog] at hk2; linarith
      calc Real.exp (LY / 2 ^ (kf l + 1)) ≤ Real.exp (Real.log l) := Real.exp_le_exp.2 this.le
        _ = l := Real.exp_log (by linarith)
    · have : Real.log l ≤ LY / 2 ^ kf l := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hlog] at hk1; linarith
      calc (l : ℝ) = Real.exp (Real.log l) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (LY / 2 ^ kf l) := Real.exp_le_exp.2 this
        _ < 2 * Real.exp (LY / 2 ^ kf l) := by linarith [Real.exp_pos (LY / 2 ^ kf l)]
  -- reciprocal sum over a fibre window
  have hwin : ∀ k : ℕ, ∑ p ∈ primesIco (w₁ k) (w' k), (1 : ℝ) / p ≤ B := by
    intro k
    have hw1 : 2 ≤ w₁ k := le_max_left _ _
    set X := LY / 2 ^ k with hX
    have hX0 : 0 ≤ X := div_nonneg hLY0 (by positivity)
    have hhalf : LY / 2 ^ (k + 1) = X / 2 := by rw [hX, pow_succ]; field_simp
    have hww : w₁ k ≤ w' k := by
      apply max_le
      · have := Real.add_one_le_exp X; simp only [w']; linarith
      · simp only [w']
        rw [hhalf]
        have : Real.exp (X / 2) ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
        linarith [Real.exp_pos X]
    have h := msum_Ico_le Bm Cm hM (w₁ k) (w' k) hw1 hww
    have hlw1 : Real.log 2 ≤ Real.log (w₁ k) := Real.log_le_log (by norm_num) hw1
    have hlw1' : X / 2 ≤ Real.log (w₁ k) := by
      have : Real.exp (X / 2) ≤ w₁ k := by rw [← hhalf]; exact le_max_right _ _
      calc X / 2 = Real.log (Real.exp (X / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (w₁ k) := Real.log_le_log (Real.exp_pos _) this
    have hlw' : Real.log (w' k) = Real.log 2 + X := by
      simp only [w']; rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hpos1 : 0 < Real.log (w₁ k) := lt_of_lt_of_le hl2 hlw1
    have hratio : Real.log (w' k) / Real.log (w₁ k) ≤ 4 := by
      rw [div_le_iff₀ hpos1, hlw']; linarith
    have hratio0 : 0 < Real.log (w' k) / Real.log (w₁ k) := by
      apply div_pos _ hpos1; rw [hlw']; linarith
    have h1 : Real.log (Real.log (w' k) / Real.log (w₁ k)) ≤ Real.log 4 := Real.log_le_log hratio0 hratio
    have h2 : (2 * |Cm| + 1) / Real.log (w₁ k) ≤ (2 * |Cm| + 1) / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hl2 hlw1
    linarith
  -- per-prime bound
  have hper : ∀ l ∈ Ls, θl l / ((l : ℝ) - 1) * Real.exp (-(a * (LY / Real.log l)))
      ≤ 4 * Real.exp (-a) * (Real.exp (-(kf l : ℝ)) * ((1 : ℝ) / l)) := by
    intro l hl
    obtain ⟨h2, _, hlog, _⟩ := hbasic l hl
    obtain ⟨hk1, _⟩ := hk l hl
    have hθ : θl l / ((l : ℝ) - 1) ≤ 4 * ((1 : ℝ) / l) := by
      rw [div_le_iff₀ (by linarith)]
      have := hθ2 l
      rw [show 4 * ((1 : ℝ) / l) * ((l : ℝ) - 1) = 4 - 4 / l by field_simp]
      have : 4 / (l : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hk' : (kf l : ℝ) + 1 ≤ (2 : ℝ) ^ kf l := by
      have := Nat.lt_two_pow_self (n := kf l)
      exact_mod_cast this
    have hexp : Real.exp (-(a * (LY / Real.log l))) ≤ Real.exp (-a) * Real.exp (-(kf l : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : a * (2 : ℝ) ^ kf l ≤ a * (LY / Real.log l) := mul_le_mul_of_nonneg_left hk1 (by linarith)
      have h2 : a * ((kf l : ℝ) + 1) ≤ a * (2 : ℝ) ^ kf l := mul_le_mul_of_nonneg_left hk' (by linarith)
      have h3 : (kf l : ℝ) ≤ a * (kf l : ℝ) := by
        have : (0 : ℝ) ≤ kf l := Nat.cast_nonneg _
        nlinarith
      nlinarith
    have hθ0' : 0 ≤ θl l / ((l : ℝ) - 1) := div_nonneg (hθ0 l) (by linarith)
    calc θl l / ((l : ℝ) - 1) * Real.exp (-(a * (LY / Real.log l)))
        ≤ (4 * ((1 : ℝ) / l)) * (Real.exp (-a) * Real.exp (-(kf l : ℝ))) :=
          mul_le_mul hθ hexp (Real.exp_pos _).le (by positivity)
      _ = 4 * Real.exp (-a) * (Real.exp (-(kf l : ℝ)) * ((1 : ℝ) / l)) := by ring
  -- fibrewise sum
  calc ∑ l ∈ Ls, θl l / ((l : ℝ) - 1) * Real.exp (-(a * (LY / Real.log l)))
      ≤ ∑ l ∈ Ls, 4 * Real.exp (-a) * (Real.exp (-(kf l : ℝ)) * ((1 : ℝ) / l)) := sum_le_sum hper
    _ = 4 * Real.exp (-a) * ∑ k ∈ Ls.image kf, ∑ l ∈ Ls.filter (fun l => kf l = k),
          Real.exp (-(kf l : ℝ)) * ((1 : ℝ) / l) := by
        rw [← mul_sum, sum_fiberwise_of_maps_to (fun l hl => mem_image_of_mem kf hl)]
    _ = 4 * Real.exp (-a) * ∑ k ∈ Ls.image kf, Real.exp (-(k : ℝ)) *
          ∑ l ∈ Ls.filter (fun l => kf l = k), (1 : ℝ) / l := by
        congr 1
        refine sum_congr rfl (fun k _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun l hl => ?_)
        rw [(mem_filter.1 hl).2]
    _ ≤ 4 * Real.exp (-a) * ∑ k ∈ Ls.image kf, Real.exp (-(k : ℝ)) * B := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc ∑ l ∈ Ls.filter (fun l => kf l = k), (1 : ℝ) / l
            ≤ ∑ p ∈ primesIco (w₁ k) (w' k), (1 : ℝ) / p := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro l hl
                have := hfib l (mem_filter.1 hl).1
                rwa [(mem_filter.1 hl).2] at this
              · intro p _ _; positivity
          _ ≤ B := hwin k
    _ = 4 * Real.exp (-a) * B * ∑ k ∈ Ls.image kf, Real.exp (-(k : ℝ)) := by
        rw [← sum_mul]; ring
    _ ≤ 4 * Real.exp (-a) * B * 2 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_le_two _) (by positivity)
    _ = 8 * B * Real.exp (-a) := by ring

end

end R

end E3
