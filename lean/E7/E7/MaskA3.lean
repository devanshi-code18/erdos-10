import E7.MaskA2

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (a), modulo McDiarmid's inequality

`masked_a`: in the mask model, for every fixed `k ≥ 1`, almost surely
`E_k^{𝒫'}(x) ≥ ω e^{−14k} x / 2^{3k+8}` for all large `x`; in particular `liminf E_k^{𝒫'}(x)/x > 0`.
This is (a) of `prop:barriers-maskedprimes` (= Theorem `thm:barriers-mask` (iii) for the weighted primes, whose
support is `𝒫'`), for the parameters `α₀ = 5/32` (`|B_r| ≤ N^{5/32}`), `c₀ = 1/64`, `D = 14`.
Named input: `McDiarmidProd`, McDiarmid's bounded-differences inequality (McDiarmid 1989, "On the method of
bounded differences", Lemma 1.2) for a product of probability measures on `Bool`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

/-- **named input**: McDiarmid's inequality (McDiarmid 1989, Lemma 1.2), lower tail, for independent
`Bool`-valued coordinates with arbitrary laws -/
def McDiarmidProd : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ι → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (ι → Bool) → ℝ) (c : ι → ℝ),
    (∀ x i b, |f (Function.update x i b) - f x| ≤ c i) → ∀ s : ℝ, 0 < s →
    (Measure.pi μ) {x | f x ≤ (∫ y, f y ∂(Measure.pi μ)) - s} ≤
      ENNReal.ofReal (Real.exp (-2 * s ^ 2 / ∑ i, c i ^ 2))

lemma cast_inj_lt {N a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- bounded differences for the inner count -/
theorem cnt_bdd (m : ℕ × ℕ) (x : ZMod (Nm m) → Bool) (c : ZMod (Nm m)) (b : Bool) :
    |cnt m (Function.update x c b) - cnt m x| ≤ Bm m := by
  classical
  set B' := B (Nm m) (Lm m) (rm m - m.1)
  set A := (Itop m).filter (fun n : ℕ => ((n : ZMod (Nm m)) - c) ∈ B')
  have hA : A.card ≤ Bm m := by
    calc A.card ≤ B'.card := by
          apply card_le_card_of_injOn (fun n : ℕ => ((n : ZMod (Nm m)) - c))
          · intro n hn; rw [mem_coe, mem_filter] at hn; exact hn.2
          · intro n hn n' hn' h
            rw [mem_coe, mem_filter, Itop, mem_Ico] at hn hn'
            simp only [sub_left_inj] at h
            exact cast_inj_lt hn.1.2 hn'.1.2 h
      _ ≤ Bm m := card_le_card (B_mono _ _ (Nat.sub_le _ _))
  -- `F(update) ⊆ F(x) ∪ A` and conversely
  have key : ∀ (x₁ x₂ : ZMod (Nm m) → Bool), (∀ c', c' ≠ c → x₁ c' = x₂ c') →
      (Itop m).filter (fun n => inner m x₁ n) ⊆ (Itop m).filter (fun n => inner m x₂ n) ∪ A := by
    intro x₁ x₂ hx n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_filter, mem_filter]
    by_cases hnA : ((n : ZMod (Nm m)) - c) ∈ B'
    · exact Or.inr ⟨hn.1, hnA⟩
    · left
      refine ⟨hn.1, ?_⟩
      obtain ⟨c', hc', hB⟩ := hn.2
      have hne : c' ≠ c := by rintro rfl; exact hnA hB
      exact ⟨c', by rw [← hx c' hne]; exact hc', hB⟩
  have h1 := card_le_card (key (Function.update x c b) x (fun c' hc' => Function.update_of_ne hc' _ _))
  have h2 := card_le_card (key x (Function.update x c b) (fun c' hc' => (Function.update_of_ne hc' _ _).symm))
  have u1 := card_union_le ((Itop m).filter (fun n => inner m x n)) A
  have u2 := card_union_le ((Itop m).filter (fun n => inner m (Function.update x c b) n)) A
  rw [cnt_eq, cnt_eq, abs_le]
  constructor
  · have : (((Itop m).filter (fun n => inner m x n)).card : ℝ) ≤
        ((Itop m).filter (fun n => inner m (Function.update x c b) n)).card + Bm m := by
      have := h2.trans u2; exact_mod_cast (this.trans (by omega))
    linarith
  · have : (((Itop m).filter (fun n => inner m (Function.update x c b) n)).card : ℝ) ≤
        ((Itop m).filter (fun n => inner m x n)).card + Bm m := by
      have := h1.trans u1; exact_mod_cast (this.trans (by omega))
    linarith

/-- concentration of the inner count -/
theorem cnt_conc (hMc : McDiarmidProd) (w : ℝ) (m : ℕ × ℕ) (s : ℝ)
    (hs : s < ∫ x, cnt m x ∂(maskLaw w m)) :
    maskLaw w m {x | cnt m x ≤ s} ≤
      ENNReal.ofReal (Real.exp (-2 * ((∫ x, cnt m x ∂(maskLaw w m)) - s) ^ 2 / ((Nm m : ℝ) * (Bm m : ℝ) ^ 2))) := by
  have h := hMc (ZMod (Nm m)) (fun _ => bernM (tm w m)) (cnt m) (fun _ => (Bm m : ℝ))
    (fun x i b => cnt_bdd m x i b) ((∫ x, cnt m x ∂(maskLaw w m)) - s) (by linarith)
  have hsum : ∑ _i : ZMod (Nm m), ((Bm m : ℝ)) ^ 2 = (Nm m : ℝ) * (Bm m : ℝ) ^ 2 := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum] at h
  have hset : {x | cnt m x ≤ s} =
      {x | cnt m x ≤ (∫ y, cnt m y ∂(maskLaw w m)) - ((∫ y, cnt m y ∂(maskLaw w m)) - s)} := by
    ext x; simp only [Set.mem_setOf_eq, sub_sub_cancel]
  rw [hset]
  exact h

/-- `|I_m| = N_m/2^{k+2}` -/
lemma card_Itop (m : ℕ × ℕ) : (Itop m).card = Nm m / 2 ^ (m.1 + 2) := by
  unfold Itop; rw [Nat.card_Ico]
  exact Nat.sub_sub_self (Nat.div_le_self _ _)

end E7.Mask
