import E7.ApertureB1

/-!
# E7 / Proposition `prop:barriers-aperture` in the complete model, modulo Bourgain's bound

The complete model on a finite set `Q` of odd primes: `N = Π_Q q`, exponents `a ∈ (ℤ/T)^K` uniform (`T` any
period of `2` mod `N`), targets `β ∈ ℤ/N` (any targets, by the Chinese remainder theorem), hit set
`X(a) = {q ∈ Q : s(a) ≡ β (q)}`.
* `hit_prob`: for `S ⊆ Q`, `P(S ⊆ X(a)) = #{a : s(a) ≡ β (Π_S q)}/T^K`;
* `equidist_complete` (`BourgainArb`): for `K ≥ K₀(m, u, v, b)` and `H ≥ 8`, if every `q ∈ Q` has
  `H^u < q ≤ H^v` and `ord_q(2) > H^{u/b}` (dense middle primes), then every set of at most `m + 2` primes of `Q`
  is hit with probability within `1 ± 1/8` of `Π 1/q`;
* `aperture_complete`: hence (with `aperture_equidist`), for sieve weights of degree `≤ m` sandwiching the avoidance
  indicator and `λ = Σ_Q 1/q ≤ 1/4`:
  `E_U(w^+ − w^-) ≥ ½(1 − λ)(λ^{m+1} − C(m+1,2) H^{−u} λ^m)/(m+1)!`.
-/

open Finset Real
open Erdos10.Variance

namespace E7.Aperture

/-- the hit set of a configuration -/
noncomputable def hitSet (Q : Finset ℕ) (K T : ℕ) (β : ZMod (∏ q ∈ Q, q)) (a : Fin K → Fin T) : Finset ℕ := by
  classical
  exact Q.filter (fun q => ((shift (∏ q ∈ Q, q) a - β).cast : ZMod q) = 0)

/-- the law of the hit set -/
noncomputable def muU (Q : Finset ℕ) (K T : ℕ) (β : ZMod (∏ q ∈ Q, q)) (X : Finset ℕ) : ℝ := by
  classical
  exact ((univ.filter fun a : Fin K → Fin T => hitSet Q K T β a = X).card : ℝ) / (T : ℝ) ^ K

lemma hitSet_sub (Q : Finset ℕ) (K T : ℕ) (β : ZMod (∏ q ∈ Q, q)) (a : Fin K → Fin T) : hitSet Q K T β a ⊆ Q := by
  unfold hitSet; exact filter_subset _ _

/-- `P(S ⊆ X(a))` -/
theorem hitP_eq (Q : Finset ℕ) (K T : ℕ) (β : ZMod (∏ q ∈ Q, q)) (S : Finset ℕ) :
    hitP (muU Q K T β) Q S =
      ((univ.filter fun a : Fin K → Fin T => S ⊆ hitSet Q K T β a).card : ℝ) / (T : ℝ) ^ K := by
  classical
  unfold hitP muU
  rw [← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun a => hitSet Q K T β a) (t := Q.powerset.filter (fun X => S ⊆ X))]
  · push_cast
    apply sum_congr rfl; intro X hX
    congr 1; congr 1; ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨by rw [h]; exact (mem_filter.mp hX).2, h⟩
    · rintro ⟨-, h⟩; exact h
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [coe_filter, mem_powerset, Set.mem_setOf_eq]
    exact ⟨hitSet_sub Q K T β a, ha⟩

/-- `S ⊆ X(a)` is a congruence modulo `Π_S q` -/
theorem subset_hit_iff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (K T : ℕ) (β : ZMod (∏ q ∈ Q, q)) (S : Finset ℕ)
    (hS : S ⊆ Q) (a : Fin K → Fin T) :
    S ⊆ hitSet Q K T β a ↔ shift (∏ q ∈ S, q) a = (β.cast : ZMod (∏ q ∈ S, q)) := by
  classical
  haveI : Fact (∀ q ∈ S, q.Prime) := ⟨fun q hq => hQ q (hS hq)⟩
  have hdvd : (∏ q ∈ S, q) ∣ ∏ q ∈ Q, q := prod_dvd_prod_of_subset _ _ _ hS
  set y := shift (∏ q ∈ Q, q) a - β
  have hy : ((y.cast : ZMod (∏ q ∈ S, q))) = shift (∏ q ∈ S, q) a - (β.cast : ZMod (∏ q ∈ S, q)) := by
    simp only [y]
    rw [← ZMod.castHom_apply (h := hdvd), map_sub, ZMod.castHom_apply, ZMod.castHom_apply, shift_cast hdvd a]
  rw [← sub_eq_zero, ← hy]
  constructor
  · intro h
    apply (crt S).injective
    funext i
    rw [map_zero, crt_apply, ZMod.castHom_apply, cast_cast_eq hdvd (dvd_prod_of_mem S i.2)]
    have := h i.2
    simp only [hitSet, mem_filter] at this
    rw [this.2]; rfl
  · intro h q hq
    simp only [hitSet, mem_filter]
    refine ⟨hS hq, ?_⟩
    rw [← cast_cast_eq hdvd (dvd_prod_of_mem S hq), h]
    simp

/-- **equidistribution of hit patterns in the complete model** -/
theorem equidist_complete (hB : BourgainArb) (m : ℕ) (u v b : ℝ) (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ H : ℝ, 8 ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ Q, (q : ℝ) ≤ H ^ v) → (∀ q ∈ Q, H ^ (u / b) < orderOf (2 : ZMod q)) →
      ∀ T : ℕ, 0 < T → (2 : ZMod (∏ q ∈ Q, q)) ^ T = 1 → ∀ β : ZMod (∏ q ∈ Q, q),
      ∀ S ⊆ Q, S.card ≤ m + 2 →
        (1 - 1 / 8) * ∏ q ∈ S, (1 / (q : ℝ)) ≤ hitP (muU Q K T β) Q S ∧
          hitP (muU Q K T β) Q S ≤ (1 + 1 / 8) * ∏ q ∈ S, (1 / (q : ℝ)) := by
  obtain ⟨ε, hε, hbound⟩ := exp_sum_bound hB m u v b hu hv hb
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (b * (v * (m + 2) + 1) / (u * ε))
  refine ⟨K₀, ?_⟩
  intro K hK H hH Q hQ hQv hQo T hT h2 β S hS hSc
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => hQp q (hS hq)
  have hM0 : 0 < ∏ q ∈ S, q := prod_pos_of_primes S hSp
  haveI : NeZero (∏ q ∈ S, q) := ⟨hM0.ne'⟩
  have hdvd : (∏ q ∈ S, q) ∣ ∏ q ∈ Q, q := prod_dvd_prod_of_subset _ _ _ hS
  have h2S : (2 : ZMod (∏ q ∈ S, q)) ^ T = 1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod (∏ q ∈ S, q))) h2
    rwa [map_pow, map_ofNat, map_one] at this
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set B := H ^ (-(u / b * ε))
  have hB0 : 0 ≤ B := Real.rpow_nonneg hH0.le _
  have hξ : ∀ ξ : ZMod (∏ q ∈ S, q), ξ ≠ 0 → ‖∑ j ∈ range T, ee (∏ q ∈ S, q) (ξ * 2 ^ j)‖ ≤ T * B :=
    fun ξ hξ0 => hbound H hH1 S (fun q hq => hQ q (hS hq)) hSc (fun q hq => hQv q (hS hq))
      (fun q hq => hQo q (hS hq)) T hT h2S ξ hξ0
  have hcb := count_bound (∏ q ∈ S, q) K T (β.cast) B hB0 hξ
  -- the hit probability
  have hcount : hitP (muU Q K T β) Q S =
      ((univ.filter fun a : Fin K → Fin T => shift (∏ q ∈ S, q) a = (β.cast : ZMod (∏ q ∈ S, q))).card : ℝ) /
        (T : ℝ) ^ K := by
    rw [hitP_eq]; congr 3; ext a; simp only [mem_filter, mem_univ, true_and]
    exact subset_hit_iff Q hQp K T β S hS a
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  have hprod : ∏ q ∈ S, (1 / (q : ℝ)) = 1 / ((∏ q ∈ S, q : ℕ) : ℝ) := by push_cast; rw [prod_div_distrib, prod_const_one]
  rw [hprod, hcount]
  -- `|P − 1/M| ≤ B^K`
  have hdev : |((univ.filter fun a : Fin K → Fin T => shift (∏ q ∈ S, q) a = (β.cast : ZMod (∏ q ∈ S, q))).card : ℝ) /
      (T : ℝ) ^ K - 1 / ((∏ q ∈ S, q : ℕ) : ℝ)| ≤ B ^ K := by
    have e : ((univ.filter fun a : Fin K → Fin T => shift (∏ q ∈ S, q) a = (β.cast : ZMod (∏ q ∈ S, q))).card : ℝ) /
        (T : ℝ) ^ K - 1 / ((∏ q ∈ S, q : ℕ) : ℝ) =
        (((univ.filter fun a : Fin K → Fin T => shift (∏ q ∈ S, q) a = (β.cast : ZMod (∏ q ∈ S, q))).card : ℝ) -
          (T : ℝ) ^ K / ((∏ q ∈ S, q : ℕ) : ℝ)) / (T : ℝ) ^ K := by
      field_simp
    rw [e, abs_div, abs_of_pos hTK, div_le_iff₀ hTK]
    calc _ ≤ (T : ℝ) ^ K * B ^ K := hcb
      _ = B ^ K * (T : ℝ) ^ K := by ring
  -- `B^K ≤ (1/8)/M`
  have hMle : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ H ^ (v * (m + 2)) := by
    have h1 : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ ∏ _q ∈ S, H ^ v := by
      push_cast
      exact prod_le_prod₀ (fun q _ => by positivity) (fun q hq => hQv q (hS hq))
    rw [prod_const] at h1
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    have : (S.card : ℝ) ≤ m + 2 := by exact_mod_cast hSc
    nlinarith
  have hMpos : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast hM0
  have hBK : B ^ K * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ 1 / 8 := by
    have hKr : b * (v * (m + 2) + 1) / (u * ε) < K := lt_of_lt_of_le hK₀ (by exact_mod_cast hK)
    rw [div_lt_iff₀ (by positivity)] at hKr
    have hexp : u / b * ε * K ≥ v * (m + 2) + 1 := by
      rw [ge_iff_le, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hb]; nlinarith
    have hBKe : B ^ K = H ^ (-(u / b * ε * K)) := by
      simp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; ring_nf
    rw [hBKe]
    calc H ^ (-(u / b * ε * K)) * ((∏ q ∈ S, q : ℕ) : ℝ) ≤ H ^ (-(v * (m + 2) + 1)) * H ^ (v * (m + 2)) := by
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) hMle hMpos.le (Real.rpow_nonneg hH0.le _)
      _ = H ^ (-1 : ℝ) := by rw [← Real.rpow_add hH0]; congr 1; ring
      _ = 1 / H := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hH
  have hBK' : B ^ K ≤ 1 / 8 * (1 / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
    rw [show 1 / 8 * (1 / ((∏ q ∈ S, q : ℕ) : ℝ)) = (1 / 8) / ((∏ q ∈ S, q : ℕ) : ℝ) by ring, le_div_iff₀ hMpos]
    exact hBK
  rw [abs_le] at hdev
  constructor <;> linarith [hdev.1, hdev.2]

/-- the expectation of a function of the hit set -/
theorem expect_hitSet (Q : Finset ℕ) (K T : ℕ) (hT : 0 < T) (β : ZMod (∏ q ∈ Q, q)) (g : Finset ℕ → ℝ) :
    ∑ X ∈ Q.powerset, muU Q K T β X * g X = (∑ a : Fin K → Fin T, g (hitSet Q K T β a)) / (T : ℝ) ^ K := by
  classical
  unfold muU
  rw [sum_fiberwise_of_maps_to (s := univ) (t := Q.powerset) (g := fun a => hitSet Q K T β a)
    (fun a _ => mem_powerset.mpr (hitSet_sub Q K T β a)) (fun a => g (hitSet Q K T β a)) |>.symm, sum_div]
  apply sum_congr rfl; intro X _
  rw [sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])]
  rw [sum_const, nsmul_eq_mul]; ring

/-- **Proposition `prop:barriers-aperture` in the complete model** (corrected constant), modulo Bourgain's bound -/
theorem aperture_complete (hB : BourgainArb) (m : ℕ) (u v b : ℝ) (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ H : ℝ, 8 ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ Q, H ^ u < q ∧ (q : ℝ) ≤ H ^ v) → (∀ q ∈ Q, H ^ (u / b) < orderOf (2 : ZMod q)) →
      ∑ q ∈ Q, (1 / (q : ℝ)) ≤ 1 / 4 →
      ∀ T : ℕ, 0 < T → (2 : ZMod (∏ q ∈ Q, q)) ^ T = 1 → ∀ β : ZMod (∏ q ∈ Q, q),
      ∀ lp lm : Finset ℕ → ℝ,
        (∀ X ⊆ Q, wt m lm X ≤ (if X = ∅ then 1 else 0) ∧ (if X = ∅ then (1 : ℝ) else 0) ≤ wt m lp X) →
        (1 / 2) * (1 - ∑ q ∈ Q, (1 / (q : ℝ))) *
          (((∑ q ∈ Q, (1 / (q : ℝ))) ^ (m + 1) -
            ((m + 1).choose 2 : ℝ) * H ^ (-u) * (∑ q ∈ Q, (1 / (q : ℝ))) ^ m) / (m + 1).factorial) ≤
        (∑ a : Fin K → Fin T, (wt m lp (hitSet Q K T β a) - wt m lm (hitSet Q K T β a))) / (T : ℝ) ^ K := by
  obtain ⟨K₀, hK₀⟩ := equidist_complete hB m u v b hu hv hb
  refine ⟨K₀, ?_⟩
  intro K hK H hH Q hQ hQuv hQo hlam T hT h2 β lp lm hsand
  have hH0 : (0 : ℝ) < H := by linarith
  have hHu : 0 < H ^ u := Real.rpow_pos_of_pos hH0 u
  rw [← expect_hitSet Q K T hT β (fun X => wt m lp X - wt m lm X)]
  apply aperture_equidist m lp lm Q (fun q => 1 / (q : ℝ)) (H ^ (-u)) (1 / 8)
  · intro q hq; have := (hQ q hq).1.pos; positivity
  · intro q hq
    rw [Real.rpow_neg hH0.le, ← one_div]
    exact one_div_le_one_div_of_le hHu (hQuv q hq).1.le
  · rw [Real.rpow_neg hH0.le]; apply inv_le_one_of_one_le₀; exact Real.one_le_rpow (by linarith) hu.le
  · exact hlam
  · norm_num
  · norm_num
  · intro X _; unfold muU; positivity
  · intro S hS hSc
    exact hK₀ K hK H hH Q hQ (fun q hq => (hQuv q hq).2) hQo T hT h2 β S hS hSc
  · exact hsand

end E7.Aperture
