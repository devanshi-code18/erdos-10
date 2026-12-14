import E7.FL2Local

/-!
# E7 / 8.3 conjunct 2, pieces P3 and P5

* `count_odd_upper`: `#{n ∈ (X,2X] odd, n mod P ∈ S} ≤ |S|(X/(2P) + 1)` (`P` odd);
* `failure_R_le`: for an odd failure `n`, `R(n) = Σ_a Λ(n − s(a))` only sees higher prime powers;
  `sum_failures_R_le`: `Σ_{n ∈ F_k(X)} R(n) ≤ N·log(2X)(√(2X)+1)(log₂(2X)+1)`;
* box facts: `fixedShift ≤ X/4`.
-/

open Finset Filter Real

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

/-- odd `n` in a fixed class modulo odd `P`: at most `X/(2P) + 1` of them in `(X, 2X]` -/
lemma count_class_upper (P : ℕ) (hP : Odd P) (r : ZMod P) (X : ℕ) :
    (((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r)).card : ℝ) ≤ (X : ℝ) / (2 * P) + 1 := by
  haveI : NeZero P := ⟨by rintro rfl; simp at hP⟩
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set v := if Odd r.val then r.val else r.val + P
  have hvodd : Odd v := by
    simp only [v]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd hP
  have hvr : ((v : ℕ) : ZMod P) = r := by
    simp only [v]; split_ifs
    · exact ZMod.natCast_zmod_val r
    · push_cast; rw [ZMod.natCast_self, add_zero]; exact ZMod.natCast_zmod_val r
  have hcop : Nat.Coprime 2 P := (Nat.coprime_two_left).mpr hP
  have hset : (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r) =
      (Ioc X (2 * X)).filter (fun n : ℕ => n ≡ v [MOD 2 * P]) := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, hodd, hr⟩
      refine ⟨hn, ?_⟩
      have h2 : n ≡ v [MOD 2] := by rw [Nat.ModEq, Nat.odd_iff.mp hodd, Nat.odd_iff.mp hvodd]
      have hP' : n ≡ v [MOD P] := by rw [← ZMod.natCast_eq_natCast_iff, hr, hvr]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hP'⟩
    · rintro ⟨hn, hm⟩
      refine ⟨hn, ?_, ?_⟩
      · have h2 : n ≡ v [MOD 2] := Nat.ModEq.of_mul_right P hm
        rw [Nat.odd_iff]; rw [Nat.ModEq] at h2; rw [h2]; exact Nat.odd_iff.mp hvodd
      · have hP' : n ≡ v [MOD P] := Nat.ModEq.of_mul_left 2 hm
        rw [← hvr]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hP'
  rw [hset]
  have hc := Nat.Ioc_filter_modEq_card X (2 * X) (show 0 < 2 * P by positivity) v
  have hcR : (((Ioc X (2 * X)).filter (fun n : ℕ => n ≡ v [MOD 2 * P])).card : ℝ) =
      ((max (⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) 0 : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hc
    rw [← this]; push_cast; rfl
  rw [hcR]
  have hX0 : (0:ℝ) ≤ (X : ℝ) / (2 * P) := by positivity
  have h1 : (((⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) : ℤ) : ℝ) ≤
      (X : ℝ) / (2 * P) + 1 := by
    have ha := Int.floor_le (((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ))
    have hb := Int.lt_floor_add_one (((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ))
    have hq : (((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)) - (((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)) =
        (X : ℚ) / (2 * P) := by push_cast; field_simp; ring
    have : ((⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ : ℤ) : ℚ) ≤
        (X : ℚ) / (2 * P) + 1 := by
      push_cast at ha hb hq ⊢; linarith
    have := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at this ⊢
    linarith
  rcases le_total (⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) 0 with h | h
  · rw [max_eq_right h]; push_cast; linarith
  · rw [max_eq_left h]; exact h1

/-- **P3**: odd `n ∈ (X, 2X]` in a set `S` of classes modulo odd `P` -/
lemma count_odd_upper (P : ℕ) (hP : Odd P) (S : Finset (ZMod P)) (X : ℕ) :
    (((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) ∈ S)).card : ℝ) ≤
      S.card * ((X : ℝ) / (2 * P) + 1) := by
  rw [card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod P)) (t := S)
    (fun n hn => by rw [Finset.mem_coe, mem_filter] at hn; exact hn.2.2)]
  push_cast
  calc ∑ r ∈ S, ((((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) ∈ S)).filter
        (fun n : ℕ => (n : ZMod P) = r)).card : ℝ)
      ≤ ∑ _r ∈ S, ((X : ℝ) / (2 * P) + 1) := ?_
    _ = S.card * ((X : ℝ) / (2 * P) + 1) := by rw [sum_const, nsmul_eq_mul]
  apply sum_le_sum
  intro r hr
  have : ((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) ∈ S)).filter (fun n : ℕ => (n : ZMod P) = r) =
      (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r) := by
    ext n; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2, h4 ▸ hr⟩, h4⟩
  rw [this]; exact count_class_upper P hP r X

/-- the box: `s(a) ≤ k·2^L` -/
lemma fixedShift_le (k L : ℕ) (a : Fin k → Fin L) : Erdos10.E1.fixedShift k L a ≤ k * 2 ^ L := by
  unfold Erdos10.E1.fixedShift
  calc ∑ i, 2 ^ ((a i : ℕ) + 1) ≤ ∑ _i : Fin k, 2 ^ L :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (by have := (a i).isLt; omega)
    _ = k * 2 ^ L := by simp

/-- `4k·2^L ≤ X` for `L = ⌊log₂(X/(4k))⌋` and `X ≥ 4k` -/
lemma box_le (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) :
    4 * (k * 2 ^ Erdos10.E1.exponentBoxLength k X) ≤ X := by
  unfold Erdos10.E1.exponentBoxLength
  have h1 : 1 ≤ X / (4 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2 := Nat.pow_log_le_self 2 (show X / (4 * k) ≠ 0 by omega)
  have h3 : 4 * k * (X / (4 * k)) ≤ X := Nat.mul_div_le X (4 * k)
  calc 4 * (k * 2 ^ Nat.log 2 (X / (4 * k))) = 4 * k * 2 ^ Nat.log 2 (X / (4 * k)) := by ring
    _ ≤ 4 * k * (X / (4 * k)) := Nat.mul_le_mul_left _ h2
    _ ≤ X := h3

/-- higher prime powers: `hp(m) = Λ(m)·1_{m not prime}` -/
noncomputable def hp (m : ℕ) : ℝ := if m.Prime then 0 else vonMangoldt m

lemma hp_nonneg (m : ℕ) : 0 ≤ hp m := by
  unfold hp; split_ifs
  · exact le_refl _
  · exact vonMangoldt_nonneg

/-- `Σ_{m ≤ Y} hp(m) ≤ log Y·(√Y + 1)(log₂ Y + 1)` -/
lemma sum_hp_le (Y : ℕ) :
    ∑ m ∈ Icc 1 Y, hp m ≤ Real.log Y * ((Nat.sqrt Y + 1) * (Nat.log 2 Y + 1)) := by
  set S := (Icc 1 Y).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have h1 : ∑ m ∈ Icc 1 Y, hp m = ∑ m ∈ S, vonMangoldt m := by
    rw [sum_filter]
    apply sum_congr rfl; intro m _
    unfold hp
    by_cases hpr : m.Prime
    · simp [hpr]
    · by_cases hpp : IsPrimePow m
      · simp [hpr, hpp]
      · simp [hpr, hpp, vonMangoldt_eq_zero_iff.mpr hpp]
  have hsub : S ⊆ ((range (Nat.sqrt Y + 1)) ×ˢ (range (Nat.log 2 Y + 1))).image (fun x => x.1 ^ x.2) := by
    intro m hm
    simp only [S, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmY⟩, hpp, hnp⟩ := hm
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    simp only [mem_image, mem_product, mem_range]
    refine ⟨(p, j), ⟨?_, ?_⟩, rfl⟩
    · have : p ^ 2 ≤ Y := le_trans (Nat.pow_le_pow_right hp.pos hj2) hmY
      have := Nat.le_sqrt'.mpr this; omega
    · have : 2 ^ j ≤ Y := le_trans (Nat.pow_le_pow_left hp.two_le j) hmY
      have := Nat.le_log_of_pow_le (by norm_num) this; omega
  have hcard : (S.card : ℝ) ≤ (Nat.sqrt Y + 1) * (Nat.log 2 Y + 1) := by
    have := (card_le_card hsub).trans card_image_le
    rw [card_product, card_range, card_range] at this
    exact_mod_cast this
  rw [h1]
  calc ∑ m ∈ S, vonMangoldt m ≤ ∑ _m ∈ S, Real.log Y := by
        apply sum_le_sum; intro m hm
        simp only [S, mem_filter, mem_Icc] at hm
        refine vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2))
    _ = S.card * Real.log Y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt Y + 1) * (Nat.log 2 Y + 1) * Real.log Y := by
        apply mul_le_mul_of_nonneg_right hcard
        rcases Nat.eq_zero_or_pos Y with h | h
        · subst h; simp
        · exact Real.log_nonneg (by exact_mod_cast h)
    _ = _ := by ring

/-- `R(n) = Σ_a Λ(n − s(a))` -/
noncomputable def RR (k L n : ℕ) : ℝ := ∑ a : Fin k → Fin L, vonMangoldt (n - Erdos10.E1.fixedShift k L a)

/-- for an odd failure, every term of `R(n)` is a higher prime power -/
lemma failure_term_le (k L n : ℕ) (hn : ¬ Erdos10.E1.oddPrimeRepresented k n) (hodd : Odd n)
    (a : Fin k → Fin L) (hs : Erdos10.E1.fixedShift k L a ≤ n) :
    vonMangoldt (n - Erdos10.E1.fixedShift k L a) = hp (n - Erdos10.E1.fixedShift k L a) := by
  unfold hp
  split_ifs with hpr
  · exfalso; apply hn
    refine ⟨n - Erdos10.E1.fixedShift k L a, k, hpr, Nat.Odd.sub_even hs hodd (fixedShift_even k L a), le_rfl,
      fun i => (a i : ℕ) + 1, ?_⟩
    unfold Erdos10.E1.fixedShift at hs ⊢
    beta_reduce
    omega
  · rfl

lemma RR_failure_le (k L n : ℕ) (hn : ¬ Erdos10.E1.oddPrimeRepresented k n) (hodd : Odd n)
    (hs : ∀ a, Erdos10.E1.fixedShift k L a ≤ n) :
    RR k L n = ∑ a : Fin k → Fin L, hp (n - Erdos10.E1.fixedShift k L a) := by
  unfold RR; exact sum_congr rfl (fun a _ => failure_term_le k L n hn hodd a (hs a))

end E7.FL2
