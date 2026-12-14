import E3.MSPMixed
import E3.HUBridge

/-!
# Theorem 10.31 (MS♮), piece P_d: `MixedTail` from `BourgainChangCor45`

`mixedTail_of_BC : BourgainChangCor45 → MixedTail`.
-/

namespace E3

namespace MSP

open Finset E3.MS

lemma xS_eq_ite {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) :
    xS S t x = if (∀ q ∈ S, hit q t x) then 1 else 0 := by
  unfold xS hitI
  exact Finset.prod_boole

/-- The joint indicator via a common Chinese-remainder target. -/
lemma joint_ind {K : ℕ} (S J : Finset ℕ) (hSJ : Disjoint S J) (hP : ∀ q ∈ S ∪ J, q.Prime)
    (t tJ : ℕ → ℕ) :
    ∃ R : ℕ, ∀ x : Fin K → ℕ,
      xS S t x * xS J tJ x = (if (∑ i, 2 ^ x i) % ((∏ q ∈ S, q) * ∏ q ∈ J, q)
          = R % ((∏ q ∈ S, q) * ∏ q ∈ J, q) then 1 else 0) ∧
      xS S t x = (if (∑ i, 2 ^ x i) % (∏ q ∈ S, q) = R % (∏ q ∈ S, q) then 1 else 0) := by
  classical
  obtain ⟨R, hR⟩ := exists_crt_primes (S ∪ J) hP (fun q => if q ∈ S then t q else tJ q)
  refine ⟨R, fun x => ?_⟩
  have hSP : ∀ q ∈ S, q.Prime := fun q hq => hP q (mem_union_left _ hq)
  have hRS : ∀ q ∈ S, R % q = t q % q := by
    intro q hq; have := hR q (mem_union_left _ hq); simp only [hq, if_true] at this; exact this
  have hRJ : ∀ q ∈ J, R % q = tJ q % q := by
    intro q hq
    have := hR q (mem_union_right _ hq)
    have hqS : q ∉ S := fun h => Finset.disjoint_left.1 hSJ h hq
    simp only [hqS, if_false] at this; exact this
  have hxS : (∀ q ∈ S, hit q t x) ↔ (∑ i, 2 ^ x i) % (∏ q ∈ S, q) = R % (∏ q ∈ S, q) := by
    rw [← prod_primes_modEq_iff S hSP]
    unfold hit
    exact forall₂_congr (fun q hq => by rw [hRS q hq])
  have hxJ : ((∀ q ∈ S, hit q t x) ∧ (∀ q ∈ J, hit q tJ x)) ↔
      (∑ i, 2 ^ x i) % ((∏ q ∈ S, q) * ∏ q ∈ J, q) = R % ((∏ q ∈ S, q) * ∏ q ∈ J, q) := by
    rw [← prod_union hSJ, ← prod_primes_modEq_iff (S ∪ J) hP]
    unfold hit
    constructor
    · rintro ⟨h1, h2⟩ q hq
      rcases mem_union.1 hq with hq | hq
      · rw [h1 q hq, hRS q hq]
      · rw [h2 q hq, hRJ q hq]
    · intro h
      exact ⟨fun q hq => by rw [h q (mem_union_left _ hq), hRS q hq],
        fun q hq => by rw [h q (mem_union_right _ hq), hRJ q hq]⟩
  refine ⟨?_, ?_⟩
  · rw [xS_eq_ite, xS_eq_ite]
    by_cases h1 : ∀ q ∈ S, hit q t x
    · by_cases h2 : ∀ q ∈ J, hit q tJ x
      · rw [if_pos h1, if_pos h2, if_pos (hxJ.1 ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hxJ.2 h).2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hxJ.2 h).1), zero_mul]
  · rw [xS_eq_ite]
    by_cases h1 : ∀ q ∈ S, hit q t x
    · rw [if_pos h1, if_pos (hxS.1 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hxS.2 h))]

lemma sum_ite_eq_card {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ s, (if P x then (1 : ℝ) else 0) = ((s.filter P).card : ℝ) := by
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

/-- Progression sums as sums over `range`. -/
lemma sum_prog_eq (H L c : ℕ) (hL : 0 < L) (f : ℕ → ℂ) :
    ∑ a ∈ prog H L c, f a = ∑ t ∈ range (progLen H L c), f (c + L * t) := by
  unfold prog
  rw [sum_image (fun x _ y _ h => by
    have : L * x = L * y := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hL this)]

lemma card_prog_eq (H L c : ℕ) (hL : 0 < L) : (prog H L c).card = progLen H L c := card_prog H L c hL

/-! ## The count estimate on a product of progressions -/

theorem mixed_count (hBC : BourgainChangCor45) (a η ω : ℝ) (r : ℕ) (ha : 0 < a) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (H : ℕ) (S J : Finset ℕ) (K L : ℕ) (Mv cv : Fin K → ℕ) (R : ℕ),
      1 < H →
      (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ (ord2 q : ℝ) < (H : ℝ) ^ η) →
      (∀ p ∈ J, p.Prime ∧ p ≠ 2 ∧ (H : ℝ) ^ η ≤ ord2 p) →
      (∏ q ∈ S ∪ J, (q : ℝ)) ≤ (H : ℝ) ^ (a + 2 * r) →
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ)) ≤ (H : ℝ) ^ (η / 4) →
      (S.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (H : ℝ) ^ ω)).card ≤ B1 a ω → J.card ≤ r →
      (∀ j, 1 ≤ Mv j ∧ (Mv j : ℝ) ≤ (H : ℝ) ^ (η / 16)) → (∀ j, cv j < Mv j) →
      (∀ p ∈ J, ∀ j, (H : ℝ) ^ (15 * η / 16) ≤ progLen L (Mv j) (cv j)) →
      6 ≤ (H : ℝ) ^ (η * ε / 16) →
      |(((Fintype.piFinset (fun j => prog L (Mv j) (cv j))).filter
          (fun x => (∑ i, 2 ^ x i) % ((∏ q ∈ S, q) * ∏ q ∈ J, q) = R % ((∏ q ∈ S, q) * ∏ q ∈ J, q))).card : ℝ)
        - (((Fintype.piFinset (fun j => prog L (Mv j) (cv j))).filter
          (fun x => (∑ i, 2 ^ x i) % (∏ q ∈ S, q) = R % (∏ q ∈ S, q))).card : ℝ) / (∏ q ∈ J, q : ℕ)|
        ≤ ((H : ℝ) ^ (-(η * ε / 2))) ^ K * ∏ j, (progLen L (Mv j) (cv j) : ℝ) := by
  obtain ⟨ε, hε, hε2, hcb⟩ := coord_bound hBC a η ω r ha hη
  refine ⟨ε, hε, hε2, fun H S J K L Mv cv R hH hS hJ hN hsmall hlarge hJr hMv hcv hlen h6 => ?_⟩
  have hδ := deltaP_pos (a := a) (ω := ω) r ha hη
  have hS0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hS q hq).1.ne_zero)
  have hJ0 : (∏ q ∈ J, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hJ q hq).1.ne_zero)
  have hdisj : Disjoint S J := by
    rw [Finset.disjoint_left]; intro q hqS hqJ
    have h1 := (hS q hqS).2.2; have h2 := (hJ q hqJ).2.2; linarith
  have hNU : (∏ q ∈ S, q) * ∏ q ∈ J, q = ∏ q ∈ S ∪ J, q := (prod_union hdisj).symm
  have hβ0 : (0 : ℝ) ≤ ((H : ℝ) ^ (-(η * ε / 2))) ^ K * ∏ j, (progLen L (Mv j) (cv j) : ℝ) := by positivity
  apply count_split _ _ _ hS0 hJ0 R _ hβ0
  intro ξ _ hξ
  obtain ⟨p₀, hp₀J, hp₀ξ⟩ : ∃ p₀ ∈ J, ¬ p₀ ∣ ξ := by
    by_contra hcon; push_neg at hcon
    exact hξ (Finset.prod_primes_dvd ξ (fun p hp => (hJ p hp).1.prime) hcon)
  have hrhs : ((H : ℝ) ^ (-(η * ε / 2))) ^ K * ∏ j, (progLen L (Mv j) (cv j) : ℝ)
      = ∏ j, ((H : ℝ) ^ (-(η * ε / 2)) * (progLen L (Mv j) (cv j) : ℝ)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [hrhs]
  apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
  intro j _
  have hMj := hMv j
  rw [sum_prog_eq L (Mv j) (cv j) hMj.1]
  have hcast : ∀ t, eN ((∏ q ∈ S, q) * ∏ q ∈ J, q) ((ξ : ℤ) * 2 ^ (cv j + Mv j * t))
      = eN (∏ q ∈ S ∪ J, q) ((ξ * 2 ^ (cv j + Mv j * t) : ℕ) : ℤ) := by
    intro t; rw [hNU]; push_cast; rfl
  simp only [hcast]
  obtain ⟨T, k, mr, hT, hk1, hk, hmr, hbd⟩ := hcb H S J (Mv j) (cv j) (progLen L (Mv j) (cv j)) ξ hH hS hJ hN
    hsmall hlarge hJr hMj.1 hMj.2 ⟨p₀, hp₀J, hp₀ξ⟩
  refine hbd.trans ?_
  have := coord_numeric H (progLen L (Mv j) (cv j)) k T mr η ε (deltaP a η ω r) hη hε hε2 hδ hH
    (hlen p₀ hp₀J j) hT hk1 hk hmr h6
  linarith

/-! ## Auxiliary facts for the main theorem -/

lemma ord2_two : ord2 2 = 0 := by
  unfold ord2
  rw [orderOf_eq_zero_iff']
  intro n hn
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_pow hn.ne']
  decide

lemma card_large_le (a ω : ℝ) (hω : 0 < ω) (H : ℕ) (hH : 1 < H) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 ≤ q)
    (hprod : (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a) :
    (S.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (H : ℝ) ^ ω)).card ≤ B1 a ω := by
  set F := S.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (H : ℝ) ^ ω)
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have h1 : ((H : ℝ) ^ ω) ^ F.card ≤ ∏ q ∈ F, (q : ℝ) := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro q hq; exact le_of_lt (not_le.1 (mem_filter.1 hq).2)
  have h2 : ∏ q ∈ F, (q : ℝ) ≤ ∏ q ∈ S, (q : ℝ) := by
    have hFS : F ⊆ S := filter_subset _ S
    rw [← prod_sdiff hFS]
    have h1' : (1 : ℝ) ≤ ∏ q ∈ S \ F, (q : ℝ) := by
      calc (1 : ℝ) = ∏ q ∈ S \ F, (1 : ℝ) := by simp
        _ ≤ ∏ q ∈ S \ F, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun q hq => by exact_mod_cast hS q (mem_sdiff.1 hq).1)
    have : 0 ≤ ∏ q ∈ F, (q : ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    nlinarith
  have h3 : (H : ℝ) ^ (ω * F.card) ≤ (H : ℝ) ^ a := by
    rw [Real.rpow_mul hH0.le, Real.rpow_natCast]; exact h1.trans (h2.trans hprod)
  have h4 : ω * F.card ≤ a := (Real.rpow_le_rpow_left_iff hH1).1 h3
  apply Nat.le_floor
  rw [le_div_iff₀ hω]; linarith

lemma prod_tail_le (A₁ : ℝ) (H r : ℕ) (hA : A₁ ≤ H) (hH : 1 ≤ H) (J : Finset ℕ) (hJr : J.card ≤ r)
    (hJ : ∀ p ∈ J, (p : ℝ) ≤ A₁ * H) : (∏ p ∈ J, (p : ℝ)) ≤ (H : ℝ) ^ (2 * (r : ℝ)) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h1 : (∏ p ∈ J, (p : ℝ)) ≤ ((H : ℝ) ^ 2) ^ J.card := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro p hp
    calc (p : ℝ) ≤ A₁ * H := hJ p hp
      _ ≤ (H : ℝ) * H := mul_le_mul_of_nonneg_right hA (by linarith)
      _ = (H : ℝ) ^ 2 := by ring
  refine h1.trans ?_
  rw [← pow_mul, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hH1
  push_cast
  have : (J.card : ℝ) ≤ r := by exact_mod_cast hJr
  linarith

lemma progLen_box_ge (H M c : ℕ) (η : ℝ) (hη : 0 < η) (hη16 : η < 1 / 16) (hH : 4 ≤ H) (hc : c < M)
    (hM1 : 1 ≤ M) (hM : (M : ℝ) ≤ (H : ℝ) ^ (η / 16)) :
    (H : ℝ) ^ (15 * η / 16) ≤ progLen H M c := by
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hH0 : (0 : ℝ) < H := by linarith
  have h1 : ((H / M : ℕ) : ℝ) ≤ progLen H M c := by exact_mod_cast progLen_ge H M c hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM1
  have h2 : (H : ℝ) / M - 1 ≤ ((H / M : ℕ) : ℝ) := by
    have := Nat.div_add_mod H M
    have hm : H % M < M := Nat.mod_lt _ (by omega)
    have e : (H : ℝ) = M * ((H / M : ℕ) : ℝ) + ((H % M : ℕ) : ℝ) := by exact_mod_cast this.symm
    have hm' : ((H % M : ℕ) : ℝ) < M := by exact_mod_cast hm
    rw [e, add_div, mul_div_cancel_left₀ _ hMr.ne']
    have : ((H % M : ℕ) : ℝ) / M < 1 := by rw [div_lt_one hMr]; exact hm'
    linarith
  have h3 : (H : ℝ) ^ (1 - η / 16) ≤ (H : ℝ) / M := by
    rw [le_div_iff₀ hMr]
    calc (H : ℝ) ^ (1 - η / 16) * M ≤ (H : ℝ) ^ (1 - η / 16) * (H : ℝ) ^ (η / 16) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = H := by rw [← Real.rpow_add hH0]; ring_nf; exact Real.rpow_one _
  have h4 : 2 * (H : ℝ) ^ (15 * η / 16) ≤ (H : ℝ) ^ (1 - η / 16) := by
    have e : (H : ℝ) ^ (1 - η / 16) = (H : ℝ) ^ (15 * η / 16) * (H : ℝ) ^ (1 - η) := by
      rw [← Real.rpow_add hH0]; ring_nf
    rw [e]
    have h5 : (2 : ℝ) ≤ (H : ℝ) ^ (1 - η) := by
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hH) (by norm_num)
        _ ≤ (H : ℝ) ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hH1.le (by linarith)
    have : 0 ≤ (H : ℝ) ^ (15 * η / 16) := by positivity
    nlinarith
  have h6 : (1 : ℝ) ≤ (H : ℝ) ^ (15 * η / 16) := Real.one_le_rpow hH1.le (by positivity)
  linarith

/-! ## The main theorem -/

lemma mean_bound (c1 c2 C NJr β : ℝ) (hC : 0 < C) (hNJ : 0 < NJr) (h : |c1 - c2 / NJr| ≤ β * C) :
    |c1 / C - c2 / C / NJr| ≤ β := by
  have e : c1 / C - c2 / C / NJr = (c1 - c2 / NJr) / C := by field_simp
  rw [e, abs_div, abs_of_pos hC, div_le_iff₀ hC]
  exact h

/-- **Theorem 10.31, piece P_d (`MixedTail`)**, from Bourgain–Chang's Corollary 4.5 (with its range;
period-reduced). -/
theorem mixedTail_of_BC (hBC : BourgainChangCor45) : MixedTail := by
  intro c' a b η ω hc' hc'3 ha ha2 hb hη hηab hω hωη r L₀
  have hη16 : η < 1 / 16 := by
    have : a / (4 * b) < 1 / 16 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨ε, hε, hε2, hmc⟩ := mixed_count hBC a η ω r ha hη
  set δ₀ := η * ε / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨⌈L₀ / δ₀⌉₊ + 1, fun K hK hKe => ⟨η / 16, by positivity, fun A₁ hA₁ => ?_⟩⟩
  refine ⟨max (max A₁ 4) ((6 : ℝ) ^ (16 / (η * ε))), fun H hH => ?_⟩
  intro Q S J t tJ Mv bv hQ hSQ hlev hJr hJ hMv
  have hK1 : 1 ≤ K := le_trans (by omega) hK
  have hHA : A₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH4 : (4 : ℝ) ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH4n : 4 ≤ H := by exact_mod_cast hH4
  have hH1 : 1 < H := by omega
  have hH1r : (1 : ℝ) < H := by exact_mod_cast hH1
  have hH0 : (0 : ℝ) < H := by linarith
  have h6 : 6 ≤ (H : ℝ) ^ (η * ε / 16) := by
    have hH6 : (6 : ℝ) ^ (16 / (η * ε)) ≤ H := le_trans (le_max_right _ _) hH
    calc (6 : ℝ) = ((6 : ℝ) ^ (16 / (η * ε))) ^ (η * ε / 16) := by
          rw [← Real.rpow_mul (by norm_num)]
          rw [show 16 / (η * ε) * (η * ε / 16) = 1 by field_simp]; simp
      _ ≤ (H : ℝ) ^ (η * ε / 16) := Real.rpow_le_rpow (by positivity) hH6 (by positivity)
  have hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ (ord2 q : ℝ) < (H : ℝ) ^ η := fun q hq =>
    ⟨(hQ q (hSQ hq)).1, (hQ q (hSQ hq)).2.1, (hQ q (hSQ hq)).2.2.2.1⟩
  have hJ' : ∀ p ∈ J, p.Prime ∧ p ≠ 2 ∧ (H : ℝ) ^ η ≤ ord2 p := by
    intro p hp
    refine ⟨(hJ p hp).1, ?_, (hJ p hp).2.2⟩
    rintro rfl
    have h1 := (hJ 2 hp).2.2
    rw [ord2_two] at h1
    have h2 : (0 : ℝ) < (H : ℝ) ^ η := by positivity
    push_cast at h1; linarith
  have hdisj : Disjoint S J := by
    rw [Finset.disjoint_left]; intro q hqS hqJ
    have h1 := (hS q hqS).2.2; have h2 := (hJ' q hqJ).2.2; linarith
  have hN : (∏ q ∈ S ∪ J, (q : ℝ)) ≤ (H : ℝ) ^ (a + 2 * r) := by
    rw [prod_union hdisj, Real.rpow_add hH0]
    exact mul_le_mul hlev.1 (prod_tail_le A₁ H r hHA (by omega) J hJr (fun p hp => (hJ p hp).2.1))
      (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
  have hlarge := card_large_le a ω hω H hH1 S (fun q hq => (hS q hq).1.one_le) hlev.1
  have hP : ∀ q ∈ S ∪ J, q.Prime := fun q hq => by
    rcases mem_union.1 hq with h | h
    · exact (hS q h).1
    · exact (hJ' q h).1
  obtain ⟨R, hR⟩ := joint_ind (K := K) S J hdisj hP t tJ
  have hKpow : ((H : ℝ) ^ (-(η * ε / 2))) ^ K ≤ (H : ℝ) ^ (-L₀) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
    apply Real.rpow_le_rpow_of_exponent_le hH1r.le
    have h1 : L₀ / δ₀ ≤ (K : ℝ) := by
      have := Nat.le_ceil (L₀ / δ₀)
      have hK' : ((⌈L₀ / δ₀⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (le_trans (Nat.le_succ _) hK)
      linarith
    rw [div_le_iff₀ hδ₀] at h1
    simp only [hδ₀def] at h1
    nlinarith
  have hNJ : NJ J = ((∏ q ∈ J, q : ℕ) : ℝ) := by unfold NJ; push_cast; rfl
  have hNJpos : (0 : ℝ) < ((∏ q ∈ J, q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun q hq => (hJ' q hq).1.pos)
  set cv : Fin K → ℕ := fun j => bv j % Mv j with hcvdef
  have hcv : ∀ j, cv j < Mv j := fun j => Nat.mod_lt _ (hMv j).1
  have hβ0 : (0 : ℝ) ≤ ((H : ℝ) ^ (-(η * ε / 2))) ^ K := by positivity
  constructor
  · intro hne
    have hcell := cellBox_eq_pi K H Mv bv (fun j => (hMv j).1)
    have hlen : ∀ p ∈ J, ∀ j, (H : ℝ) ^ (15 * η / 16) ≤ progLen H (Mv j) (cv j) := fun p _ j =>
      progLen_box_ge H (Mv j) (cv j) η hη hη16 hH4n (hcv j) (hMv j).1 (hMv j).2
    have hmain := hmc H S J K H Mv cv R hH1 hS hJ' hN hlev.2 hlarge hJr hMv hcv hlen h6
    unfold cellBoxMean
    rw [hcell, sum_congr rfl (fun x _ => (hR x).1), sum_congr rfl (fun x _ => (hR x).2),
      sum_ite_eq_card, sum_ite_eq_card, hNJ]
    have hC : ((Fintype.piFinset (fun j => prog H (Mv j) (cv j))).card : ℝ) = ∏ j, (progLen H (Mv j) (cv j) : ℝ) := by
      rw [Fintype.card_piFinset]; push_cast
      exact prod_congr rfl (fun j _ => by rw [card_prog _ _ _ (hMv j).1])
    have hCpos : (0 : ℝ) < ((Fintype.piFinset (fun j => prog H (Mv j) (cv j))).card : ℝ) := by
      rw [← hcell]; exact_mod_cast hne.card_pos
    refine (mean_bound _ _ _ _ _ hCpos hNJpos ?_).trans hKpow
    rw [hC]; exact hmain
  · intro M hM hMvM hne
    obtain ⟨c0, _⟩ := hne
    have hM0 : 0 < M := Fin.pos (c0 ⟨0, hK1⟩)
    have hlenM : ∀ j, progLen M (Mv j) (cv j) = M / Mv j := by
      intro j
      have h1 : M = (M / Mv j) * Mv j := (Nat.div_mul_cancel (hMvM j)).symm
      conv_lhs => rw [h1]
      exact HU.progLen_of_dvd _ _ _ (hMv j).1 (hcv j)
    have hlen : ∀ p ∈ J, ∀ j, (H : ℝ) ^ (15 * η / 16) ≤ progLen M (Mv j) (cv j) := by
      intro p hp j
      rw [hlenM j]
      have hdvd : ord2 p ∣ M := (Finset.dvd_lcm (mem_union_right S hp)).trans hM
      set n := M / Mv j with hn
      have hMn : M = Mv j * n := (Nat.mul_div_cancel' (hMvM j)).symm
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · rw [h, mul_zero] at hMn; omega
        · exact h
      have h1 : ord2 p ≤ Mv j * n := hMn ▸ Nat.le_of_dvd hM0 hdvd
      have h2 : (H : ℝ) ^ η ≤ (Mv j : ℝ) * n := le_trans (hJ' p hp).2.2 (by exact_mod_cast h1)
      have hMr : (0 : ℝ) < Mv j := by exact_mod_cast (hMv j).1
      have h3 : (H : ℝ) ^ (15 * η / 16) * (H : ℝ) ^ (η / 16) = (H : ℝ) ^ η := by
        rw [← Real.rpow_add hH0]; ring_nf
      have h4 : (H : ℝ) ^ (15 * η / 16) * (Mv j : ℝ) ≤ (H : ℝ) ^ (15 * η / 16) * (H : ℝ) ^ (η / 16) :=
        mul_le_mul_of_nonneg_left (hMv j).2 (by positivity)
      by_contra hcon
      push_neg at hcon
      have : (Mv j : ℝ) * n < (Mv j : ℝ) * (H : ℝ) ^ (15 * η / 16) := mul_lt_mul_of_pos_left hcon hMr
      nlinarith
    have hmain := hmc H S J K M Mv cv R hH1 hS hJ' hN hlev.2 hlarge hJr hMv hcv hlen h6
    unfold cellCplxMean
    rw [cellCplx_sum_eq K M hM0 Mv bv (fun j => (hMv j).1) (fun x => xS S t x * xS J tJ x),
      cellCplx_sum_eq K M hM0 Mv bv (fun j => (hMv j).1) (xS S t),
      cellCplx_card_eq K M hM0 Mv bv (fun j => (hMv j).1),
      sum_congr rfl (fun x _ => (hR x).1), sum_congr rfl (fun x _ => (hR x).2),
      sum_ite_eq_card, sum_ite_eq_card, hNJ]
    have hC : ((Fintype.piFinset (fun j => prog M (Mv j) (bv j % Mv j))).card : ℝ) = ∏ j, (progLen M (Mv j) (cv j) : ℝ) := by
      rw [Fintype.card_piFinset]; push_cast
      exact prod_congr rfl (fun j _ => by rw [card_prog _ _ _ (hMv j).1])
    have hCpos : (0 : ℝ) < ((Fintype.piFinset (fun j => prog M (Mv j) (bv j % Mv j))).card : ℝ) := by
      rw [hC]
      apply prod_pos; intro j _
      rw [hlenM j]
      have : 0 < M / Mv j := Nat.div_pos (Nat.le_of_dvd hM0 (hMvM j)) (hMv j).1
      exact_mod_cast this
    refine (mean_bound _ _ _ _ _ hCpos hNJpos ?_).trans hKpow
    rw [hC]; exact hmain

end MSP

end E3
