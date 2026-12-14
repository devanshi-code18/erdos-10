import ErdosE0.Core

/-!
# Theorem 9.4: bounding the leaks

* domination constants `c_0 = |S_0|/|G_0|`, `c_j = 1/(1−δ_j)`; for an event depending on the blocks
  meeting `d(p)` the product is `≤ c_0 θ(d(p))`, `θ(d) = ∏_{q ∣ d, q > Q} (1 − q^{-1/4})⁻¹`;
* `sparse_leak`: `ν(A_p) ≤ c_0 θ(d) C_4 d^{-4}` for sparse `p`;
* `layer_leak`: `ν(bad_j) ≤ (δ(1−δ))⁻¹ c_0 (B_2 W² + B_1 (W/q + C_4 q^{-4} W))`,
  `W = ∑_{p ∈ layer j} θ(d(p))/p`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

/-- `θ(d) = ∏_{q ∣ d, q > Q} (1 − q^{-1/4})⁻¹`. -/
noncomputable def theta (Q d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors.filter (Q < ·), (1 - (q : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹

variable (P Pc Q K r) in
/-- Domination constants. -/
noncomputable def cdom (j : ℕ) : ℝ :=
  if j = 0 then ((S P Q K 0).card : ℝ) / (G0 P Pc Q K r).card else 1 / (1 - δ P Q j)

theorem cdom_ge_one (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty) (j : ℕ) : 1 ≤ cdom P Pc Q K r j := by
  unfold cdom
  split_ifs
  · have h0 : (0 : ℝ) < (G0 P Pc Q K r).card := by exact_mod_cast hG.card_pos
    rw [le_div_iff₀ h0, one_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · obtain ⟨h0, h1⟩ := δ_pos_lt (P := P) hQ j
    rw [le_div_iff₀ (by linarith)]; linarith

theorem κ_le_cdom (hQ : 16 ≤ Q) (j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) (v : Fin K → ZMod (bigM P)) :
    κ P Pc Q K r j h v ≤ cdom P Pc Q K r j := by
  unfold κ cdom
  split_ifs
  · exact le_rfl
  · have h0 : (0 : ℝ) ≤ ((S P Q K 0).card : ℝ) / (G0 P Pc Q K r).card := by positivity
    exact h0
  · obtain ⟨h0, h1⟩ := δ_pos_lt (P := P) hQ j
    exact layerKernel_le _ j _ h0 (by linarith) h v

theorem qOf_blockOf (hP : OddPrimes P) {q : ℕ} (hq : q.Prime) (hqM : q ∣ bigM P) (hQq : Q < q) :
    qOf P Q (blockOf P Q q) = q := by
  obtain ⟨hmem, hle⟩ := blockOf_spec (Q := Q) hP hq hqM
  have hne : blockOf P Q q ≠ 0 := by simp [blockOf, not_le.2 hQq]
  exact ((blockPrimes_succ hmem hne).1).symm

theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι} (h : s ⊆ t) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real _ _ (fun i hi => hf i (Finset.mem_sdiff.1 hi).1)
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (h hi))
  nlinarith

theorem prod_cdom_meets_ne_zero (hP : OddPrimes P) {p : ℕ} (hpP : p ∈ P) :
    ∏ i ∈ (meets P Q p).filter (fun i => ¬ i = 0), cdom P Pc Q K r i = theta Q (ordTwo p) := by
  unfold theta meets
  have himg : ((ordTwo p).primeFactors.image (blockOf P Q)).filter (fun i => ¬ i = 0) =
      ((ordTwo p).primeFactors.filter (Q < ·)).image (blockOf P Q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hne⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      by_contra hle; push_neg at hle
      exact hne (by simp [blockOf, hle])
    · rintro ⟨q, ⟨hq, hQq⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by simp [blockOf, not_le.2 hQq]⟩
  rw [himg, Finset.prod_image]
  · refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq1, hQq⟩ := Finset.mem_filter.1 hq
    have hqp := Nat.prime_of_mem_primeFactors hq1
    have hqM := (Nat.dvd_of_mem_primeFactors hq1).trans (ordTwo_dvd_bigM hpP)
    obtain ⟨hmem, hle⟩ := blockOf_spec (Q := Q) hP hqp hqM
    have hne : blockOf P Q q ≠ 0 := by simp [blockOf, not_le.2 hQq]
    unfold cdom δ
    rw [if_neg hne, if_pos ⟨Nat.one_le_iff_ne_zero.2 hne, hle⟩, qOf_blockOf hP hqp hqM hQq, one_div]
  · intro a ha b hb hab
    obtain ⟨ha1, hQa⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hQb⟩ := Finset.mem_filter.1 hb
    have hap := Nat.prime_of_mem_primeFactors ha1
    have hbp := Nat.prime_of_mem_primeFactors hb1
    have haM := (Nat.dvd_of_mem_primeFactors ha1).trans (ordTwo_dvd_bigM hpP)
    have hbM := (Nat.dvd_of_mem_primeFactors hb1).trans (ordTwo_dvd_bigM hpP)
    rw [← qOf_blockOf hP hap haM hQa, ← qOf_blockOf hP hbp hbM hQb]
    exact congrArg _ hab

/-- The domination product over the blocks meeting `d(p)`. -/
theorem prod_cdom_meets (hP : OddPrimes P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    {p : ℕ} (hpP : p ∈ P) (T : Finset ℕ) (hT : T ⊆ meets P Q p) :
    ∏ i ∈ T, cdom P Pc Q K r i ≤ cdom P Pc Q K r 0 * theta Q (ordTwo p) := by
  have hge := cdom_ge_one (r := r) (Pc := Pc) (K := K) (P := P) hQ hG
  have hd := two_le_ordTwo hP hpP
  -- first enlarge to all of `meets p`
  have h1 : ∏ i ∈ T, cdom P Pc Q K r i ≤ ∏ i ∈ meets P Q p, cdom P Pc Q K r i :=
    prod_le_prod_of_subset_real hT _ (fun i _ => hge i)
  refine h1.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (meets P Q p) (fun i => i = 0)]
  have h2 : ∏ i ∈ (meets P Q p).filter (fun i => i = 0), cdom P Pc Q K r i ≤ cdom P Pc Q K r 0 := by
    by_cases h0 : 0 ∈ meets P Q p
    · rw [show (meets P Q p).filter (fun i => i = 0) = {0} by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨h0, rfl⟩]
      simp
    · rw [show (meets P Q p).filter (fun i => i = 0) = ∅ by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hi rfl; exact h0 hi]
      simp only [Finset.prod_empty]; exact hge 0
  have h3 : ∏ i ∈ (meets P Q p).filter (fun i => ¬ i = 0), cdom P Pc Q K r i = theta Q (ordTwo p) := by
    unfold theta meets
    have himg : ((ordTwo p).primeFactors.image (blockOf P Q)).filter (fun i => ¬ i = 0) =
        ((ordTwo p).primeFactors.filter (Q < ·)).image (blockOf P Q) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hne⟩
        refine ⟨q, ⟨hq, ?_⟩, rfl⟩
        by_contra hle; push_neg at hle
        exact hne (by simp [blockOf, hle])
      · rintro ⟨q, ⟨hq, hQq⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by simp [blockOf, not_le.2 hQq]⟩
    rw [himg, Finset.prod_image]
    · refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨hq1, hQq⟩ := Finset.mem_filter.1 hq
      have hqp := Nat.prime_of_mem_primeFactors hq1
      have hqM := (Nat.dvd_of_mem_primeFactors hq1).trans (ordTwo_dvd_bigM hpP)
      obtain ⟨hmem, hle⟩ := blockOf_spec (Q := Q) hP hqp hqM
      have hne : blockOf P Q q ≠ 0 := by simp [blockOf, not_le.2 hQq]
      unfold cdom δ
      rw [if_neg hne, if_pos ⟨Nat.one_le_iff_ne_zero.2 hne, hle⟩, qOf_blockOf hP hqp hqM hQq, one_div]
    · intro a ha b hb hab
      obtain ⟨ha1, hQa⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hQb⟩ := Finset.mem_filter.1 hb
      have hap := Nat.prime_of_mem_primeFactors ha1
      have hbp := Nat.prime_of_mem_primeFactors hb1
      have haM := (Nat.dvd_of_mem_primeFactors ha1).trans (ordTwo_dvd_bigM hpP)
      have hbM := (Nat.dvd_of_mem_primeFactors hb1).trans (ordTwo_dvd_bigM hpP)
      rw [← qOf_blockOf hP hap haM hQa, ← qOf_blockOf hP hbp hbM hQb]
      exact congrArg _ hab
  rw [h3]
  have hθ : 0 ≤ theta Q (ordTwo p) := by
    unfold theta
    refine Finset.prod_nonneg fun q hq => inv_nonneg.2 ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).one_lt.le
    have : (q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
    linarith
  exact mul_le_mul_of_nonneg_right h2 hθ

end Erdos10.E0.Avoid

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

/-- The atom bound (Lemma 9.1, `A = 4`) at the fixed `K`. -/
def AtomAt (K : ℕ) (C4 : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≠ 2 → ∀ H : Subgroup (ZMod p)ˣ, 2 ≤ Nat.card H →
    ∀ (x : Fin K → (ZMod p)ˣ) (c : ZMod p),
      (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
          1 / p + C4 * (Nat.card H : ℝ) ^ (-(4 : ℝ)) ∧
        ((Nat.card H : ℝ) ^ (2 * (4 : ℝ) + 2) ≤ p →
          (cnt H (fun i => (x i : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤
            C4 * (Nat.card H : ℝ) ^ (-(4 : ℝ)))

theorem theta_nonneg (Q d : ℕ) : 0 ≤ theta Q d := by
  unfold theta
  refine Finset.prod_nonneg fun q hq => inv_nonneg.2 ?_
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).one_lt.le
  have : (q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
  linarith

theorem Ev_indicator_depOn (hP : OddPrimes P) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpP : p ∈ P) (n : ℕ) :
    DepOn (S P Q K) (meets P Q p) (fun ω : Fin n → Fin K → ZMod (bigM P) => if Ev r p ω then (1 : ℝ) else 0) := by
  intro ω hω ω' hω' hag
  simp only
  rw [if_congr (Ev_depOn hP hp2 hpP r hω hω' hag) rfl rfl]

/-- **Sparse leak**. -/
theorem sparse_leak (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    {C4 : ℝ} (hatom : AtomAt K C4) {p : ℕ} (hp : p ∈ sparseSet Pc Q) :
    Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (fun ω => if Ev r p ω then 1 else 0) ≤
      cdom P Pc Q K r 0 * theta Q (ordTwo p) * (C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) := by
  obtain ⟨hpPc, hnd, hns⟩ := Finset.mem_filter.1 hp
  have hpP := hPc hpPc
  haveI : Fact p.Prime := ⟨(hP p hpP).1⟩
  have hp2 := (hP p hpP).2
  have hκ := isKernel (r := r) (Pc := Pc) hQ hG
  have hS : ∀ j, (S P Q K j).Nonempty := fun j => S_nonempty j
  set N := nb P Q + 1
  have hdom := Enu_le_dom hκ hS (cdom P Pc Q K r) (fun j h _ v _ => κ_le_cdom hQ j h v) (meets P Q p) N
    (fun ω => if Ev r p ω then 1 else 0) (fun ω _ => by split_ifs <;> norm_num)
    (Ev_indicator_depOn hP hp2 hpP N)
  have hprod := prod_cdom_meets (r := r) (Pc := Pc) (K := K) hP hQ hG hpP ((meets P Q p).filter (· < N))
    (Finset.filter_subset _ _)
  obtain ⟨H, hH, hEU⟩ := U_Ev (Q := Q) (K := K) hP hp2 hpP r N
    (fun q hq hqd => by
      have := blockOf_le_topBlock (Q := Q) hP hpP hq hqd
      have := topBlock_le_nb (Q := Q) hP hpP
      omega)
  have hd2 := two_le_ordTwo hP hpP
  have hEU0 : 0 ≤ EU (S P Q K) N (fun ω => if Ev r p ω then (1 : ℝ) else 0) :=
    EU_nonneg _ _ (fun ω _ => by split_ifs <;> norm_num)
  have hspar : (Nat.card H : ℝ) ^ (2 * (4 : ℝ) + 2) ≤ p := by
    rw [hH]
    have : ¬ ((p : ℝ) < (ordTwo p : ℝ) ^ 10) := hnd
    push_neg at this
    rw [show (2 * (4 : ℝ) + 2) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact this
  have hat := (hatom p (Fact.out) hp2 H (by rw [hH]; exact hd2) (fun _ => 1) (r p)).2 hspar
  simp only [Units.val_one] at hat
  rw [hEU] at hdom hEU0
  rw [hH] at hat
  calc _ ≤ (∏ j ∈ (meets P Q p).filter (· < N), cdom P Pc Q K r j) *
        ((cnt H (fun _ : Fin K => (1 : ZMod p)) (r p) : ℝ) / (Nat.card H : ℝ) ^ K) := hdom
    _ ≤ (cdom P Pc Q K r 0 * theta Q (ordTwo p)) *
        ((cnt H (fun _ : Fin K => (1 : ZMod p)) (r p) : ℝ) / (Nat.card H : ℝ) ^ K) :=
        mul_le_mul_of_nonneg_right hprod hEU0
    _ ≤ _ := by
        rw [hH] at hEU0 ⊢
        apply mul_le_mul_of_nonneg_left hat
        exact mul_nonneg (le_trans zero_le_one (cdom_ge_one hQ hG 0)) (theta_nonneg Q _)

/-- The domination product over blocks meeting `d(p)` or `d(p')`: `c_0` appears once. -/
theorem prod_cdom_two (hP : OddPrimes P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    {p p' : ℕ} (hpP : p ∈ P) (hp'P : p' ∈ P) (T : Finset ℕ) (hT : T ⊆ meets P Q p ∪ meets P Q p') :
    ∏ i ∈ T, cdom P Pc Q K r i ≤
      cdom P Pc Q K r 0 * theta Q (ordTwo p) * theta Q (ordTwo p') := by
  have hge := cdom_ge_one (r := r) (Pc := Pc) (K := K) (P := P) hQ hG
  set A := (meets P Q p).filter (fun i => ¬ i = 0)
  set B := (meets P Q p').filter (fun i => ¬ i = 0)
  have hsub : T ⊆ insert 0 (A ∪ B) := by
    intro i hi
    by_cases h0 : i = 0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.1 (hT hi) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, h0⟩)
  have h1 := prod_le_prod_of_subset_real hsub (cdom P Pc Q K r) (fun i _ => hge i)
  have h0AB : (0 : ℕ) ∉ A ∪ B := by
    simp only [A, B, Finset.mem_union, Finset.mem_filter, not_true_eq_false, and_false, or_self,
      not_false_eq_true]
  rw [Finset.prod_insert h0AB] at h1
  have h2 : ∏ i ∈ A ∪ B, cdom P Pc Q K r i ≤ (∏ i ∈ A, cdom P Pc Q K r i) * ∏ i ∈ B, cdom P Pc Q K r i := by
    rw [← Finset.prod_union_inter]
    have : 1 ≤ ∏ i ∈ A ∩ B, cdom P Pc Q K r i := one_le_prod_real _ _ (fun i _ => hge i)
    have : 0 ≤ ∏ i ∈ A ∪ B, cdom P Pc Q K r i := Finset.prod_nonneg fun i _ => le_trans zero_le_one (hge i)
    nlinarith
  rw [prod_cdom_meets_ne_zero hP hpP] at h2
  rw [prod_cdom_meets_ne_zero hP hp'P] at h2
  have hc0 : 0 ≤ cdom P Pc Q K r 0 := le_trans zero_le_one (hge 0)
  calc ∏ i ∈ T, cdom P Pc Q K r i ≤ cdom P Pc Q K r 0 * ∏ i ∈ A ∪ B, cdom P Pc Q K r i := h1
    _ ≤ cdom P Pc Q K r 0 * (theta Q (ordTwo p) * theta Q (ordTwo p')) := mul_le_mul_of_nonneg_left h2 hc0
    _ = _ := by ring

end Erdos10.E0.Avoid
