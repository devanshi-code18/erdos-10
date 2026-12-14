import E3.TROrbit
import E3.TRDefs
import E3.MSPMixed

/-!
# Theorem R, tail sieve: level of distribution over `j`

* `orderOf_two_pow_prod`: for a set `A` of odd primes, the order of `2^M` modulo `∏ A` is
  `lcm_{p∈A} t_p`.
* `level_box`: for a spread set `S` of odd primes (`∏ S ≤ J^{1/3}`), uniformly in `n` and `β`,
  `|∏S · Pr_j(∀ p ∈ S, p ∣ m) − 1| ≤ 2^K ∑_{∅≠A⊆S} (∏ A)^{1-δK}`.
* `level_fibre`: the same on a fibre `j ≡ r (mod t)` with `gcd(t, lcm t_S) = 1`.
-/

namespace E3

namespace R

open Finset Real E3.MSP

/-- `2^M` has order dividing `L` modulo `m` iff `m ∣ 2^{ML} − 1`. -/
lemma orderOf_two_pow_dvd_iff (m M L : ℕ) : orderOf (((2 ^ M : ℕ) : ℕ) : ZMod m) ∣ L ↔ m ∣ 2 ^ (M * L) - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  push_cast
  rw [← pow_mul]
  have := HU.two_pow_eq_one_iff m (M * L)
  exact this

lemma tR_eq_orderOf (M p : ℕ) (hM : M ≠ 0) : tR M p = orderOf (((2 ^ M : ℕ) : ℕ) : ZMod p) := by
  unfold tR; rw [orderOf_two_pow_cast p M hM]

/-- The order of `2^M` modulo a squarefree product of odd primes. -/
lemma orderOf_two_pow_prod (M : ℕ) (hM : M ≠ 0) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    orderOf (((2 ^ M : ℕ) : ℕ) : ZMod (∏ p ∈ A, p)) = A.lcm (tR M) := by
  apply Nat.dvd_antisymm
  · rw [orderOf_two_pow_dvd_iff]
    apply Finset.prod_primes_dvd _ (fun p hp => (hA p hp).prime)
    intro p hp
    rw [← orderOf_two_pow_dvd_iff, ← tR_eq_orderOf M p hM]
    exact Finset.dvd_lcm hp
  · apply Finset.lcm_dvd
    intro p hp
    rw [tR_eq_orderOf M p hM, orderOf_two_pow_dvd_iff]
    have h1 : p ∣ ∏ q ∈ A, q := Finset.dvd_prod_of_mem _ hp
    exact h1.trans ((orderOf_two_pow_dvd_iff _ _ _).1 (dvd_refl _))

lemma hits_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {K : ℕ} (n M : ℕ) (β j : Fin K → ℕ) :
    (∀ p ∈ S, hitR p n M β j) ↔
      (∑ i, 2 ^ (β i + 1 + M * j i)) % (∏ p ∈ S, p) = n % (∏ p ∈ S, p) := by
  unfold hitR
  exact prod_primes_modEq_iff S hS _ _

open Classical in
/-- The hit count over the box as a count over progressions of exponents. -/
lemma count_box_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K M J n : ℕ) (hM : 0 < M) (β : Fin K → ℕ) :
    ((box K J).filter (fun j => ∀ p ∈ S, hitR p n M β j)).card
      = ((Fintype.piFinset (fun i => (range J).image (fun j => (β i + 1) + M * j))).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ p ∈ S, p) = n % (∏ p ∈ S, p))).card := by
  classical
  apply Finset.card_bij (fun j _ => fun i => (β i + 1) + M * j i)
  · intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨?_, (hits_iff S hS n M β j).1 hj.2⟩
    rw [Fintype.mem_piFinset]
    intro i
    have := Fintype.mem_piFinset.1 hj.1 i
    exact mem_image.2 ⟨j i, this, rfl⟩
  · intro j₁ _ j₂ _ h
    funext i
    have := congrFun h i
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  · intro a ha
    rw [mem_filter, Fintype.mem_piFinset] at ha
    have hex : ∀ i, ∃ j, j < J ∧ (β i + 1) + M * j = a i := by
      intro i
      obtain ⟨j, hj, hja⟩ := mem_image.1 (ha.1 i)
      exact ⟨j, mem_range.1 hj, hja⟩
    choose jf hjf using hex
    refine ⟨jf, ?_, funext fun i => (hjf i).2⟩
    rw [mem_filter]
    refine ⟨Fintype.mem_piFinset.2 (fun i => mem_range.2 (hjf i).1), ?_⟩
    rw [hits_iff S hS n M β jf]
    rw [show (∑ i, 2 ^ (β i + 1 + M * jf i)) = ∑ i, 2 ^ a i from
      sum_congr rfl (fun i _ => by rw [(hjf i).2])]
    exact ha.2

lemma rpow_one_sub_mul (m δ : ℝ) (K : ℕ) (hm : 0 < m) :
    m * (m ^ (-δ)) ^ K = m ^ (1 - δ * K) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, show (1 : ℝ) - δ * K = 1 + (-δ * K) by ring,
    Real.rpow_add hm, Real.rpow_one]

open Classical in
/-- **Level of distribution over `j` for spread sets.** -/
theorem level_box (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (K M J n : ℕ) (β : Fin K → ℕ) (S : Finset ℕ), 0 < M → 1 ≤ J →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) → spreadR M ε S → ((∏ p ∈ S, p : ℕ) : ℝ) ^ 3 ≤ J →
      |((∏ p ∈ S, p : ℕ) : ℝ) * probJ J (fun j => ∀ p ∈ S, hitR p n M β j) - 1|
        ≤ 2 ^ K * ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - δ * K) := by
  classical
  obtain ⟨δ₀, hδ₀, hcl⟩ := count_levelV hB (ε / 2) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun K M J n β S hM hJ hS hspread hNJ => ?_⟩
  set δ := min δ₀ 1 with hδ
  have hSP : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  set N := ∏ p ∈ S, p with hN
  have hNpos : 0 < N := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  -- Bourgain hypothesis
  have hord : ∀ A ⊆ S, A.Nonempty → ((∏ q ∈ A, q : ℕ) : ℝ) ^ (ε / 2) < orderOf (((2 ^ M : ℕ) : ℕ) : ZMod (∏ q ∈ A, q)) := by
    intro A hA hAne
    rw [orderOf_two_pow_prod M hM.ne' A (fun p hp => hSP p (hA hp))]
    have h1 := hspread A hA hAne
    have hm1 : (1 : ℝ) < ((∏ q ∈ A, q : ℕ) : ℝ) := by
      obtain ⟨a, ha⟩ := hAne
      have h2 : a ∣ ∏ q ∈ A, q := Finset.dvd_prod_of_mem _ ha
      have h3 : 1 < a := (hS a (hA ha)).1.one_lt
      have h4 : a ≤ ∏ q ∈ A, q := Nat.le_of_dvd (Finset.prod_pos (fun p hp => (hS p (hA hp)).1.pos)) h2
      exact_mod_cast (show 1 < ∏ q ∈ A, q by omega)
    calc ((∏ q ∈ A, q : ℕ) : ℝ) ^ (ε / 2) < ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε :=
          Real.rpow_lt_rpow_of_exponent_lt hm1 (by linarith)
      _ ≤ _ := h1
  have hc := hcl S K M n (fun _ => J) (fun i => β i + 1) hS hM hord
  rw [← count_box_eq S hSP K M J n hM β] at hc
  simp only [prod_const, card_univ, Fintype.card_fin] at hc
  -- normalize
  have hJK : (0 : ℝ) < (J : ℝ) ^ K := by positivity
  have hprob : probJ J (fun j => ∀ p ∈ S, hitR p n M β j)
      = (((box K J).filter (fun j => ∀ p ∈ S, hitR p n M β j)).card : ℝ) / (J : ℝ) ^ K := rfl
  rw [hprob]
  have e1 : (N : ℝ) * ((((box K J).filter (fun j => ∀ p ∈ S, hitR p n M β j)).card : ℝ) / (J : ℝ) ^ K) - 1
      = ((N : ℝ) * (((box K J).filter (fun j => ∀ p ∈ S, hitR p n M β j)).card : ℝ) - (J : ℝ) ^ K) / (J : ℝ) ^ K := by
    field_simp
  rw [e1, abs_div, abs_of_pos hJK, div_le_iff₀ hJK]
  refine hc.trans ?_
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro A hA
  have hAS : A ⊆ S := mem_powerset.1 (mem_filter.1 hA).1
  have hAne := (mem_filter.1 hA).2
  set m : ℝ := ((∏ q ∈ A, q : ℕ) : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < ∏ q ∈ A, q := Finset.prod_pos (fun p hp => (hS p (hAS hp)).1.pos)
    rw [hm]; exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmN : m ≤ N := by
    rw [hm]
    exact_mod_cast Nat.le_of_dvd hNpos (Finset.prod_dvd_prod_of_subset _ _ _ hAS)
  -- `J m^{-δ₀} + m ≤ 2 J m^{-δ}`
  have hmJ : m ^ 3 ≤ J := le_trans (pow_le_pow_left₀ hm0.le hmN 3) hNJ
  have hδle : m ^ (-δ₀) ≤ m ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hm1 (by
    have := min_le_left δ₀ 1; linarith)
  have hmle : m ≤ J * m ^ (-δ) := by
    have h1 : m ^ (-δ) ≥ m ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm1 (by
      have := min_le_right δ₀ 1; linarith)
    have h2 : m * m ≤ J * m ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      rw [← div_eq_mul_inv, le_div_iff₀ hm0]
      have : m * m * m = m ^ 3 := by ring
      linarith
    have h3 : m ≤ m * m := by nlinarith
    calc m ≤ m * m := h3
      _ ≤ J * m ^ (-(1 : ℝ)) := h2
      _ ≤ J * m ^ (-δ) := mul_le_mul_of_nonneg_left h1 hJ0.le
  have hterm : (J : ℝ) * m ^ (-δ₀) + m ≤ 2 * (J * m ^ (-δ)) := by
    have := mul_le_mul_of_nonneg_left hδle hJ0.le
    linarith
  have hpow : ((J : ℝ) * m ^ (-δ₀) + m) ^ K ≤ (2 * (J * m ^ (-δ))) ^ K :=
    pow_le_pow_left₀ (by positivity) hterm K
  calc m * ((J : ℝ) * m ^ (-δ₀) + m) ^ K ≤ m * (2 * (J * m ^ (-δ))) ^ K :=
        mul_le_mul_of_nonneg_left hpow hm0.le
    _ = 2 ^ K * (m * (m ^ (-δ)) ^ K) * (J : ℝ) ^ K := by ring
    _ = 2 ^ K * m ^ (1 - δ * K) * (J : ℝ) ^ K := by rw [rpow_one_sub_mul m δ K hm0]

open Classical in
/-- The hit count over a cell `j ≡ r (mod t)` as a count over progressions of exponents. -/
lemma count_cell_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K M J n t : ℕ) (hM : 0 < M) (ht : 0 < t)
    (β r : Fin K → ℕ) (hr : ∀ i, r i < t) :
    ((E3.MS.cellBox K J (fun _ => t) r).filter (fun j => ∀ p ∈ S, hitR p n M β j)).card
      = ((Fintype.piFinset (fun i => (range (progLen J t (r i))).image
            (fun u => (β i + 1 + M * r i) + (M * t) * u))).filter
          (fun a => (∑ i, 2 ^ a i) % (∏ p ∈ S, p) = n % (∏ p ∈ S, p))).card := by
  classical
  rw [E3.MSP.cellBox_eq_pi K J (fun _ => t) r (fun _ => ht)]
  apply Finset.card_bij (fun j _ => fun i => (β i + 1) + M * j i)
  · intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨?_, (hits_iff S hS n M β j).1 hj.2⟩
    rw [Fintype.mem_piFinset]
    intro i
    have := Fintype.mem_piFinset.1 hj.1 i
    simp only [Nat.mod_eq_of_lt (hr i)] at this
    unfold prog at this
    obtain ⟨u, hu, hju⟩ := mem_image.1 this
    refine mem_image.2 ⟨u, hu, ?_⟩
    rw [← hju]; ring
  · intro j₁ _ j₂ _ h
    funext i
    have := congrFun h i
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  · intro a ha
    rw [mem_filter, Fintype.mem_piFinset] at ha
    have hex : ∀ i, ∃ u, u < progLen J t (r i) ∧ (β i + 1 + M * r i) + (M * t) * u = a i := by
      intro i
      obtain ⟨u, hu, hua⟩ := mem_image.1 (ha.1 i)
      exact ⟨u, mem_range.1 hu, hua⟩
    choose uf huf using hex
    refine ⟨fun i => r i + t * uf i, ?_, funext fun i => ?_⟩
    · rw [mem_filter]
      refine ⟨Fintype.mem_piFinset.2 (fun i => ?_), ?_⟩
      · simp only [Nat.mod_eq_of_lt (hr i)]
        unfold prog
        exact mem_image.2 ⟨uf i, mem_range.2 (huf i).1, rfl⟩
      · rw [hits_iff S hS n M β]
        rw [show (∑ i, 2 ^ (β i + 1 + M * (r i + t * uf i))) = ∑ i, 2 ^ a i from
          sum_congr rfl (fun i _ => by rw [← (huf i).2]; congr 1; ring)]
        exact ha.2
    · simp only; rw [← (huf i).2]; ring

lemma coprime_lcm_sub (t : ℕ) (S A : Finset ℕ) (f : ℕ → ℕ) (hA : A ⊆ S) (h : Nat.Coprime t (S.lcm f)) :
    Nat.Coprime t (A.lcm f) :=
  Nat.Coprime.coprime_dvd_right (Finset.lcm_mono hA) h

open Classical in
/-- **Level of distribution over `j` on a cell `j ≡ r (mod t)`**, for `t` coprime to `lcm t_S`. -/
theorem level_cell (hB : BourgainArbitrary) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (K M J n t : ℕ) (β r : Fin K → ℕ) (S : Finset ℕ), 0 < M → 0 < t →
      (∀ i, r i < t) → (∀ p ∈ S, p.Prime ∧ p ≠ 2) → spreadR M ε S → Nat.Coprime t (S.lcm (tR M)) →
      (∀ i, ((∏ p ∈ S, p : ℕ) : ℝ) ^ 3 ≤ progLen J t (r i)) →
      |((∏ p ∈ S, p : ℕ) : ℝ) * (((E3.MS.cellBox K J (fun _ => t) r).filter
            (fun j => ∀ p ∈ S, hitR p n M β j)).card : ℝ)
          - ((E3.MS.cellBox K J (fun _ => t) r).card : ℝ)|
        ≤ ((E3.MS.cellBox K J (fun _ => t) r).card : ℝ) *
          (2 ^ K * ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - δ * K)) := by
  classical
  obtain ⟨δ₀, hδ₀, hcl⟩ := count_levelV hB (ε / 2) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, min_le_right _ _, fun K M J n t β r S hM ht hr hS hspread hcop hNJ => ?_⟩
  set δ := min δ₀ 1 with hδ
  have hSP : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  set N := ∏ p ∈ S, p with hN
  have hNpos : 0 < N := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hMt : 0 < M * t := Nat.mul_pos hM ht
  have hord : ∀ A ⊆ S, A.Nonempty →
      ((∏ q ∈ A, q : ℕ) : ℝ) ^ (ε / 2) < orderOf (((2 ^ (M * t) : ℕ) : ℕ) : ZMod (∏ q ∈ A, q)) := by
    intro A hA hAne
    have hpow : (((2 ^ (M * t) : ℕ) : ℕ) : ZMod (∏ q ∈ A, q)) = ((((2 ^ M : ℕ) : ℕ) : ZMod (∏ q ∈ A, q))) ^ t := by
      push_cast; rw [pow_mul]
    rw [hpow, orderOf_pow' _ ht.ne', orderOf_two_pow_prod M hM.ne' A (fun p hp => hSP p (hA hp))]
    have hc : Nat.gcd (A.lcm (tR M)) t = 1 :=
      Nat.Coprime.symm (coprime_lcm_sub t S A (tR M) hA hcop)
    rw [hc, Nat.div_one]
    have h1 := hspread A hA hAne
    have hm1 : (1 : ℝ) < ((∏ q ∈ A, q : ℕ) : ℝ) := by
      obtain ⟨a, ha⟩ := hAne
      have h2 : a ∣ ∏ q ∈ A, q := Finset.dvd_prod_of_mem _ ha
      have h3 : 1 < a := (hS a (hA ha)).1.one_lt
      have h4 : a ≤ ∏ q ∈ A, q := Nat.le_of_dvd (Finset.prod_pos (fun p hp => (hS p (hA hp)).1.pos)) h2
      exact_mod_cast (show 1 < ∏ q ∈ A, q by omega)
    calc ((∏ q ∈ A, q : ℕ) : ℝ) ^ (ε / 2) < ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε :=
          Real.rpow_lt_rpow_of_exponent_lt hm1 (by linarith)
      _ ≤ _ := h1
  have hc := hcl S K (M * t) n (fun i => progLen J t (r i)) (fun i => β i + 1 + M * r i) hS hMt hord
  rw [← count_cell_eq S hSP K M J n t hM ht β r hr] at hc
  have hcard : ((E3.MS.cellBox K J (fun _ => t) r).card : ℝ) = ∏ i, (progLen J t (r i) : ℝ) := by
    rw [E3.MSP.cellBox_eq_pi K J (fun _ => t) r (fun _ => ht), Fintype.card_piFinset]
    push_cast
    exact prod_congr rfl (fun i _ => by rw [Nat.mod_eq_of_lt (hr i), card_prog _ _ _ ht])
  rw [hcard]
  refine hc.trans ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro A hA
  have hAS : A ⊆ S := mem_powerset.1 (mem_filter.1 hA).1
  set m : ℝ := ((∏ q ∈ A, q : ℕ) : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < ∏ q ∈ A, q := Finset.prod_pos (fun p hp => (hS p (hAS hp)).1.pos)
    rw [hm]; exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmN : m ≤ N := by
    rw [hm]
    exact_mod_cast Nat.le_of_dvd hNpos (Finset.prod_dvd_prod_of_subset _ _ _ hAS)
  have hδle : m ^ (-δ₀) ≤ m ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hm1 (by
    have := min_le_left δ₀ 1; linarith)
  have hterm : ∀ i, (progLen J t (r i) : ℝ) * m ^ (-δ₀) + m ≤ 2 * ((progLen J t (r i) : ℝ) * m ^ (-δ)) := by
    intro i
    set L : ℝ := (progLen J t (r i) : ℝ)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hmJ : m ^ 3 ≤ L := le_trans (pow_le_pow_left₀ hm0.le hmN 3) (hNJ i)
    have h1 : m ^ (-δ) ≥ m ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm1 (by
      have := min_le_right δ₀ 1; linarith)
    have h2 : m * m ≤ L * m ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hm0]
      have : m * m * m = m ^ 3 := by ring
      linarith
    have h3 : m ≤ m * m := by nlinarith
    have hmle : m ≤ L * m ^ (-δ) := by
      calc m ≤ m * m := h3
        _ ≤ L * m ^ (-(1 : ℝ)) := h2
        _ ≤ L * m ^ (-δ) := mul_le_mul_of_nonneg_left h1 hL0
    have := mul_le_mul_of_nonneg_left hδle hL0
    linarith
  have hprod : ∏ i, ((progLen J t (r i) : ℝ) * m ^ (-δ₀) + m) ≤ ∏ i, (2 * ((progLen J t (r i) : ℝ) * m ^ (-δ))) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hterm i)
  calc m * ∏ i, ((progLen J t (r i) : ℝ) * m ^ (-δ₀) + m) ≤ m * ∏ i, (2 * ((progLen J t (r i) : ℝ) * m ^ (-δ))) :=
        mul_le_mul_of_nonneg_left hprod hm0.le
    _ = (∏ i, (progLen J t (r i) : ℝ)) * (2 ^ K * (m * (m ^ (-δ)) ^ K)) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_fin]; ring
    _ = (∏ i, (progLen J t (r i) : ℝ)) * (2 ^ K * m ^ (1 - δ * K)) := by rw [rpow_one_sub_mul m δ K hm0]

end R

end E3
