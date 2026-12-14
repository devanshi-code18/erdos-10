import E3.MSnatPieces
import E3.HeadLowerBounds
import E3.HUIter

/-!
# Uniform cost of the head tests touched by middle blocks

Dense head primes are eventually at most `H`, so their reciprocal weights are bounded
by the touching-weight input. For sparse primes, grouping by order bounds the weight
on a block above `ℓ` by `1 / (ℓ * (ℓ - 1))` without any analytic input.
-/

namespace E3.MS

open Finset Real

/-- The dense/sparse head weight used in the mixed complete moments. -/
noncomputable def touchedHeadWeight (b : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5) then 1 / (p : ℝ) else (ord2 p : ℝ) ^ (-4 : ℝ)

theorem touchedHeadWeight_nonneg (b : ℝ) (p : ℕ) : 0 ≤ touchedHeadWeight b p := by
  unfold touchedHeadWeight
  split <;> positivity

/-- A fixed power of the head order cutoff is eventually at most `H`. -/
theorem head_cutoff_rpow_le_eventually {c' B : ℝ} (hc' : c' < 1) (hB : 0 ≤ B) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → 2 ≤ Real.log H ∧ (Z1 c' H) ^ B ≤ (H : ℝ) := by
  let L₀ : ℝ := max 2 (B ^ (1 / (1 - c')))
  refine ⟨Real.exp L₀, fun H hH => ?_⟩
  have hHpos : (0 : ℝ) < H := (Real.exp_pos L₀).trans_le hH
  have hL : L₀ ≤ Real.log H := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hH
  have hL2 : (2 : ℝ) ≤ Real.log H := (le_max_left _ _).trans hL
  have hLpos : 0 < Real.log H := by linarith
  have hgap : 0 < 1 - c' := sub_pos.mpr hc'
  have hpow : B ≤ Real.log H ^ (1 - c') := calc
    B = (B ^ (1 / (1 - c'))) ^ (1 - c') := by
      rw [← Real.rpow_mul hB, one_div, inv_mul_cancel₀ hgap.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) hgap.le
  refine ⟨hL2, ?_⟩
  calc (Z1 c' H) ^ B = Real.exp (Real.log H ^ c' * B) := by rw [Z1, Real.exp_mul]
    _ ≤ Real.exp (Real.log H ^ c' * Real.log H ^ (1 - c')) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = H := by
      rw [← Real.rpow_add hLpos, show c' + (1 - c') = 1 by ring, Real.rpow_one, Real.exp_log hHpos]

/-- A family of odd primes whose orders are divisible by `ℓ` has total inverse fourth-power
order weight at most `(1/ℓ)/(ℓ - 1)`. -/
theorem sparse_order_weight_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hdiv : ∀ p ∈ P, ℓ ∣ ord2 p) :
    (∑ p ∈ P, (ord2 p : ℝ) ^ (-4 : ℝ)) ≤ (1 / (ℓ : ℝ)) * (1 / ((ℓ : ℝ) - 1)) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hdge (d : ℕ) (hd : d ∈ P.image ord2) : ℓ ≤ d := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.le_of_dvd (ord2_pos' (hP p hp).1 (hP p hp).2) (hdiv p hp)
  rw [← Finset.sum_fiberwise_of_maps_to (g := ord2) (t := P.image ord2)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  calc
    _ = ∑ d ∈ P.image ord2, ((P.filter (fun p => ord2 p = d)).card : ℝ) * (d : ℝ) ^ (-4 : ℝ) := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ P.image ord2, (1 / (ℓ : ℝ)) * (1 / (d : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro d hd
      have hℓd : (ℓ : ℝ) ≤ d := by exact_mod_cast hdge d hd
      have hd0 := hℓpos.trans_le hℓd
      have hcard : ((P.filter (fun p => ord2 p = d)).card : ℝ) ≤ d := by
        exact_mod_cast card_ord_eq_le P hP d
      calc
        _ ≤ (d : ℝ) * (d : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / (d : ℝ)) * (1 / (d : ℝ) ^ 2) := by
          rw [Real.rpow_neg hd0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hℓpos hℓd) (by positivity)
    _ = (1 / (ℓ : ℝ)) * ∑ d ∈ P.image ord2, 1 / (d : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_sq_le _ ℓ hℓ hdge) (by positivity)

open Classical in
/-- Uniform dense and sparse bound for the head primes touching one block. -/
theorem touchedHead_block_weight_le {C X b : ℝ}
    (hTW : ∀ (ℓ : ℕ) (X : ℝ), ℓ.Prime → 3 ≤ X →
      ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p
        ≤ C * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1))
    (hX : 3 ≤ X) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hcut : ∀ p ∈ P, (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5) → (p : ℝ) ≤ X)
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), touchedHeadWeight b p) ≤
      (max C 0 * (1 + Real.log (Real.log X)) + 1) / ((ℓ : ℝ) - 1) := by
  let Pl := P.filter (fun p => ℓ ∣ ord2 p)
  let Dn := Pl.filter (fun p : ℕ => (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5))
  let Sp := Pl.filter (fun p : ℕ => ¬ (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5))
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hW : 0 ≤ 1 + Real.log (Real.log X) := by
    have hlog : (1 : ℝ) ≤ Real.log X := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    linarith [Real.log_nonneg hlog]
  have hsplit : (∑ p ∈ Pl, touchedHeadWeight b p) =
      (∑ p ∈ Dn, 1 / (p : ℝ)) + ∑ p ∈ Sp, (ord2 p : ℝ) ^ (-4 : ℝ) := by
    unfold touchedHeadWeight
    rw [Finset.sum_ite]
  have hdense : (∑ p ∈ Dn, 1 / (p : ℝ)) ≤ max C 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
    have hsubset : Dn ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1) := by
      intro p hp
      obtain ⟨hpPl, hden⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hpPl
      obtain ⟨hpp, hp2⟩ := hP p hpP
      refine Finset.mem_filter.mpr ⟨?_, hpp, HU.mod_eq_one_of_dvd_ord hpp hp2 hℓ.two_le hpd⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hcut p hpP hden)))
    calc
      _ ≤ ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
      _ ≤ C * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := hTW ℓ X hℓ hX
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hW) (by linarith)
  have hsparse : (∑ p ∈ Sp, (ord2 p : ℝ) ^ (-4 : ℝ)) ≤ 1 / ((ℓ : ℝ) - 1) := by
    have h := sparse_order_weight_le Sp
      (fun p hp => hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) ℓ hℓ.two_le
      (fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
    have hℓinv : 1 / (ℓ : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    calc
      _ ≤ (1 / (ℓ : ℝ)) * (1 / ((ℓ : ℝ) - 1)) := h
      _ ≤ 1 * (1 / ((ℓ : ℝ) - 1)) := mul_le_mul_of_nonneg_right hℓinv (by
        apply div_nonneg zero_le_one
        linarith)
      _ = _ := one_mul _
  change (∑ p ∈ Pl, touchedHeadWeight b p) ≤ _
  rw [hsplit]
  calc
    _ ≤ max C 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) :=
      add_le_add hdense hsparse
    _ = _ := by ring

open Classical in
/-- The head weight of all tests touched by a finite middle support is at most
`C * |S| * Δ`. No independence or level assumption on `S` is needed. -/
theorem touchedHead_weight_le (hTW : TouchWeight) {c' b η : ℝ}
    (hc' : c' < 1) (hb : 0 ≤ 4 * b + 5) (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ P₀ S : Finset ℕ,
      (∀ p ∈ P₀, IsHead c' H p) → (∀ q ∈ S, IsMid c' η b H q) →
      (∑ p ∈ P₀.filter (Touches (S.biUnion (Ival (Ycut H)))), touchedHeadWeight b p) ≤
        C * (S.card : ℝ) * Delta H := by
  obtain ⟨T, hT⟩ := hTW
  obtain ⟨H₀, hcut⟩ := head_cutoff_rpow_le_eventually hc' hb
  let A : ℝ := 2 * (max T 0 + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A * η / Real.log 2, by positivity, H₀, ?_⟩
  intro H hH P₀ S hhead hmid
  obtain ⟨hL2, hHZ⟩ := hcut H hH
  let L := Real.log (H : ℝ)
  let W := 1 + Real.log L
  let Y := Ycut H
  let I := S.biUnion (Ival Y)
  have hLtwo : 2 ≤ L := hL2
  have hL1 : 1 ≤ L := by linarith
  have hHpos : (0 : ℝ) < H := by
    by_contra! h
    have heq : (H : ℝ) = 0 := le_antisymm h (by positivity)
    rw [heq, Real.log_zero] at hL2
    norm_num at hL2
  have hH3 : (3 : ℝ) ≤ H := calc
    _ ≤ Real.exp 2 := by
      simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using Real.add_one_le_exp (2 : ℝ)
    _ ≤ Real.exp (Real.log H) := Real.exp_le_exp.mpr hL2
    _ = H := Real.exp_log hHpos
  have hW1 : 1 ≤ W := by dsimp [W]; linarith [Real.log_nonneg hL1]
  have hY2 : 2 ≤ Y := calc
    _ ≤ L := hLtwo
    _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hYpos : 0 < Y := by linarith
  have hpOrd (p : ℕ) (hp : p ∈ P₀) : p.Prime ∧ p ≠ 2 :=
    ⟨(hhead p hp).1, (hhead p hp).2.1⟩
  have hpCut (p : ℕ) (hp : p ∈ P₀) (hden : (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5)) :
      (p : ℝ) ≤ H :=
    hden.le.trans ((Real.rpow_le_rpow (by positivity) (hhead p hp).2.2 hb).trans hHZ)
  have hblock (ℓ : ℕ) (hℓ : ℓ ∈ I) :
      ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), touchedHeadWeight b p ≤ A * W / Y := by
    obtain ⟨q, _, hℓq⟩ := Finset.mem_biUnion.mp hℓ
    change ℓ ∈ (ord2 q).primeFactors.filter (fun p : ℕ => Y < (p : ℝ)) at hℓq
    obtain ⟨hℓq, hYℓ⟩ := Finset.mem_filter.mp hℓq
    have hprime := Nat.prime_of_mem_primeFactors hℓq
    have hdenom : 0 < (ℓ : ℝ) - 1 := by linarith
    calc
      _ ≤ (max T 0 * W + 1) / ((ℓ : ℝ) - 1) :=
        touchedHead_block_weight_le hT hH3 P₀ hpOrd hpCut ℓ hprime
      _ ≤ ((max T 0 + 1) * W) / ((ℓ : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith only [hW1]) hdenom.le
      _ ≤ ((max T 0 + 1) * W) / (Y / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = A * W / Y := by dsimp [A]; ring
  have hsingle (q : ℕ) (hq : q ∈ S) : ((Ival Y q).card : ℝ) ≤ η * L / Real.log 2 := by
    obtain ⟨hqPrime, hq2, _, hqsize, _⟩ := hmid q hq
    have hqpos := ord2_pos' hqPrime hq2
    have hqd : (0 : ℝ) < ord2 q := by exact_mod_cast hqpos
    calc
      _ ≤ Real.log (ord2 q) / Real.log 2 := HU.card_bigPrimes_le Y q hqpos.ne'
      _ ≤ η * L / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hlog2.le
        calc
          _ ≤ Real.log ((H : ℝ) ^ η) := Real.log_le_log hqd hqsize.le
          _ = η * L := Real.log_rpow hHpos η
  have hcard : (I.card : ℝ) ≤ (S.card : ℝ) * (η * L / Real.log 2) := calc
    _ ≤ ∑ q ∈ S, ((Ival Y q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := Ival Y))
    _ ≤ ∑ _q ∈ S, η * L / Real.log 2 := Finset.sum_le_sum hsingle
    _ = _ := by simp
  change (∑ p ∈ P₀.filter (Touches I), touchedHeadWeight b p) ≤
    A * η / Real.log 2 * (S.card : ℝ) * Delta H
  calc
    _ ≤ ∑ ℓ ∈ I, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), touchedHeadWeight b p :=
      E3.touch_sum_le P₀ I P₀ _ (touchedHeadWeight_nonneg b) Subset.rfl
    _ ≤ ∑ _ℓ ∈ I, A * W / Y := Finset.sum_le_sum hblock
    _ = (I.card : ℝ) * (A * W / Y) := by simp
    _ ≤ (S.card : ℝ) * (η * L / Real.log 2) * (A * W / Y) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by unfold Delta; dsimp [L, W, Y]; ring

end E3.MS
