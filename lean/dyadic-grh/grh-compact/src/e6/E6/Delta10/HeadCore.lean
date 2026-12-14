import E6.Delta10.HeadId
import D10Core

/-!
# Correctness of the executable head (`D10Core`)

* `ordC_eq`: `ordC d = ord_d(2)` for odd `d > 1`;
* `ecyc_eq`: `ecyc K d = E_K(d)` for odd `d > 1` (Kronecker substitution);
* `sqfreeC_iff`, `totC_eq`, `goodC_iff`, `sumProperDiv_eq`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-! ## The order of `2` -/

lemma two_pow_eq_one_iff {d : ℕ} (hd : 1 < d) (j : ℕ) :
    (2 : ZMod d) ^ j = 1 ↔ 2 ^ j % d = 1 := by
  have : ((2 ^ j : ℕ) : ZMod d) = (2 : ZMod d) ^ j := by push_cast; ring
  rw [← this, show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by simp, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hd]

lemma ordTwo_le {d : ℕ} (hd : Odd d) (hd1 : 1 < d) : ordTwo d ≤ d := by
  have : NeZero d := ⟨by omega⟩
  have hu := isUnit_two hd
  have h1 : ordTwo d = orderOf hu.unit := by
    rw [ordTwo, ← orderOf_units, IsUnit.unit_spec]
  rw [h1]
  calc orderOf hu.unit ≤ Fintype.card (ZMod d)ˣ := orderOf_le_card_univ
    _ ≤ Fintype.card (ZMod d) := Fintype.card_le_of_injective _ Units.val_injective
    _ = d := ZMod.card d

lemma ordC_go_eq {d : ℕ} (hd : Odd d) (hd1 : 1 < d) :
    ∀ fuel j, 1 ≤ j → j ≤ ordTwo d → ordTwo d + 1 ≤ j + fuel →
      ordC.go d fuel j (2 ^ j % d) = ordTwo d := by
  have : NeZero d := ⟨by omega⟩
  have hT := ordTwo_pos hd
  intro fuel
  induction fuel with
  | zero => intro j _ hj h; omega
  | succ fuel ih =>
    intro j hj1 hj h
    rw [ordC.go]
    split_ifs with hx
    · -- `2^j ≡ 1`, so `ord ≤ j`
      have : (2 : ZMod d) ^ j = 1 := (two_pow_eq_one_iff hd1 j).mpr hx
      have := orderOf_le_of_pow_eq_one (by omega) this
      unfold ordTwo at hj ⊢; omega
    · have hj' : j < ordTwo d := by
        rcases Nat.lt_or_ge j (ordTwo d) with h' | h'
        · exact h'
        · exfalso; apply hx
          have : j = ordTwo d := le_antisymm hj h'
          rw [this, ← two_pow_eq_one_iff hd1]
          exact pow_orderOf_eq_one _
      have e : 2 ^ j % d * 2 % d = 2 ^ (j + 1) % d := by
        rw [pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [e]
      exact ih (j + 1) (by omega) (by omega) (by omega)

theorem ordC_eq {d : ℕ} (hd : Odd d) (hd1 : 1 < d) : ordC d = ordTwo d := by
  unfold ordC
  have := ordC_go_eq hd hd1 d 1 le_rfl (ordTwo_pos hd) (by have := ordTwo_le hd hd1; omega)
  simpa using this


/-! ## Base-`2^w` arithmetic -/

lemma kronDC_eq (w : ℕ) (mem : Array Bool) : ∀ n lo, kronDC w mem n lo =
    ∑ r ∈ range n, if mem.getD (lo + r) false then 2 ^ (w * r) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo
    match n with
    | 0 => simp [kronDC]
    | 1 => rw [kronDC]; simp
    | n + 2 =>
      rw [kronDC]
      set h := (n + 2) / 2 with hh
      have h1 : h < n + 2 := by omega
      have h2 : n + 2 - h < n + 2 := by omega
      rw [ih h h1, ih (n + 2 - h) h2, Nat.shiftLeft_eq]
      have hsplit : n + 2 = h + (n + 2 - h) := by omega
      conv_rhs => rw [hsplit, sum_range_add]
      congr 1
      rw [sum_mul]
      refine sum_congr rfl (fun r _ => ?_)
      rw [add_assoc]
      split_ifs <;> simp [← pow_add, mul_add, add_comm]

lemma foldM_mod (m z : ℕ) : foldM m z % (2 ^ m - 1) = z % (2 ^ m - 1) := by
  unfold foldM
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ m ≡ 1 [MOD 2 ^ m - 1] := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    show 2 ^ m % (2 ^ m - 1) = 1 % (2 ^ m - 1)
    calc 2 ^ m % (2 ^ m - 1) = (1 + (2 ^ m - 1)) % (2 ^ m - 1) := by congr 1; omega
      _ = 1 % (2 ^ m - 1) := Nat.add_mod_right _ _
  have key : z % 2 ^ m + z / 2 ^ m ≡ z [MOD 2 ^ m - 1] := by
    conv_rhs => rw [← Nat.mod_add_div z (2 ^ m)]
    apply Nat.ModEq.add_left
    calc z / 2 ^ m = 1 * (z / 2 ^ m) := by ring
      _ ≡ 2 ^ m * (z / 2 ^ m) [MOD 2 ^ m - 1] := Nat.ModEq.mul_right _ h1.symm
  exact key

lemma mulM_mod (m x y : ℕ) : mulM m x y % (2 ^ m - 1) = (x * y) % (2 ^ m - 1) := by
  unfold mulM; rw [foldM_mod, foldM_mod]

lemma powM_mod (m x : ℕ) : ∀ k, powM m x k % (2 ^ m - 1) = x ^ k % (2 ^ m - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [powM]
    | k + 1 =>
      rw [powM]
      have hk : (k + 1) / 2 < k + 1 := by omega
      have IH := ih _ hk
      split_ifs with he
      · rw [mulM_mod, Nat.mul_mod, IH, ← Nat.mul_mod, ← pow_add]
        congr 2; omega
      · have h1 : mulM m (powM m x ((k + 1) / 2)) (powM m x ((k + 1) / 2))
            ≡ x ^ ((k + 1) / 2) * x ^ ((k + 1) / 2) [MOD 2 ^ m - 1] :=
          (mulM_mod _ _ _).trans (Nat.ModEq.mul IH IH)
        have h2 := (mulM_mod m (mulM m (powM m x ((k + 1) / 2)) (powM m x ((k + 1) / 2))) x).trans
          (Nat.ModEq.mul_right x h1)
        rw [show x ^ (k + 1) = x ^ ((k + 1) / 2) * x ^ ((k + 1) / 2) * x by
          rw [← pow_add, ← pow_succ]; congr 1; omega]
        exact h2

lemma div_mod_of_mod {Y A B C : ℕ} (h : B + C ≤ A) :
    Y % 2 ^ A / 2 ^ B % 2 ^ C = Y / 2 ^ B % 2 ^ C := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]

lemma dss_eq (w : ℕ) : ∀ n Y, dss w n Y = ∑ r ∈ range n, (Y / 2 ^ (w * r) % 2 ^ w) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y
    match n with
    | 0 => simp [dss]
    | 1 => rw [dss, Nat.and_two_pow_sub_one_eq_mod]; simp
    | n + 2 =>
      rw [dss]
      set h := (n + 2) / 2 with hh
      have h1 : h < n + 2 := by omega
      have h2 : n + 2 - h < n + 2 := by omega
      rw [ih h h1, ih (n + 2 - h) h2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      have hsplit : n + 2 = h + (n + 2 - h) := by omega
      conv_rhs => rw [hsplit, sum_range_add]
      congr 1
      · refine sum_congr rfl (fun r hr => ?_)
        have := mem_range.mp hr
        rw [div_mod_of_mod (by nlinarith)]
      · refine sum_congr rfl (fun r _ => ?_)
        rw [Nat.div_div_eq_div_mul, ← pow_add, mul_add]

/-- Base-`B` digits: `(∑_{i<n} c_i B^i) / B^r % B = c_r` when all `c_i < B`. -/
lemma digit_eq {B : ℕ} (c : ℕ → ℕ) (hc : ∀ i, c i < B) : ∀ n r, r < n →
    (∑ i ∈ range n, c i * B ^ i) / B ^ r % B = c r := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc 0)
  -- the low part is `< B^r`
  have hlow : ∀ r, ∑ i ∈ range r, c i * B ^ i < B ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, pow_succ]
      have := hc r
      nlinarith [Nat.pow_pos (n := r) hB]
  intro n r hr
  obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - r - 1, by omega⟩
  rw [sum_range_add, sum_range_succ]
  have hhigh : ∑ i ∈ range m, c (r + 1 + i) * B ^ (r + 1 + i)
      = B ^ r * (B * ∑ i ∈ range m, c (r + 1 + i) * B ^ i) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [pow_add, pow_add, pow_one]; ring
  rw [hhigh, add_assoc, show c r * B ^ r + B ^ r * (B * ∑ i ∈ range m, c (r + 1 + i) * B ^ i)
      = B ^ r * (c r + B * ∑ i ∈ range m, c (r + 1 + i) * B ^ i) by ring,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (n := r) hB), Nat.div_eq_of_lt (hlow r), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r)]

/-! ## The orbit table -/

lemma getD_setIfInBounds (a : Array Bool) {x r : ℕ} (hx : x < a.size) :
    (a.setIfInBounds x true).getD r false = true ↔ (r = x ∨ a.getD r false = true) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = r
  · subst h; simp [hx]
  · simp [h, Ne.symm h]

lemma orbitMem_go {d : ℕ} (hd : 0 < d) : ∀ n j (a : Array Bool), a.size = d → ∀ r,
    ((orbitMem.go d n (2 ^ j % d) a).getD r false = true ↔
      (a.getD r false = true ∨ ∃ i, j ≤ i ∧ i < j + n ∧ 2 ^ i % d = r)) := by
  intro n
  induction n with
  | zero => intro j a _ r; simp [orbitMem.go]; omega
  | succ n ih =>
    intro j a ha r
    rw [orbitMem.go]
    have e : 2 ^ j % d * 2 % d = 2 ^ (j + 1) % d := by
      rw [pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [e, ih (j + 1) _ (by simp [ha]) r, Array.set!_eq_setIfInBounds,
      getD_setIfInBounds a (by rw [ha]; exact Nat.mod_lt _ hd)]
    constructor
    · rintro ((h | h) | ⟨i, h1, h2, h3⟩)
      · exact Or.inr ⟨j, le_rfl, by omega, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, by omega, h3⟩
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact Or.inl (Or.inr h)
      · rcases Nat.eq_or_lt_of_le h1 with h1 | h1
        · subst h1; exact Or.inl (Or.inl h3.symm)
        · exact Or.inr ⟨i, by omega, by omega, h3⟩

lemma orbitMem_spec {d : ℕ} (hd1 : 1 < d) (T r : ℕ) :
    (orbitMem d T).getD r false = true ↔ ∃ j < T, 2 ^ j % d = r := by
  unfold orbitMem
  have h1 : (1 : ℕ) = 2 ^ 0 % d := by rw [pow_zero, Nat.mod_eq_of_lt hd1]
  rw [h1, orbitMem_go (by omega) T 0 _ (by simp) r]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  constructor
  · rintro (h | ⟨i, _, h2, h3⟩)
    · split_ifs at h <;> simp at h
    · exact ⟨i, by omega, h3⟩
  · rintro ⟨j, hj, h⟩; exact Or.inr ⟨j, by omega, by omega, h⟩

/-! ## Kronecker substitution -/

/-- `#{a ∈ [0,T)^K : ∑ 2^{a_i} ≡ r (mod d)}`. -/
noncomputable def Nres (K T d r : ℕ) : ℕ :=
  (univ.filter (fun a : Fin K → Fin T => (∑ i, 2 ^ (a i : ℕ)) % d = r)).card

lemma pow_lt_two_pow_width (K T : ℕ) : T ^ K < 2 ^ width K T := by
  unfold width
  calc T ^ K ≤ (2 ^ (Nat.log2 T + 1)) ^ K := Nat.pow_le_pow_left Nat.lt_log2_self.le K
    _ = 2 ^ (K * (Nat.log2 T + 1)) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (K * (Nat.log2 T + 1) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem kron_main {d T K : ℕ} (hd1 : 1 < d) (hinj : Set.InjOn (fun j => 2 ^ j % d) (Set.Iio T)) :
    dss (width K T) d (powM (width K T * d) (kronDC (width K T) (orbitMem d T) d 0) K %
        (2 ^ (width K T * d) - 1))
      = (univ.filter (fun p : (Fin K → Fin T) × (Fin K → Fin T) =>
          (∑ i, 2 ^ (p.1 i : ℕ)) % d = (∑ i, 2 ^ (p.2 i : ℕ)) % d)).card := by
  set w := width K T with hw
  set B := 2 ^ w with hB
  have hB2 : 2 ≤ B := by
    have : 1 ≤ w := by rw [hw]; unfold width; omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) this
  set M := 2 ^ (w * d) - 1 with hM
  have hBd : 2 ^ (w * d) = B ^ d := by rw [hB, ← pow_mul]
  -- Step 1: the Kronecker polynomial
  have hP : kronDC w (orbitMem d T) d 0 = ∑ j ∈ range T, B ^ (2 ^ j % d) := by
    rw [kronDC_eq]
    simp only [zero_add, orbitMem_spec hd1]
    rw [← sum_filter]
    have himg : (range d).filter (fun r => ∃ j < T, 2 ^ j % d = r) = (range T).image (fun j => 2 ^ j % d) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨_, j, hj, h⟩; exact ⟨j, hj, h⟩
      · rintro ⟨j, hj, h⟩; exact ⟨h ▸ Nat.mod_lt _ (by omega), j, hj, h⟩
    rw [himg, sum_image (fun j hj j' hj' h => hinj (by simpa using hj) (by simpa using hj') h)]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hB, ← pow_mul]
  -- Step 3: expanding the power
  have hPK : (∑ j ∈ range T, B ^ (2 ^ j % d)) ^ K = ∑ a : Fin K → Fin T, B ^ (∑ i, 2 ^ (a i : ℕ) % d) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => B ^ (2 ^ j % d))]
    rw [show (∑ j : Fin T, B ^ (2 ^ (j : ℕ) % d)) ^ K = ∏ _i : Fin K, ∑ j : Fin T, B ^ (2 ^ (j : ℕ) % d)
      by simp]
    rw [Fintype.prod_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [prod_pow_eq_pow_sum]
  -- Steps 4-5: reduction modulo `B^d - 1`
  set N : ℕ → ℕ := fun r => Nres K T d r with hN
  set Y := ∑ r ∈ range d, N r * B ^ r with hY
  have hmodB : ∀ n, B ^ n % M = B ^ (n % d) % M := by
    intro n
    have h1 : B ^ d ≡ 1 [MOD M] := by
      rw [← hBd]
      show 2 ^ (w * d) % (2 ^ (w * d) - 1) = 1 % (2 ^ (w * d) - 1)
      have : 1 ≤ 2 ^ (w * d) := Nat.one_le_two_pow
      calc 2 ^ (w * d) % (2 ^ (w * d) - 1) = (1 + (2 ^ (w * d) - 1)) % (2 ^ (w * d) - 1) := by
            congr 1; omega
        _ = 1 % _ := Nat.add_mod_right _ _
    have e : ∀ x : ℕ, x ^ n = (x ^ d) ^ (n / d) * x ^ (n % d) := fun x => by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e B]
    have h2 := (h1.pow (n / d)).mul_right (B ^ (n % d))
    rw [one_pow, one_mul] at h2
    exact h2
  have hsum_res : ∀ a : Fin K → Fin T, (∑ i, 2 ^ (a i : ℕ) % d) % d = (∑ i, 2 ^ (a i : ℕ)) % d :=
    fun a => (Finset.sum_nat_mod _ _ _).symm
  have hY_eq : (∑ a : Fin K → Fin T, B ^ (∑ i, 2 ^ (a i : ℕ) % d)) % M = Y % M := by
    rw [Finset.sum_nat_mod, sum_congr rfl (fun a _ => by rw [hmodB, hsum_res]), ← Finset.sum_nat_mod]
    congr 1
    rw [hY, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range d)
      (g := fun a : Fin K → Fin T => (∑ i, 2 ^ (a i : ℕ)) % d)
      (fun a _ => mem_range.mpr (Nat.mod_lt _ (by omega)))]
    refine sum_congr rfl (fun r _ => ?_)
    rw [sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]), sum_const, smul_eq_mul]
    rfl
  -- Step 6: no wrap-around
  have hNle : ∀ r, N r ≤ T ^ K := fun r => by
    simp only [hN, Nres]
    calc _ ≤ (univ : Finset (Fin K → Fin T)).card := card_filter_le _ _
      _ = T ^ K := by simp
  have hTK : T ^ K ≤ B - 1 := by have := pow_lt_two_pow_width K T; rw [hB, hw]; omega
  have hNB : ∀ r, N r < B := fun r => by have := hNle r; omega
  have hsumN : ∑ r ∈ range d, N r = T ^ K := by
    simp only [hN, Nres]
    rw [← card_eq_sum_card_fiberwise (f := fun a : Fin K → Fin T => (∑ i, 2 ^ (a i : ℕ)) % d)
      (fun a _ => mem_range.mpr (Nat.mod_lt _ (by omega)))]
    simp
  have hYlt : Y < M := by
    have h1 : Y ≤ ∑ r ∈ range d, N r * B ^ (d - 1) :=
      sum_le_sum (fun r hr => Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hr; omega)))
    rw [← sum_mul, hsumN] at h1
    have h2 : 2 ≤ B ^ (d - 1) := le_trans hB2 (by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : B ^ d = B * B ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have hMB : M = B ^ d - 1 := by rw [hM, hBd]
    have h4 : B ^ (d - 1) ≤ B * B ^ (d - 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hMB, h3]
    calc Y ≤ T ^ K * B ^ (d - 1) := h1
      _ ≤ (B - 1) * B ^ (d - 1) := Nat.mul_le_mul_right _ hTK
      _ < B * B ^ (d - 1) - 1 := by rw [Nat.sub_mul, one_mul]; omega
  -- Step 7: digits
  rw [hP, powM_mod, hPK, hY_eq, Nat.mod_eq_of_lt hYlt, dss_eq]
  have hdig : ∀ r ∈ range d, Y / 2 ^ (w * r) % 2 ^ w = N r := fun r hr => by
    rw [pow_mul, ← hB]; exact digit_eq N hNB d r (mem_range.mp hr)
  rw [sum_congr rfl (fun r hr => by rw [hdig r hr])]
  -- Step 8: `∑_r N(r)² = #{pairs}`
  rw [card_eq_sum_card_fiberwise
    (f := fun p : (Fin K → Fin T) × (Fin K → Fin T) => (∑ i, 2 ^ (p.1 i : ℕ)) % d) (t := range d)
    (fun p _ => mem_range.mpr (Nat.mod_lt _ (by omega)))]
  refine sum_congr rfl (fun r _ => ?_)
  simp only [hN, Nres]
  rw [sq, ← card_product, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩

lemma shift_eq_cast {K T d : ℕ} (a : Fin K → Fin T) :
    shift d a = ((∑ i, 2 ^ (a i : ℕ) : ℕ) : ZMod d) := by
  unfold shift; push_cast; rfl

theorem ecyc_eq {K d : ℕ} (hd : Odd d) (hd1 : 1 < d) : ecyc K d = Ecyc K d := by
  have : NeZero d := ⟨by omega⟩
  have hinj : Set.InjOn (fun j => 2 ^ j % d) (Set.Iio (ordTwo d)) := by
    intro i hi j hj h
    have h' : (2 : ZMod d) ^ i = (2 : ZMod d) ^ j := by
      have e : ∀ k, (2 : ZMod d) ^ k = ((2 ^ k : ℕ) : ZMod d) := fun k => by push_cast; rfl
      rw [e, e, ZMod.natCast_eq_natCast_iff']
      exact h
    exact pow_injOn_Iio_orderOf hi hj h'
  unfold ecyc
  simp only []
  rw [ordC_eq hd hd1, kron_main hd1 hinj]
  unfold Ecyc
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, shift_eq_cast, ZMod.natCast_eq_natCast_iff']

end Erdos10.Delta10
