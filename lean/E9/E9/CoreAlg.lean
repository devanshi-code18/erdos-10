import E9.CoreSpec

/-!
# Paper v22, Theorem 9.9: correctness of the core evaluator `E9Fast.Core`

- `h2core_get`: the pair histogram counts `H2spec`.
- `vfast_eq`: `vfast` counts the triples with small sum `σ` and sum `ρ` modulo `p` (`Vspec`).
- `wspec_eq_sum`: `Wspec = Σ_{σ accepted} Vspec`, so `wsum (vfast ...) (accLists R) = Wspec`.
- `wspec_le_shift`: `Wspec p ℓ R ρ ≤ Wspec p ℓ R (ρ · 2^60 mod p)` (shift every exponent by 60).
- `wspec_le_wmax`: with the orbit cover, `Wspec p ℓ R ρ ≤ (wmaxArr p ℓ reps)[R]` for every `ρ < p`.
- `acc60_eq`: `acc60Arr[R] = Acc60 R` (the same evaluator at `p = 1`).
-/

namespace Erdos10.E9.Core

open Finset Erdos10.E9Fast

theorem getD_modify (A : Array ℕ) (j i : ℕ) (f : ℕ → ℕ) :
    (A.modify j f).getD i 0 = if j = i ∧ i < A.size then f (A.getD i 0) else A.getD i 0 := by
  unfold Array.getD
  by_cases hi : i < A.size
  · have hi' : i < (A.modify j f).size := by rwa [Array.size_modify]
    rw [dif_pos hi', dif_pos hi]
    change (A.modify j f)[i] = if j = i ∧ i < A.size then f A[i] else A[i]
    rw [Array.getElem_modify]; simp [hi]
  · have hi' : ¬ i < (A.modify j f).size := by rwa [Array.size_modify]
    rw [dif_neg hi', dif_neg hi]; simp [hi]

theorem size_foldl_modify {β : Type*} (key : β → ℕ) :
    ∀ (L : List β) (A : Array ℕ), (L.foldl (fun A b => A.modify (key b) (· + 1)) A).size = A.size
  | [], A => rfl
  | b :: L, A => by
    simp only [List.foldl_cons]; rw [size_foldl_modify key L, Array.size_modify]

theorem getD_foldl_modify {β : Type*} (key : β → ℕ) (i : ℕ) :
    ∀ (L : List β) (A : Array ℕ), i < A.size →
      (L.foldl (fun A b => A.modify (key b) (· + 1)) A).getD i 0 =
        A.getD i 0 + L.countP (fun b => key b == i)
  | [], A, _ => by simp
  | b :: L, A, hi => by
    simp only [List.foldl_cons, List.countP_cons]
    rw [getD_foldl_modify key i L _ (by rw [Array.size_modify]; exact hi), getD_modify]
    by_cases h : key b = i
    · simp [h, hi]; ring
    · simp [h]

/-- Two nested histogram loops. -/
theorem getD_foldl_foldl (key : ℕ → ℕ → ℕ) (rl : List ℕ) (i : ℕ) :
    ∀ (L : List ℕ) (A : Array ℕ), i < A.size →
      (L.foldl (fun A e₁ => rl.foldl (fun A e₂ => A.modify (key e₁ e₂) (· + 1)) A) A).getD i 0 =
        A.getD i 0 + (L.map fun e₁ => rl.countP fun e₂ => key e₁ e₂ == i).sum
  | [], A, _ => by simp
  | e₁ :: L, A, hi => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hs : (rl.foldl (fun A e₂ => A.modify (key e₁ e₂) (· + 1)) A).size = A.size :=
      size_foldl_modify (key e₁) rl A
    rw [getD_foldl_foldl key rl i L _ (by rw [hs]; exact hi), getD_foldl_modify (key e₁) i rl A hi]
    ring

theorem countP_range_eq_card (n : ℕ) (P : ℕ → Bool) :
    (List.range n).countP P = ((range n).filter fun x => P x = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]

theorem list_sum_range (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem list_foldl_add_eq_sum (L : List ℕ) (f : ℕ → ℕ) :
    ∀ a : ℕ, L.foldl (fun t x => t + f x) a = a + (L.map f).sum := by
  induction L with
  | nil => intro a; simp
  | cons x L ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

theorem powArr_getD (m ℓ e : ℕ) (he : e < ℓ) : (powArr m ℓ).getD e 0 = 2 ^ e % m := by
  simp [powArr, Array.getD, he, Nat.powMod_def]

theorem powArr_lt (m ℓ e : ℕ) (hm : 0 < m) : (powArr m ℓ).getD e 0 < m := by
  by_cases he : e < ℓ
  · rw [powArr_getD m ℓ e he]; exact Nat.mod_lt _ hm
  · simp [powArr, Array.getD, he, hm]

/-- `#{(e₁, e₂) ∈ [0, ℓ)² : (2^{e₁} + 2^{e₂}) mod 1155 = σ', (2^{e₁} + 2^{e₂}) mod p = y}`. -/
def H2spec (p ℓ σ' y : ℕ) : ℕ :=
  ((range ℓ ×ˢ range ℓ).filter fun e =>
    (2 ^ e.1 + 2 ^ e.2) % 1155 = σ' ∧ (2 ^ e.1 + 2 ^ e.2) % p = y).card

theorem key_eq_iff {p a b σ' y : ℕ} (hb : b < p) (hy : y < p) :
    a * p + b = σ' * p + y ↔ a = σ' ∧ b = y := by
  constructor
  · intro h
    have hp : 0 < p := by omega
    have h1 : (a * p + b) / p = (σ' * p + y) / p := by rw [h]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, zero_add,
      Nat.add_comm (σ' * p), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, zero_add] at h1
    subst h1; omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem h2core_get (p ℓ σ' y : ℕ) (hσ : σ' < 1155) (hy : y < p) :
    (h2core p (powArr 1155 ℓ) (powArr p ℓ) (List.range ℓ)).getD (σ' * p + y) 0 = H2spec p ℓ σ' y := by
  have hp : 0 < p := by omega
  have hidx : σ' * p + y < (Array.replicate (1155 * p) (0 : ℕ)).size := by
    rw [Array.size_replicate]; nlinarith
  unfold h2core
  rw [getD_foldl_foldl _ _ _ _ _ hidx]
  have h0 : (Array.replicate (1155 * p) (0 : ℕ)).getD (σ' * p + y) 0 = 0 := by
    simp [Array.getD]
  rw [h0, zero_add, list_sum_range]
  unfold H2spec
  rw [card_filter, sum_product]
  refine sum_congr rfl fun e₁ he₁ => ?_
  rw [countP_range_eq_card, card_filter]
  refine sum_congr rfl fun e₂ he₂ => ?_
  rw [mem_range] at he₁ he₂
  rw [powArr_getD _ _ _ he₁, powArr_getD _ _ _ he₂, powArr_getD _ _ _ he₁, powArr_getD _ _ _ he₂]
  have hb : (2 ^ e₁ % p + 2 ^ e₂ % p) % p < p := Nat.mod_lt _ hp
  congr 1
  simp only [beq_iff_eq, eq_iff_iff]
  rw [key_eq_iff hb hy, ← Nat.add_mod, ← Nat.add_mod]

/-- Triples with small sum `σ` and sum `ρ` modulo `p`. -/
def Vspec (p ℓ σ ρ : ℕ) : ℕ := ((box ℓ).filter fun e => S3 e 1155 = σ ∧ S3 e p = ρ).card

theorem mod_add_eq_iff {m A B σ : ℕ} (hm : 0 < m) (hσ : σ < m) :
    (A + B) % m = σ ↔ A % m = (σ + m - B % m) % m := by
  have hBm : B % m < m := Nat.mod_lt _ hm
  rw [← Nat.mod_eq_of_lt hσ]
  constructor
  · intro h
    have h' : ((A + B : ℕ) : ZMod m) = (σ : ZMod m) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]
    push_cast at h'; rw [← h']; simp only [ZMod.natCast_mod]; ring
  · intro h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod] at h'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast; rw [h']; simp only [ZMod.natCast_mod]; ring

theorem card_box_sum (ℓ : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    ((box ℓ).filter P).card =
      ∑ e₃ ∈ range ℓ, ((range ℓ ×ˢ range ℓ).filter fun q => P (q.1, q.2, e₃)).card := by
  unfold box
  rw [card_filter, sum_product]
  simp_rw [sum_product]
  rw [show (∑ x ∈ range ℓ, ∑ y ∈ range ℓ, ∑ z ∈ range ℓ, if P (x, y, z) then 1 else 0) =
      ∑ z ∈ range ℓ, ∑ x ∈ range ℓ, ∑ y ∈ range ℓ, if P (x, y, z) then 1 else 0 from
    (sum_congr rfl fun x _ => sum_comm).trans sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [card_filter, sum_product]

theorem vfast_eq (p ℓ σ ρ : ℕ) (hp : 0 < p) (hσ : σ < 1155) (hρ : ρ < p) :
    vfast p (h2core p (powArr 1155 ℓ) (powArr p ℓ) (List.range ℓ)) (powArr 1155 ℓ) (powArr p ℓ)
      (List.range ℓ) σ ρ = Vspec p ℓ σ ρ := by
  unfold vfast
  rw [list_foldl_add_eq_sum, zero_add, list_sum_range, Vspec, card_box_sum]
  refine sum_congr rfl fun e₃ he₃ => ?_
  rw [mem_range] at he₃
  rw [powArr_getD _ _ _ he₃, powArr_getD _ _ _ he₃,
    h2core_get p ℓ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ hp), H2spec]
  congr 1
  refine filter_congr fun q _ => ?_
  unfold S3
  simp only
  rw [mod_add_eq_iff (by norm_num) hσ, mod_add_eq_iff hp hρ]

theorem wspec_eq_sum (p ℓ R ρ : ℕ) :
    Wspec p ℓ R ρ = ∑ σ ∈ (range 1155).filter (fun σ => accR R σ = true), Vspec p ℓ σ ρ := by
  unfold Wspec
  rw [card_eq_sum_card_fiberwise (f := fun e => S3 e 1155)
    (t := (range 1155).filter (fun σ => accR R σ = true))]
  · refine sum_congr rfl fun σ hσ => ?_
    rw [mem_filter] at hσ
    unfold Vspec
    rw [filter_filter]
    congr 1
    refine filter_congr fun e _ => ?_
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨by rw [h2]; exact hσ.2, h1⟩, h2⟩
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at he ⊢
    exact ⟨Nat.mod_lt _ (by norm_num), he.2.1⟩

theorem accLists_getD (R : ℕ) (hR : R < 1155) :
    accLists.getD R [] = (List.range 1155).filter fun σ => accR R σ := by
  simp [accLists, Array.getD, hR]

theorem wsum_eq (V : Array ℕ) (R : ℕ) (hR : R < 1155) :
    wsum V (accLists.getD R []) = ∑ σ ∈ (range 1155).filter (fun σ => accR R σ = true), V.getD σ 0 := by
  rw [wsum, list_foldl_add_eq_sum, zero_add, accLists_getD R hR,
    ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range]

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  have hi' : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hi
  unfold Array.getD
  rw [dif_pos hi']
  change (Array.ofFn f)[i]'hi' = _
  rw [Array.getElem_ofFn]

/-- The evaluator's value at one target `ρ`. -/
def wone (p ℓ ρ R : ℕ) : ℕ :=
  wsum (Array.ofFn fun σ : Fin 1155 => vfast p (h2core p (powArr 1155 ℓ) (powArr p ℓ) (List.range ℓ))
    (powArr 1155 ℓ) (powArr p ℓ) (List.range ℓ) σ.val ρ) (accLists.getD R [])

theorem wone_eq (p ℓ ρ R : ℕ) (hp : 0 < p) (hρ : ρ < p) (hR : R < 1155) :
    wone p ℓ ρ R = Wspec p ℓ R ρ := by
  rw [wone, wsum_eq _ R hR, wspec_eq_sum]
  refine sum_congr rfl fun σ hσ => ?_
  rw [mem_filter, mem_range] at hσ
  rw [getD_ofFn _ σ hσ.1]
  exact vfast_eq p ℓ σ ρ hp hσ.1 hρ

theorem S3_shift {m ℓ : ℕ} (hℓ : 2 ^ ℓ % m = 1 % m) (e : ℕ × ℕ × ℕ) :
    S3 ((e.1 + 60) % ℓ, (e.2.1 + 60) % ℓ, (e.2.2 + 60) % ℓ) m = (S3 e m * (2 ^ 60 % m)) % m := by
  rw [← S3_mod hℓ (e.1 + 60, e.2.1 + 60, e.2.2 + 60)]
  unfold S3
  simp only [pow_add]
  rw [← Nat.mul_mod, add_mul, add_mul]

theorem wspec_le_shift (p ℓ R ρ : ℕ) (hp : 0 < p) (hℓ : 0 < ℓ) (h60 : 60 ∣ ℓ)
    (h2ℓ : 2 ^ ℓ % p = 1 % p) :
    Wspec p ℓ R ρ ≤ Wspec p ℓ R (ρ * (2 ^ 60 % p) % p) := by
  have h1155 : 2 ^ ℓ % 1155 = 1 % 1155 := by
    obtain ⟨k, hk⟩ := h60
    rw [hk, pow_mul, Nat.pow_mod, two_pow_60_mod_1155]; simp
  unfold Wspec
  apply card_le_card_of_injOn (fun e => ((e.1 + 60) % ℓ, (e.2.1 + 60) % ℓ, (e.2.2 + 60) % ℓ))
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_range] at he ⊢
    refine ⟨⟨Nat.mod_lt _ hℓ, Nat.mod_lt _ hℓ, Nat.mod_lt _ hℓ⟩, ?_, ?_⟩
    · have h1 : S3 e 1155 * (1 % 1155) % 1155 = S3 e 1155 := by unfold S3; simp [Nat.mod_mod]
      rw [S3_shift h1155, two_pow_60_mod_1155, h1]; exact he.2.1
    · rw [S3_shift h2ℓ, he.2.2]
  · intro e he e' he' heq
    simp only [coe_filter, Set.mem_ofPred_eq, box, mem_product, mem_range] at he he'
    simp only [Prod.mk.injEq] at heq
    have cancel : ∀ a b : ℕ, a < ℓ → b < ℓ → (a + 60) % ℓ = (b + 60) % ℓ → a = b := by
      intro a b ha hb hab
      have : a % ℓ = b % ℓ := Nat.ModEq.add_right_cancel' 60 hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact Prod.ext (cancel _ _ he.1.1 he'.1.1 heq.1)
      (Prod.ext (cancel _ _ he.1.2.1 he'.1.2.1 heq.2.1) (cancel _ _ he.1.2.2 he'.1.2.2 heq.2.2))

theorem wspec_le_shift_pow (p ℓ R ρ : ℕ) (hp : 0 < p) (hℓ : 0 < ℓ) (h60 : 60 ∣ ℓ)
    (h2ℓ : 2 ^ ℓ % p = 1 % p) (hρ : ρ < p) (k : ℕ) :
    Wspec p ℓ R ρ ≤ Wspec p ℓ R (ρ * (2 ^ 60 % p) ^ k % p) := by
  induction k with
  | zero => rw [pow_zero, mul_one, Nat.mod_eq_of_lt hρ]
  | succ k ih =>
    refine ih.trans ((wspec_le_shift p ℓ R _ hp hℓ h60 h2ℓ).trans (le_of_eq ?_))
    congr 1
    rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ (2 ^ 60 % p) k]

theorem foldl_max_step (val : ℕ → ℕ → ℕ) (step : Array ℕ → ℕ → Array ℕ)
    (hstep : ∀ M ρ R, R < 1155 → (step M ρ).getD R 0 = max (M.getD R 0) (val ρ R)) (R : ℕ)
    (hR : R < 1155) :
    ∀ (L : List ℕ) (M : Array ℕ), M.getD R 0 ≤ (L.foldl step M).getD R 0 ∧
      ∀ ρ ∈ L, val ρ R ≤ (L.foldl step M).getD R 0
  | [], M => ⟨le_refl _, by simp⟩
  | ρ :: L, M => by
    obtain ⟨h1, h2⟩ := foldl_max_step val step hstep R hR L (step M ρ)
    simp only [List.foldl_cons, List.mem_cons]
    rw [hstep M ρ R hR] at h1
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    rintro ρ' (rfl | hρ')
    · exact (le_max_right _ _).trans h1
    · exact h2 ρ' hρ'

theorem wone_le_wmax (p ℓ : ℕ) (reps : Array ℕ) (ρ : ℕ) (hρ : ρ ∈ reps.toList) (R : ℕ)
    (hR : R < 1155) : wone p ℓ ρ R ≤ (wmaxArr p ℓ reps).getD R 0 := by
  unfold wmaxArr
  rw [← Array.foldl_toList]
  refine (foldl_max_step (fun ρ R => wone p ℓ ρ R) _ ?_ R hR reps.toList _).2 ρ hρ
  intro M ρ R hR
  rw [getD_ofFn _ R hR]
  rfl

theorem wspec_le_wmax (p ℓ : ℕ) (hp : 0 < p) (hℓ : 0 < ℓ) (h60 : 60 ∣ ℓ)
    (h2ℓ : 2 ^ ℓ % p = 1 % p) (reps : Array ℕ) (cls : Array (ℕ × ℕ))
    (hcov : coverOK p (Nat.powMod 2 60 p) reps cls = true) (R : ℕ) (hR : R < 1155) (ρ : ℕ)
    (hρ : ρ < p) : Wspec p ℓ R ρ ≤ (wmaxArr p ℓ reps).getD R 0 := by
  unfold coverOK at hcov
  have hc := List.all_eq_true.mp hcov ρ (List.mem_range.mpr hρ)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hi, heq⟩ := hc
  set k := (cls.getD ρ (0, 0)).2
  set i := (cls.getD ρ (0, 0)).1
  have hpow : ρ * Nat.powMod (Nat.powMod 2 60 p) k p % p = ρ * (2 ^ 60 % p) ^ k % p := by
    rw [Nat.powMod_def, Nat.powMod_def, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hle := wspec_le_shift_pow p ℓ R ρ hp hℓ h60 h2ℓ hρ k
  rw [← hpow, heq] at hle
  have hlt : reps.getD i 0 < p := by rw [← heq]; exact Nat.mod_lt _ hp
  have hmem : reps.getD i 0 ∈ reps.toList := by
    simp only [Array.getD, hi, dite_true]; exact Array.getElem_mem_toList hi
  rw [← wone_eq p ℓ _ R hp hlt hR] at hle
  exact hle.trans (wone_le_wmax p ℓ reps _ hmem R hR)

theorem wspec_one (ℓ R : ℕ) :
    Wspec 1 ℓ R 0 = ((box ℓ).filter fun e => accR R (S3 e 1155) = true).card := by
  unfold Wspec
  congr 1
  refine filter_congr fun e _ => ?_
  simp only [S3, Nat.mod_one, and_true]

theorem acc60_eq (R : ℕ) (hR : R < 1155) : acc60Arr.getD R 0 = Acc60 R := by
  have h1 : acc60Arr.getD R 0 = wone 1 60 0 R := by
    unfold acc60Arr; rw [getD_ofFn _ R hR]; rfl
  rw [h1, wone_eq 1 60 0 R (by norm_num) (by norm_num) hR, wspec_one]
  rfl

theorem zip_map_self {α β : Type*} (f : α → β) :
    ∀ L : List α, List.zip L (L.map f) = L.map fun c => (c, f c)
  | [] => rfl
  | c :: L => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self f L]

theorem foldl_add_map {α : Type*} (g : α → ℕ) :
    ∀ (L : List α) (a : ℕ), L.foldl (fun t c => t + g c) a = a + (L.map g).sum
  | [], a => by simp
  | c :: L, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_map g L]; ring

theorem foldl_mul_map {α : Type*} (g : α → ℕ) :
    ∀ (L : List α) (a : ℕ), L.foldl (fun t c => t * g c) a = a * (L.map g).prod
  | [], a => by simp
  | c :: L, a => by simp only [List.foldl_cons, List.map_cons, List.prod_cons]; rw [foldl_mul_map g L]; ring

/-- The CRT residue of `r` at `3, 5, 7, 11`. -/
def crt (r : ℕ → ℕ) : ℕ := (r 3 % 3 * 385 + r 5 % 5 * 231 + r 7 % 7 * 330 + r 11 % 11 * 210) % 1155

theorem crt_spec (r : ℕ → ℕ) : crt r < 1155 ∧ ∀ q ∈ [3, 5, 7, 11], crt r % q = r q % q := by
  unfold crt
  have h3 := Nat.mod_lt (r 3) (by norm_num : 0 < 3)
  have h5 := Nat.mod_lt (r 5) (by norm_num : 0 < 5)
  have h7 := Nat.mod_lt (r 7) (by norm_num : 0 < 7)
  have h11 := Nat.mod_lt (r 11) (by norm_num : 0 < 11)
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> omega

/-- **The core, from the evaluator's check.** -/
theorem core_of_check (Λ : ℕ) (C : List (ℕ × ℕ)) (h : coreCheck Λ C = true) (hΛ : 60 ∣ Λ)
    (hΛpos : 0 < Λ) (r : ℕ → ℕ) :
    ∃ e : ℕ × ℕ × ℕ, (∀ q ∈ [3, 5, 7, 11], S3 e q ≠ r q % q) ∧ ∀ c ∈ C, S3 e c.1 ≠ r c.1 % c.1 := by
  unfold coreCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hprime, hsumR⟩ := h
  obtain ⟨hR0, hRq⟩ := crt_spec r
  set R := crt r
  have hpr : ∀ c ∈ C, 1 < c.1 ∧ 0 < c.2 ∧ c.2 % 60 = 0 ∧ Λ % c.2 = 0 ∧
      Nat.powMod 2 c.2 c.1 = 1 % c.1 ∧
      coverOK c.1 (Nat.powMod 2 60 c.1) (orbits c.1 (Nat.powMod 2 60 c.1)).1
        (orbits c.1 (Nat.powMod 2 60 c.1)).2 = true := by
    intro c hc
    have := hprime c hc
    simp only [primeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    tauto
  set B : ℕ × ℕ → ℕ := fun c => (wmaxArr c.1 c.2 (orbits c.1 (Nat.powMod 2 60 c.1)).1).getD R 0
  have hC : ∀ c ∈ C, 0 < c.2 ∧ 60 ∣ c.2 ∧ c.2 ∣ Λ ∧ 2 ^ c.2 % c.1 = 1 % c.1 := by
    intro c hc
    obtain ⟨_, h0, h60, hΛc, h2, _⟩ := hpr c hc
    exact ⟨h0, Nat.dvd_of_mod_eq_zero h60, Nat.dvd_of_mod_eq_zero hΛc, by rwa [Nat.powMod_def] at h2⟩
  apply core_of_bounds r R Λ hRq hΛ hΛpos C hC B
  · intro c hc ρ hρ
    obtain ⟨hp1, h0, h60, _, h2, hcov⟩ := hpr c hc
    exact wspec_le_wmax c.1 c.2 (by omega) h0 (Nat.dvd_of_mod_eq_zero h60)
      (by rwa [Nat.powMod_def] at h2) _ _ hcov R hR0 ρ hρ
  · have hs := hsumR R (List.mem_range.mpr hR0)
    rw [zip_map_self, List.foldl_map, foldl_add_map, zero_add, foldl_mul_map, one_mul,
      acc60_eq R hR0] at hs
    set D := (C.map fun c => (c.2 / 60) ^ 3).prod with hD
    have hdpos : ∀ c ∈ C, 0 < c.2 / 60 := by
      intro c hc
      obtain ⟨_, h0, h60, _⟩ := hpr c hc
      have : 60 ≤ c.2 := Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero h60)
      omega
    have hdvd : ∀ c ∈ C, (c.2 / 60) ^ 3 ∣ D := fun c hc =>
      List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hDpos : 0 < D := by
      rw [hD]; apply List.prod_pos
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hdpos c hc) 3
    have hDq : (0 : ℚ) < D := by exact_mod_cast hDpos
    dsimp only at hs
    have hs' : (((C.map fun c => B c * (D / (c.2 / 60) ^ 3)).sum : ℕ) : ℚ) < ((Acc60 R * D : ℕ) : ℚ) := by
      exact_mod_cast hs
    rw [Nat.cast_list_sum, List.map_map, Nat.cast_mul] at hs'
    have hterm : ∀ c ∈ C, (((fun c => B c * (D / (c.2 / 60) ^ 3)) c : ℕ) : ℚ) =
        (B c : ℚ) / ((c.2 / 60 : ℕ) : ℚ) ^ 3 * D := by
      intro c hc
      have hd0 : ((c.2 / 60 : ℕ) : ℚ) ^ 3 ≠ 0 := by
        have := hdpos c hc; positivity
      simp only
      rw [Nat.cast_mul, Nat.cast_div (hdvd c hc) (by push_cast; exact hd0)]
      push_cast; field_simp
    rw [List.map_congr_left (fun c hc => by exact hterm c hc), List.sum_map_mul_right] at hs'
    exact lt_of_mul_lt_mul_right hs' hDq.le

end Erdos10.E9.Core
