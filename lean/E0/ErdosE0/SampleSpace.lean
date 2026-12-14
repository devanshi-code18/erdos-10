import ErdosE0.BlockStruct

/-!
# Theorem 9.4: sample space, events, and their uniform probabilities

`V = Fin K → ZMod M`; block `j` takes values in `S j = I_j^K`; a point of `Ω n` is a history of the
first `n` blocks; the exponents are `a_k = ∑_i ω_i(k) ∈ ZMod M` and `A_p` is the event
`∑_k 2^{a_k} ≡ r_p (mod p)`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable {P : Finset ℕ} {Q : ℕ} {K : ℕ}

/-- Value set of block `j`. -/
noncomputable def S (P : Finset ℕ) (Q K : ℕ) [NeZero (bigM P)] (j : ℕ) :
    Finset (Fin K → ZMod (bigM P)) :=
  Fintype.piFinset fun _ : Fin K => finI (Iblk P Q j)

theorem S_nonempty [NeZero (bigM P)] (j : ℕ) : (S P Q K j).Nonempty := by
  refine ⟨0, ?_⟩
  simp [S, finI]

/-- The exponents of a history. -/
def expo {M n : ℕ} (ω : Fin n → Fin K → ZMod M) (k : Fin K) : ZMod M := ∑ i, ω i k

/-- The event `A_p`: `∑_k 2^{a_k} ≡ r_p (mod p)`. -/
def Ev (r : ℕ → ℕ) (p : ℕ) {M n : ℕ} (ω : Fin n → Fin K → ZMod M) : Prop :=
  ∑ k, (2 : ZMod p) ^ (expo ω k).val = ((r p : ℕ) : ZMod p)

instance (r : ℕ → ℕ) (p : ℕ) {M n : ℕ} (ω : Fin n → Fin K → ZMod M) : Decidable (Ev r p ω) := by
  unfold Ev; infer_instance

theorem expo_snoc {M n : ℕ} (ω : Fin n → Fin K → ZMod M) (v : Fin K → ZMod M) (k : Fin K) :
    expo (Fin.snoc ω v : Fin (n + 1) → Fin K → ZMod M) k = expo ω k + v k := by
  unfold expo
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

section Facts

variable {p : ℕ} [Fact p.Prime] [NeZero (bigM P)] (hP : OddPrimes P) (hp2 : p ≠ 2) (hpP : p ∈ P)
include hP hp2 hpP

theorem two_pow_val_add (a b : ZMod (bigM P)) :
    (2 : ZMod p) ^ (a + b).val = (2 : ZMod p) ^ a.val * (2 : ZMod p) ^ b.val := by
  rw [← pow2_val hp2, ← pow2_val hp2, ← pow2_val hp2, pow2_add hp2 (ordTwo_dvd_bigM hpP),
    Units.val_mul]

/-- Appending a block that misses `d(p)` does not change `A_p`. -/
theorem Ev_snoc (r : ℕ → ℕ) {n : ℕ} (hn : ∀ q ∈ blockPrimes P Q n, ¬ q ∣ ordTwo p)
    (ω : Fin n → Fin K → ZMod (bigM P)) {v : Fin K → ZMod (bigM P)} (hv : v ∈ S P Q K n) :
    Ev r p (Fin.snoc ω v : Fin (n + 1) → Fin K → ZMod (bigM P)) ↔ Ev r p ω := by
  unfold Ev
  have : ∀ k, (2 : ZMod p) ^ (expo (Fin.snoc ω v : Fin (n + 1) → Fin K → ZMod (bigM P)) k).val =
      (2 : ZMod p) ^ (expo ω k).val := by
    intro k
    rw [expo_snoc, two_pow_val_add hP hp2 hpP, ← pow2_val hp2 (v k)]
    have hvk : v k ∈ Iblk P Q n := by
      have := (Fintype.mem_piFinset.1 hv) k
      simpa [finI] using this
    rw [pow2_Iblk_eq_one hP hp2 hpP hn hvk, Units.val_one, mul_one]
  simp only [this]

/-- Truncation: `A_p` only sees the blocks meeting `d(p)`. -/
theorem Ev_castLE (r : ℕ → ℕ) {m : ℕ} :
    ∀ (n : ℕ) (hmn : m ≤ n), (∀ j, m ≤ j → j < n → ∀ q ∈ blockPrimes P Q j, ¬ q ∣ ordTwo p) →
      ∀ ω ∈ Ω (S P Q K) n, (Ev r p ω ↔ Ev r p (fun i : Fin m => ω (Fin.castLE hmn i))) := by
  intro n
  induction n with
  | zero =>
    intro hmn _ ω _
    have : m = 0 := Nat.le_zero.1 hmn
    subst this
    unfold Ev expo
    simp
  | succ n ih =>
    intro hmn hblk ω hω
    rcases Nat.lt_or_ge n m with h | h
    · have : m = n + 1 := by omega
      subst this
      unfold Ev expo
      simp
    · rw [← Fin.snoc_init_self ω] at hω ⊢
      obtain ⟨h1, h2⟩ := snoc_mem_Ω.1 hω
      rw [Ev_snoc hP hp2 hpP r (hblk n h (Nat.lt_succ_self n)) _ h2]
      rw [ih h (fun j hj1 hj2 => hblk j hj1 (by omega)) _ h1]
      have : (fun i : Fin m => (Fin.snoc (Fin.init ω) (ω (Fin.last n)) : Fin (n + 1) → _)
          (Fin.castLE hmn i)) = fun i : Fin m => Fin.init ω (Fin.castLE h i) := by
        funext i
        have e : (Fin.castLE hmn i : Fin (n + 1)) = (Fin.castLE h i).castSucc := by ext; simp
        rw [e, Fin.snoc_castSucc]
      rw [this]

end Facts

/-! ### Transposition: block-major histories as position-major tuples -/

open Classical in
theorem sum_Ω_transpose {M : ℕ} [NeZero M] (I : ℕ → AddSubgroup (ZMod M)) (n : ℕ)
    (F : (Fin n → Fin K → ZMod M) → ℝ) :
    ∑ ω ∈ Ω (fun j => Fintype.piFinset fun _ : Fin K => finI (I j)) n, F ω =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin K =>
          Finset.univ.filter (· ∈ AddSubgroup.pi Set.univ (fun i : Fin n => I i))),
        F (fun i k => a k i) := by
  classical
  refine Finset.sum_nbij' (fun ω k i => ω i k) (fun a i k => a k i) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    rw [mem_Ω] at hω
    rw [Fintype.mem_piFinset]
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddSubgroup.mem_pi, Set.mem_univ,
      forall_const]
    intro i
    have := Fintype.mem_piFinset.1 (hω i) k
    simpa [finI] using this
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [mem_Ω]
    intro i
    rw [Fintype.mem_piFinset]
    intro k
    have := ha k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddSubgroup.mem_pi, Set.mem_univ,
      forall_const] at this
    simpa [finI] using this i
  · intro ω _; rfl
  · intro a _; rfl
  · intro ω _; rfl

end Erdos10.E0.Avoid
