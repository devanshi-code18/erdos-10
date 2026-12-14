import E3.HUTwoPrime

/-!
# Theorem 10.20 (3b), upper half: bridges between the complete model `Cplx K M`, the box
`[0,M)^K` of residues, and `headProb`

* `card_cplx_eq_box`: counting in `Cplx K M` is counting residue tuples in `[0,M)^K`.
* `card_box_lift`: an event depending on the residues modulo `L ∣ M` has `(M/L)^K` times as many
  points in `[0,M)^K` as in `[0,L)^K`.
* `probC_avoidC_eq_headProb`: for every multiple `M` of the orders, the complete-model avoidance
  probability computed modulo `M` is `headProb`.
-/

namespace E3

namespace HU

open Finset

/-- Avoidance of every test in `P` (complete model). -/
def avoidC {K M : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) (a : Cplx K M) : Prop := ∀ p ∈ P, ¬ hitC p t a

instance {K M : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) : DecidablePred (avoidC (K := K) (M := M) P t) := by
  unfold avoidC; infer_instance

/-- Counting in `Cplx K M` = counting residue tuples in `[0,M)^K`. -/
lemma card_cplx_eq_box (K M : ℕ) [NeZero M] (X : (Fin K → ℕ) → Prop) [DecidablePred X] :
    (univ.filter (fun a : Cplx K M => X (fun j => (a j).val))).card
      = ((box K M).filter X).card := by
  refine Finset.card_bij (fun a _ => fun j => (a j).val) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range]
    exact ⟨fun j => ZMod.val_lt _, ha⟩
  · intro a _ b _ h
    funext j
    exact ZMod.val_injective _ (congrFun h j)
  · intro c hc
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hc
    refine ⟨fun j => (c j : ZMod M), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have : (fun j => ((c j : ZMod M)).val) = c := funext fun j => ZMod.val_cast_of_lt (hc.1 j)
      rw [this]; exact hc.2
    · funext j; exact ZMod.val_cast_of_lt (hc.1 j)

lemma progLen_of_dvd (k L c : ℕ) (hL : 0 < L) (hc : c < L) : progLen (k * L) L c = k := by
  unfold progLen
  have : k * L + L - 1 - c = (L - 1 - c) + L * k := by
    rw [mul_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]

/-- **Lifting.** -/
lemma card_box_lift (K L M : ℕ) (hL : 0 < L) (hLM : L ∣ M) (X : (Fin K → ℕ) → Prop) [DecidablePred X]
    (hX : ∀ a c : Fin K → ℕ, (∀ i, a i % L = c i % L) → (X a ↔ X c)) :
    ((box K M).filter X).card = (M / L) ^ K * ((resTuples K L).filter X).card := by
  obtain ⟨k, rfl⟩ := hLM
  rw [card_filter_box_eq_sum K (L * k) L hL, Nat.mul_div_cancel_left k hL]
  have hcell : ∀ c ∈ resTuples K L, ((cell K (L * k) L c).filter X).card = if X c then k ^ K else 0 := by
    intro c hc
    have hci : ∀ i, c i < L := by
      intro i; simp only [resTuples, Fintype.mem_piFinset, mem_range] at hc; exact hc i
    have hiff : ∀ a ∈ cell K (L * k) L c, (X a ↔ X c) := by
      intro a ha
      rw [mem_cell hL hc] at ha
      apply hX
      intro i
      rw [congrFun ha.2 i, Nat.mod_eq_of_lt (hci i)]
    split_ifs with hXc
    · rw [Finset.filter_true_of_mem (fun a ha => (hiff a ha).2 hXc), card_cell K _ L hL]
      rw [mul_comm L k, Finset.prod_congr rfl (fun i _ => progLen_of_dvd k L (c i) hL (hci i))]
      simp
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun a ha hXa => hXc ((hiff a ha).1 hXa)
  rw [sum_congr rfl hcell, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]

/-- `avoid P t` depends only on residues modulo a common multiple of the orders. -/
lemma avoid_congr {K L : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) (hL : ∀ p ∈ P, ord2 p ∣ L) (a c : Fin K → ℕ)
    (hac : ∀ i, a i % L = c i % L) : avoid P t a ↔ avoid P t c := by
  unfold avoid
  exact forall₂_congr (fun q hq => not_congr (hit_congr_of_ord_dvd (hL q hq) a c hac (t q)))

lemma lcmOrd_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) : 0 < lcmOrd P := by
  unfold lcmOrd
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨p, hp, h0⟩
  haveI : NeZero p := ⟨(hP p hp).1.ne_zero⟩
  have := ord2_pos_of_odd ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  omega

lemma ord2_dvd_lcmOrd {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) : ord2 p ∣ lcmOrd P :=
  Finset.dvd_lcm hp

/-- **The complete-model avoidance probability is `headProb`, for every multiple `M`.** -/
lemma probC_avoidC_eq_headProb (K M : ℕ) [NeZero M] (P : Finset ℕ) (t : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hM : lcmOrd P ∣ M) :
    probC (avoidC (K := K) (M := M) P t) = headProb K P t := by
  have hL := lcmOrd_pos P hP
  have hcnt : cntC (avoidC (K := K) (M := M) P t) = (M / lcmOrd P) ^ K * completeAvoid K (lcmOrd P) P t := by
    unfold cntC
    have h1 : univ.filter (avoidC (K := K) (M := M) P t)
        = univ.filter (fun a : Cplx K M => avoid P t (fun j => (a j).val)) := by
      ext a; simp only [mem_filter, mem_univ, true_and, avoidC, hitC, avoid]
    rw [h1, card_cplx_eq_box K M (avoid P t), card_box_lift K (lcmOrd P) M hL hM,
      completeAvoid_eq]
    exact fun a c hac => avoid_congr P t (fun p hp => ord2_dvd_lcmOrd hp) a c hac
  unfold probC headProb
  rw [hcnt]
  obtain ⟨k, hk⟩ := hM
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; exact absurd hk (NeZero.ne M)
    · exact h
  rw [hk, Nat.mul_div_cancel_left k hL]
  push_cast
  have hLr : (0 : ℝ) < lcmOrd P := by exact_mod_cast hL
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [mul_pow]
  field_simp

end HU

end E3
