import ErdosE0.LayerLeak

/-!
# Theorem 9.4, Step 1 assembled: `|G₀| / |S₀| ≥ ρ/2`
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

/-- One smooth prime under the uniform block `0`. -/
theorem prob_block0_le (hP : OddPrimes P) {C4 : ℝ} (hatom : AtomAt K C4) {p : ℕ} (hpP : p ∈ P)
    (hsm : Smooth Q (ordTwo p)) :
    (((S P Q K 0).filter (fun v => Ev r p (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v :
        Fin 1 → Fin K → ZMod (bigM P)))).card : ℝ) / (S P Q K 0).card ≤
      1 / p + C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ)) := by
  haveI : Fact p.Prime := ⟨(hP p hpP).1⟩
  have hp2 := (hP p hpP).2
  have ht0 : topBlock P Q p = 0 := (topBlock_eq_zero_iff hP hpP).2 hsm
  obtain ⟨H, hH, hEU⟩ := U_Ev (Q := Q) (K := K) hP hp2 hpP r 1
    (fun q hq hqd => by have := blockOf_le_topBlock (Q := Q) hP hpP hq hqd; omega)
  have h1 : EU (S P Q K) 1 (fun ω => if Ev r p ω then (1 : ℝ) else 0) =
      (((S P Q K 0).filter (fun v => Ev r p (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v :
        Fin 1 → Fin K → ZMod (bigM P)))).card : ℝ) / (S P Q K 0).card := by
    rw [EU_succ]
    unfold EU
    have hΩ0 : Ω (S P Q K) 0 = {(Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P))} := by
      ext ω
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · intro _; rw [mem_Ω]; exact fun i => Fin.elim0 i
    rw [hΩ0, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, Finset.sum_boole]
  rw [← h1, hEU]
  have hd2 := two_le_ordTwo hP hpP
  have := (hatom p (Fact.out) hp2 H (by rw [hH]; exact hd2) (fun _ => 1) (r p)).1
  simp only [Units.val_one] at this
  rw [hH] at this ⊢
  exact this

/-- **Step 1**: `|G₀|/|S₀| ≥ ρ/2`. -/
theorem G0_large (hP : OddPrimes P) (hPc : Pc ⊆ P) {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2)
    (hFP : F ⊆ P) (hFsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q) {D : ℕ}
    (hFall : ∀ p ∈ Pc, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F)
    {C4 : ℝ} (hatom : AtomAt K C4) (lam ρ : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ t : ZMod (NF F), t ≠ 0 →
      haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (hF p hp).1).ne'⟩
      muHat (Subgroup.zpowers (g2 hF)) t ≤ lam)
    (hρ : ρ ≤ ∏ p ∈ (smoothSet Pc Q).filter (fun p => ordTwo p ≤ D), (1 - 1 / (p : ℝ)))
    (hmix : (NF F : ℝ) * lam ^ K ≤ ρ / 4)
    (htail : ∑ p ∈ (smoothSet Pc Q).filter (fun p => ¬ ordTwo p ≤ D),
      (1 / (p : ℝ) + C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) ≤ ρ / 4) :
    ρ / 2 ≤ ((G0 P Pc Q K r).card : ℝ) / (S P Q K 0).card := by
  set T := (smoothSet Pc Q).filter (fun p => ordTwo p ≤ D)
  set T' := (smoothSet Pc Q).filter (fun p => ¬ ordTwo p ≤ D)
  set ev : ℕ → (Fin K → ZMod (bigM P)) → Prop := fun p v =>
    Ev r p (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v : Fin 1 → Fin K → ZMod (bigM P))
  have hTF : T ⊆ F := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_filter.1 hp1
    exact hFall p hp3 hp4 hp2
  have hmixb := mixing_block0 (K := K) hP hF hFP hFsm hTF r lam hlam0 hlam
  set A := (S P Q K 0).filter (fun v => ∀ p ∈ T, ¬ ev p v)
  have hsub : A \ T'.biUnion (fun p => (S P Q K 0).filter (ev p)) ⊆ G0 P Pc Q K r := by
    intro v hv
    obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨hvS, hvT⟩ := Finset.mem_filter.1 hvA
    refine Finset.mem_filter.2 ⟨hvS, fun p hp => ?_⟩
    by_cases hD : ordTwo p ≤ D
    · exact hvT p (Finset.mem_filter.2 ⟨hp, hD⟩)
    · intro hE
      exact hvB (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hD⟩, Finset.mem_filter.2 ⟨hvS, hE⟩⟩)
  have hS0 : (0 : ℝ) < (S P Q K 0).card := by exact_mod_cast (S_nonempty 0).card_pos
  have hcard : (A.card : ℝ) - ∑ p ∈ T', (((S P Q K 0).filter (ev p)).card : ℝ) ≤ (G0 P Pc Q K r).card := by
    have h1 : (A.card : ℝ) ≤ (A \ T'.biUnion (fun p => (S P Q K 0).filter (ev p))).card +
        (T'.biUnion (fun p => (S P Q K 0).filter (ev p))).card := by
      have := Finset.card_le_card_sdiff_add_card (s := A) (t := T'.biUnion (fun p => (S P Q K 0).filter (ev p)))
      exact_mod_cast this
    have h2 : ((T'.biUnion (fun p => (S P Q K 0).filter (ev p))).card : ℝ) ≤
        ∑ p ∈ T', (((S P Q K 0).filter (ev p)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have h3 : ((A \ T'.biUnion (fun p => (S P Q K 0).filter (ev p))).card : ℝ) ≤ (G0 P Pc Q K r).card := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hT'b : ∑ p ∈ T', (((S P Q K 0).filter (ev p)).card : ℝ) / (S P Q K 0).card ≤ ρ / 4 := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) htail
    obtain ⟨hp1, _⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_filter.1 hp1
    exact prob_block0_le (r := r) hP hatom (hPc hp3) hp4
  have hA : ∏ p ∈ T, (1 - 1 / (p : ℝ)) - (NF F : ℝ) * lam ^ K ≤ (A.card : ℝ) / (S P Q K 0).card := hmixb
  rw [le_div_iff₀ hS0]
  rw [le_div_iff₀ hS0] at hA
  rw [← Finset.sum_div, div_le_iff₀ hS0] at hT'b
  nlinarith

end Erdos10.E0.Avoid
