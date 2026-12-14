import E5.Lower47Cover

/-! # Counting the covered and uncovered members of the residue class -/

namespace E5.Lower.Cover47

open Finset

variable (S : Cover47)

/-- Members represented using a prime divisor of the modulus may be discarded. -/
def exceptional : Finset ℕ :=
  ((S.W.primeFactors ×ˢ range (S.H+1)) ×ˢ range (S.H+1)).image
    (fun u => u.1.1 + (2^u.1.2 + 2^u.2))

theorem exceptional_card : S.exceptional.card ≤ S.W.primeFactors.card*(S.H+1)^2 := by
  unfold exceptional
  refine card_image_le.trans ?_
  rw [card_product,card_product,card_range,pow_two,mul_assoc]

/-- A surviving shift, with the exceptional primes explicitly excluded. -/
noncomputable def shifted (r : S.P → ℕ) (c : ℕ) : Finset ℕ :=
  (S.cls r).filter (fun n => c ≤ n ∧ (n-c).Prime ∧ ¬ (n-c) ∣ S.W)

noncomputable def btCost : ℝ := 2*(S.X:ℝ)/((Nat.totient S.W:ℝ)*Real.log ((S.X:ℝ)/S.W))

lemma btCost_nonneg (hWX : (S.W:ℝ) < S.X) : 0 ≤ S.btCost := by
  have hW : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hl : 0 < Real.log ((S.X:ℝ)/S.W) := Real.log_pos ((one_lt_div hW).2 hWX)
  unfold btCost
  positivity

/-- Brun–Titchmarsh for one shift. If the shifted class is nonempty, one of its primes
supplies a coprime residue representative. -/
theorem shifted_card (hBT : Erdos10.BrunTitchmarsh) (r : S.P → ℕ) (c : ℕ)
    (hWX : (S.W:ℝ) < S.X) : ((S.shifted r c).card:ℝ) ≤ S.btCost := by
  classical
  by_cases hne : (S.shifted r c).Nonempty
  · obtain ⟨m,hm⟩ := hne
    obtain ⟨hmcls,hcm,hprime,hnd⟩ := mem_filter.mp hm
    let a := m-c
    have hc : Nat.Coprime a S.W := (Nat.Prime.coprime_iff_not_dvd hprime).2 hnd
    let P := (range (⌊(0:ℝ)+(S.X:ℝ)⌋₊+1)).filter
      (fun p : ℕ => p.Prime ∧ (0:ℝ)<p ∧ p ≡ a [MOD S.W])
    have hcard : (S.shifted r c).card ≤ P.card := by
      refine card_le_card_of_injOn (fun n => n-c) ?_ ?_
      · intro n hn
        obtain ⟨hncls,hcn,hpn,_⟩ := mem_filter.mp hn
        have hnlt := ((S.cls_mem r).mp hncls).1
        have hβ : n ≡ m [MOD S.W] := ((S.cls_mem r).mp hncls).2.trans ((S.cls_mem r).mp hmcls).2.symm
        have hc' : n-c+c ≡ a+c [MOD S.W] := by rwa [Nat.sub_add_cancel hcn,show a+c=m from Nat.sub_add_cancel hcm]
        refine mem_filter.mpr ⟨mem_range.mpr ?_,hpn,by exact_mod_cast hpn.pos,Nat.ModEq.add_right_cancel' c hc'⟩
        rw [zero_add,Nat.floor_natCast]
        exact Nat.lt_succ_of_le ((Nat.sub_le n c).trans hnlt.le)
      · intro n hn m hm h
        have hn' := (mem_filter.mp hn).2.1
        have hm' := (mem_filter.mp hm).2.1
        calc n = (n-c)+c := (Nat.sub_add_cancel hn').symm
             _ = (m-c)+c := congrArg (fun v => v+c) h
             _ = m := Nat.sub_add_cancel hm'
    have hbt := hBT 0 S.X S.W a S.W_pos hc le_rfl hWX
    exact (show ((S.shifted r c).card:ℝ) ≤ P.card by exact_mod_cast hcard).trans (by simpa [P,btCost] using hbt)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    exact S.btCost_nonneg hWX

open Classical in
noncomputable def represented (r : S.P → ℕ) : Finset ℕ := (S.cls r).filter (Rep 2)

open Classical in
noncomputable def survivors (r : S.P → ℕ) : Finset ℕ := (S.cls r).filter (fun n => ¬ Rep 2 n)

lemma represented_subset (r : S.P → ℕ) (hr : r ∈ S.toResidues47.R) :
    S.represented r ⊆ S.exceptional ∪
      (S.toResidues47.missedPairs r).biUnion (fun k => S.shifted r (S.shift k)) := by
  classical
  intro n hn
  obtain ⟨hn,hrep⟩ := mem_filter.mp hn
  obtain ⟨p,a,b,hp,ha,hb,he⟩ := S.rep_pair r hn hrep
  by_cases hpW : p ∣ S.W
  · apply mem_union_left
    refine mem_image.mpr ⟨((p,a),b),mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩,he.symm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,hpW,S.W_pos.ne'⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (ha.trans hb))
    · exact mem_range.mpr (Nat.lt_succ_of_le hb)
  · obtain ⟨k,hk,hshift⟩ := S.covering r hr hn hp hpW ha hb he
    apply mem_union_right
    refine mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hn,?_⟩⟩
    rw [hshift,he,Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left _ _,hp,hpW⟩

/-- All represented members are in the exception set or one of the uncovered shifts. -/
theorem represented_card (hBT : Erdos10.BrunTitchmarsh) (r : S.P → ℕ) (hr : r ∈ S.toResidues47.R)
    (hWX : (S.W:ℝ) < S.X) :
    ((S.represented r).card:ℝ) ≤ (S.W.primeFactors.card:ℝ)*((S.H:ℝ)+1)^2 +
      ((S.toResidues47.missedPairs r).card:ℝ)*S.btCost := by
  have hN := (card_le_card (S.represented_subset r hr)).trans (card_union_le _ _)
  have hE : (S.exceptional.card:ℝ) ≤ (S.W.primeFactors.card:ℝ)*((S.H:ℝ)+1)^2 := by
    exact_mod_cast S.exceptional_card
  have hM : (((S.toResidues47.missedPairs r).biUnion (fun k => S.shifted r (S.shift k))).card:ℝ) ≤
      (S.toResidues47.missedPairs r).card * S.btCost := by
    have h := card_biUnion_le (s := S.toResidues47.missedPairs r) (t := fun k => S.shifted r (S.shift k))
    have h' : (((S.toResidues47.missedPairs r).biUnion (fun k => S.shifted r (S.shift k))).card:ℝ) ≤
        ∑ k ∈ S.toResidues47.missedPairs r, ((S.shifted r (S.shift k)).card:ℝ) := by exact_mod_cast h
    calc
      _ ≤ ∑ k ∈ S.toResidues47.missedPairs r, ((S.shifted r (S.shift k)).card:ℝ) := h'
      _ ≤ ∑ _k ∈ S.toResidues47.missedPairs r, S.btCost := sum_le_sum fun k _ => S.shifted_card hBT r _ hWX
      _ = _ := by simp [nsmul_eq_mul]
  have h' : ((S.represented r).card:ℝ) ≤
      ((S.exceptional.card + ((S.toResidues47.missedPairs r).biUnion (fun k => S.shifted r (S.shift k))).card : ℕ):ℝ) := by
    exact_mod_cast hN
  push_cast at h'
  linarith only [h',hE,hM]

lemma cls_survivors_split (r : S.P → ℕ) : (S.cls r).card = (S.represented r).card + (S.survivors r).card := by
  classical
  exact (Finset.card_filter_add_card_filter_not (s := S.cls r) (p := Rep 2)).symm

lemma card_cls_real (r : S.P → ℕ) (hW2 : (2 : ℝ)*(S.W:ℝ) ≤ S.X) :
    (S.X:ℝ)/(2*S.W) ≤ ((S.cls r).card:ℝ) := by
  have hw : 0 < (S.W:ℝ) := by exact_mod_cast S.W_pos
  have hres : ((S.X % S.W:ℕ):ℝ) < S.W := by exact_mod_cast Nat.mod_lt _ S.W_pos
  have hid : ((S.X % S.W:ℕ):ℝ) + (S.W:ℝ)*((S.X/S.W:ℕ):ℝ) = S.X := by
    exact_mod_cast Nat.mod_add_div S.X S.W
  have h' : (S.X:ℝ)/(2*S.W) ≤ ((S.X/S.W:ℕ):ℝ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*S.W)).2
    nlinarith only [hid,hres,hW2]
  exact h'.trans (by exact_mod_cast S.cls_card r)

lemma count_survivors (hBT : Erdos10.BrunTitchmarsh) (r : S.P → ℕ) (hr : r ∈ S.toResidues47.R)
    (hW2 : (2:ℝ)*(S.W:ℝ) ≤ S.X)
    (hE : (S.W.primeFactors.card:ℝ)*((S.H:ℝ)+1)^2 ≤ (S.X:ℝ)/(8*S.W))
    (hM : ((S.toResidues47.missedPairs r).card:ℝ)*S.btCost ≤ (S.X:ℝ)/(8*S.W)) :
    (S.X:ℝ)/(4*S.W) ≤ ((S.survivors r).card:ℝ) := by
  have hw : (0:ℝ) < S.W := by exact_mod_cast S.W_pos
  have hcl := S.card_cls_real r hW2
  have hRep := S.represented_card hBT r hr (by linarith)
  have hsplit : ((S.cls r).card:ℝ) = (S.represented r).card + (S.survivors r).card := by
    exact_mod_cast S.cls_survivors_split r
  have hhalf : (S.X:ℝ)/(2*S.W) = 2*((S.X:ℝ)/(4*S.W)) := by ring
  have htwo : (S.X:ℝ)/(8*S.W) = ((S.X:ℝ)/(4*S.W))/2 := by ring
  linarith only [hcl,hRep,hsplit,hhalf,htwo,hE,hM]

end E5.Lower.Cover47
