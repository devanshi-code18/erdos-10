import E3.MSnatRefLow

/-! # Reference expectations of the unpruned and pruned finite trees -/

namespace E3.MS.Ref

open Finset Erdos10.MSnat

noncomputable def refHit (q : ℕ) : ℝ := 1 / (q:ℝ)

lemma refHit_01 (q : ℕ) : 0 ≤ refHit q ∧ refHit q ≤ 1 := by
  constructor
  · unfold refHit; positivity
  · by_cases h : q = 0
    · simp [refHit,h]
    · unfold refHit
      have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [div_le_one hq]
      exact_mod_cast (Nat.pos_of_ne_zero h)

lemma F_refHit (P : Finset ℕ) : F refHit P = Vprod P := rfl

open Classical in
/-- The no-edge specialization of `PT.unroll`, expressed directly with the shared `GateOK`. -/
lemma ret_eq_gate (β D₀ Ds w : ℝ) (par : ℕ) (P : Finset ℕ) :
    PT.ret (PT.admG β D₀ Ds w par) noAdj [] P = P.powerset.filter (GateOK β D₀ Ds w par) := by
  classical
  ext S
  rw [PT.mem_ret, Finset.mem_filter, Finset.mem_powerset, PT.gateOK_iff]
  simp only [PT.IndepA,noAdj,implies_true,true_and,PT.ChainA,List.length_nil,List.toFinset_nil,zero_add,
    empty_union,PT.admG,decide_eq_true_eq]
  constructor
  · rintro ⟨hP,h⟩
    exact ⟨hP,fun q hq hp => (h q hq).resolve_left (fun hn => hn hp)⟩
  · rintro ⟨hP,h⟩
    refine ⟨hP,fun q hq => ?_⟩
    by_cases hp : (S.filter (q < ·)).card % 2 = par
    · exact Or.inr (h q hq hp)
    · exact Or.inl hp

open Classical in
noncomputable def refSum (β D₀ Ds w : ℝ) (par : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (GateOK β D₀ Ds w par), (-1:ℝ)^S.card * pS S

lemma wsum_eq_refSum (β D₀ Ds w : ℝ) (par n : ℕ) (P : Finset ℕ) (hn : P.card ≤ n) :
    wsum refHit (PT.admL (PT.admG β D₀ Ds w par)) noAdj n [] P = refSum β D₀ Ds w par P := by
  rw [PT.wsum_eq_trec, PT.unroll _ _ _ _ _ _ _ hn, ret_eq_gate]
  unfold refSum
  refine sum_congr rfl fun S _ => ?_
  simp only [List.length_nil, zero_add, ← mul_comm ((-1:ℝ)^S.card)]
  rfl

lemma boundary_eq_refSum (β D₀ Ds w : ℝ) (par n : ℕ) (P : Finset ℕ) (hn : P.card ≤ n) :
    boundary refHit (PT.admL (PT.admG β D₀ Ds w par)) n [] P = |refSum β D₀ Ds w par P - Vprod P| := by
  rw [abs_boundary_eq_ref _ refHit_01 β D₀ Ds w par n P hn, wsum_eq_refSum β D₀ Ds w par n P hn,
    F_refHit]

lemma Vprod_ref_nonneg (P : Finset ℕ) : 0 ≤ Vprod P := by
  rw [← F_refHit]
  exact F_nonneg refHit_01 _

lemma oneGate_boundary_FL (hFL : BetaSieveFL) (P : Finset ℕ) (z D Kd : ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < z) (hz : 2 ≤ z) (hD : z^(10:ℝ) ≤ D) (hKd : 1 ≤ Kd)
    (hdens : ∀ w z₁ : ℝ, 2 ≤ w → w < z₁ → z₁ ≤ z →
      (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p:ℝ) ∧ (p:ℝ) < z₁), (1-1/(p:ℝ))⁻¹)
      ≤ (Real.log z₁ / Real.log w)*(1+Kd/Real.log w))
    (par n : ℕ) (hpar : par < 2) (hn : P.card ≤ n) :
    boundary refHit (oneGate D par) n [] P ≤ Real.exp (10-Real.log D/Real.log z)*(1+Kd/Real.log 2)^10*Vprod P := by
  have h := expand (adm := oneGate D par) (adj := noAdj) refHit_01 n [] P hn
  simp only [List.length_nil, pow_zero, one_mul, rsum_noAdj, add_zero, F_refHit] at h
  simp only [oneGate] at h ⊢
  rw [bsum_eq_signed_boundary _ _ ((-1:ℝ)^(par+1)) bsum_gate_sign n [] P,
    wsum_eq_refSum 10 D D 0 par n P hn] at h
  obtain ⟨hU,hL⟩ := hFL P z D Kd hP hz hD hKd hdens
  change refSum 10 D D 0 0 P ≤ _ at hU
  change _ ≤ refSum 10 D D 0 1 P at hL
  have hp : par = 0 ∨ par = 1 := by omega
  rcases hp with rfl | rfl
  · norm_num at h
    linarith only [h,hU]
  · norm_num at h
    linarith only [h,hL]

/-- The error of the combined gates is bounded by that of the global gate and the low gate
alone, the latter amplified only by high primes in the product of positive weights. -/
theorem twoGate_finite_bound (D₀ Ds w : ℝ) (par : ℕ) (hpar : par < 2) (P : Finset ℕ)
    (hP : ∀ q ∈ P, 0 < q) (E₁ E₂ : ℝ) (hE₂ : 0 ≤ E₂)
    (hB : boundary refHit (oneGate D₀ par) P.card [] P ≤ E₁)
    (hL : ∀ par' < 2, ∀ n, (lowPart w P).card ≤ n → boundary refHit (oneGate Ds par') n [] (lowPart w P) ≤ E₂) :
    |refSum 10 D₀ Ds w par P - Vprod P| ≤ E₁ + (∏ q ∈ highPart w P, (1 + refHit q))*E₂ := by
  rw [← boundary_eq_refSum 10 D₀ Ds w par P.card P le_rfl]
  exact (boundary_both_le refHit_01 D₀ Ds w par P.card [] P hP).trans (add_le_add hB
    (lowGate_bound refHit_01 Ds w par hpar (lowPart w P) E₂ hE₂ hL P.card [] P le_rfl rfl
      (fun q hq => (List.not_mem_nil hq).elim)))

open Classical in
noncomputable def independentRefSum (a η ω : ℝ) (H : ℕ) (Q : Finset ℕ) (par : ℕ) : ℝ :=
  ∑ S ∈ Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S), (-1:ℝ)^S.card * pS S

open Classical in
/-- Removing nonindependent supports costs at most their unsigned mass; restoring bad primes in
the Euler product costs at most their reciprocal mass. -/
theorem graph_drop {a η ω : ℝ} {H par : ℕ} (Q : Finset ℕ) (E_g E_b E_w : ℝ)
    (hg : ∑ S ∈ Q.powerset.filter (fun S => (∀ q ∈ S, IsGood H q) ∧ ¬ Indep H S), pS S ≤ E_g)
    (hb : ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1:ℝ)/q ≤ E_b)
    (hw : |refSum 10 ((H:ℝ)^(a/2)) ((H:ℝ)^(η/8)) ((H:ℝ)^ω) par (PT.Qg H Q) - Vprod (PT.Qg H Q)| ≤ E_w) :
    |independentRefSum a η ω H Q par - Vprod Q| ≤ E_g + E_w + E_b := by
  classical
  let P := PT.Qg H Q
  let U := P.powerset.filter (Gates a η ω H par)
  let t := fun S : Finset ℕ => (-1:ℝ)^S.card * pS S
  have he (S : Finset ℕ) : S ⊆ P ↔ S ⊆ Q ∧ (∀ p ∈ S, IsGood H p) := by
    constructor
    · intro h; exact ⟨fun p hp => (mem_filter.mp (h hp)).1,fun p hp => (mem_filter.mp (h hp)).2⟩
    · rintro ⟨hq,hg⟩ p hp; exact mem_filter.mpr ⟨hq hp,hg p hp⟩
  have hInd : U.filter (Indep H) = Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S) := by
    ext S
    simp only [U,mem_filter,mem_powerset]
    rw [he]
    unfold IndSupp
    tauto
  have hnon : U.filter (fun S => ¬ Indep H S) ⊆ Q.powerset.filter (fun S => (∀ q ∈ S, IsGood H q) ∧ ¬ Indep H S) := by
    intro S hS
    simp only [U,mem_filter,mem_powerset,he] at hS ⊢
    tauto
  have hmass : |∑ S ∈ U.filter (fun S => ¬ Indep H S), t S| ≤ E_g := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h0 (S : Finset ℕ) : 0 ≤ pS S := Finset.prod_nonneg fun _ _ => by positivity
    simp only [t,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (h0 _)]
    exact (sum_le_sum_of_subset_of_nonneg hnon (fun S _ _ => h0 S)).trans hg
  have hs := Finset.sum_filter_add_sum_filter_not U (Indep H) t
  rw [hInd] at hs
  have hds : |independentRefSum a η ω H Q par -
      refSum 10 ((H:ℝ)^(a/2)) ((H:ℝ)^(η/8)) ((H:ℝ)^ω) par P| ≤ E_g := by
    change |(∑ S ∈ Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S), t S) - ∑ S ∈ U, t S| ≤ E_g
    rw [← hs, sub_add_cancel_left, abs_neg]
    exact hmass
  have hF := F_filter_sub refHit_01 Q (fun q => ¬ IsGood H q)
  have heq : Q.filter (fun q => ¬ ¬ IsGood H q) = P := by
    ext q
    simp [P, PT.Qg]
  have hV : |Vprod P - Vprod Q| ≤ E_b := by
    simp only [heq,F_refHit,refHit] at hF
    rw [abs_of_nonneg hF.1]
    exact hF.2.trans hb
  set A := independentRefSum a η ω H Q par
  set B := refSum 10 ((H:ℝ)^(a/2)) ((H:ℝ)^(η/8)) ((H:ℝ)^ω) par P
  calc
    |A - Vprod Q| = |(A-B) + (B-Vprod P) + (Vprod P - Vprod Q)| := by congr 1; ring
    _ ≤ |A-B| + |B-Vprod P| + |Vprod P - Vprod Q| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add hds hw) hV

end E3.MS.Ref
