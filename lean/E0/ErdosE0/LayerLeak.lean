import ErdosE0.Leaks

/-!
# Theorem 9.4: the leak of one dense layer (Steps 3–5 for one `q`)
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

variable (P Q K r) in
/-- `f_p(h)`: the probability of `A_p` under a uniform block `j` given history `h`. -/
noncomputable def fP (p j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) : ℝ :=
  (∑ v ∈ S P Q K j, (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
    (S P Q K j).card

theorem fP_nonneg (p j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) : 0 ≤ fP P Q K r p j h := by
  unfold fP
  exact div_nonneg (Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- `α_j ≤ ∑_{p ∈ layer j} f_p`. -/
theorem alpha_le_sum (j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) :
    alpha (S P Q K) j (bad P Pc Q K r j) h ≤ ∑ p ∈ layer P Pc Q j, fP P Q K r p j h := by
  unfold alpha fP
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (S P Q K j).filter (bad P Pc Q K r j h) ⊆ (layer P Pc Q j).biUnion
      (fun p => (S P Q K j).filter (fun v => Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)))) := by
    intro v hv
    obtain ⟨hvS, p, hp, hE⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hvS, hE⟩⟩
  calc (((S P Q K j).filter (bad P Pc Q K r j h)).card : ℝ)
      ≤ ((layer P Pc Q j).biUnion (fun p => (S P Q K j).filter
          (fun v => Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P))))).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ layer P Pc Q j, (((S P Q K j).filter
          (fun v => Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole]

theorem fP_depOn (hP : OddPrimes P) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpP : p ∈ P) (j : ℕ)
    {T : Finset ℕ} (hT : meets P Q p ⊆ T) {h h' : Fin j → Fin K → ZMod (bigM P)}
    (hh : h ∈ Ω (S P Q K) j) (hh' : h' ∈ Ω (S P Q K) j) (hag : ∀ i : Fin j, (i : ℕ) ∈ T → h i = h' i) :
    fP P Q K r p j h = fP P Q K r p j h' := by
  unfold fP
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [if_congr (Ev_depOn hP hp2 hpP r (snoc_mem_Ω.2 ⟨hh, hv⟩) (snoc_mem_Ω.2 ⟨hh', hv⟩) ?_) rfl rfl]
  intro i hi
  refine Fin.lastCases ?_ (fun i hi => ?_) i hi
  · intro _; simp
  · simp only [Fin.snoc_castSucc]
    exact hag i (hT (by simpa using hi))

/-- Pointwise: `f_p ≤ 1/p + C₄ q^{-4}` for `p` in layer `j` with top prime `q`. -/
theorem fP_le (hP : OddPrimes P) {C4 : ℝ} (hC4 : 0 ≤ C4) (hatom : AtomAt K C4) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hpP : p ∈ P) (h : Fin (topBlock P Q p) → Fin K → ZMod (bigM P)) :
    fP P Q K r p (topBlock P Q p) h ≤
      1 / p + C4 * ((topP (ordTwo p) : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
  obtain ⟨hq, hqd⟩ := topP_spec hP hpP
  have hc := cond_Ev (Q := Q) (K := K) hP hp2 hpP r (topBlock P Q p) h
  unfold fP
  rw [hc]
  set H := imgSub hp2 (ordTwo_dvd_bigM hpP) (Iblk P Q (topBlock P Q p))
  have hHq : topP (ordTwo p) ≤ Nat.card H := le_card_imgSub (Q := Q) hP hp2 hpP hq hqd
  have hH2 : 2 ≤ Nat.card H := hq.two_le.trans hHq
  have h1 := (hatom p (Fact.out) hp2 H hH2 (fun k => pow2 hp2 (expo h k)) (r p)).1
  refine h1.trans ?_
  have : (Nat.card H : ℝ) ^ (-(4 : ℝ)) ≤ ((topP (ordTwo p) : ℕ) : ℝ) ^ (-(4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq.pos) (by exact_mod_cast hHq) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left this hC4]

/-- Dense: `p^{1/10} ≤ d(p)`. -/
theorem dense_rpow {p : ℕ} (hd : Dense p) : (p : ℝ) ^ (1 / 10 : ℝ) ≤ ordTwo p := by
  have h : (p : ℝ) ≤ (ordTwo p : ℝ) ^ (10 : ℝ) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hd.le
  calc (p : ℝ) ^ (1 / 10 : ℝ) ≤ ((ordTwo p : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = ordTwo p := by rw [← Real.rpow_mul (by positivity)]; norm_num

/-- `E_U f_p ≤ B₁/p` for a dense prime of layer `j`. -/
theorem EU_fP_le (hP : OddPrimes P) {B1 : ℝ}
    (hsingle : ∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ,
      (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H → ∀ c : ZMod p,
        (cnt H (fun _ : Fin K => (1 : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤ B1 / p)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hpP : p ∈ P) (hd : Dense p) :
    EU (S P Q K) (topBlock P Q p) (fP P Q K r p (topBlock P Q p)) ≤ B1 / p := by
  have h1 : EU (S P Q K) (topBlock P Q p) (fP P Q K r p (topBlock P Q p)) =
      EU (S P Q K) (topBlock P Q p + 1) (fun ω => if Ev r p ω then 1 else 0) := by
    rw [EU_succ]; rfl
  rw [h1]
  obtain ⟨H, hH, hEU⟩ := U_Ev (Q := Q) (K := K) hP hp2 hpP r (topBlock P Q p + 1)
    (fun q hq hqd => Nat.lt_succ_of_le (blockOf_le_topBlock hP hpP hq hqd))
  rw [hEU]
  exact hsingle p (Fact.out) H (by rw [hH]; exact dense_rpow hd) (r p)

/-- `E_U f_p f_{p'} ≤ B₂/(pp')` for distinct dense primes of one layer. -/
theorem EU_fP_pair (hP : OddPrimes P) {B2 : ℝ}
    (hpair : ∀ (p p' : ℕ) [NeZero p] [NeZero p'], p.Prime → p'.Prime → p ≠ p' →
      ∀ H : Subgroup (ZMod p × ZMod p')ˣ,
        (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H) → (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H) →
        ∀ (c₁ : ZMod p) (c₂ : ZMod p'), (cnt2 H K c₁ c₂ : ℝ) / (Nat.card H : ℝ) ^ K ≤ B2 / (p * p'))
    {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] (hp2 : p ≠ 2) (hp'2 : p' ≠ 2) (hpP : p ∈ P) (hp'P : p' ∈ P)
    (hpp' : p ≠ p') (hd : Dense p) (hd' : Dense p') (j : ℕ) (hj : topBlock P Q p = j)
    (hj' : topBlock P Q p' = j) :
    EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) ≤ B2 / (p * p') := by
  obtain ⟨H, hH1, hH2, hE⟩ := U_pair (Q := Q) (K := K) hP hp2 hp'2 hpP hp'P r j
    (fun q hq hqd => hj ▸ blockOf_le_topBlock hP hpP hq hqd)
    (fun q hq hqd => hj' ▸ blockOf_le_topBlock hP hp'P hq hqd)
  have hEU : EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) =
      (∑ h ∈ Ω (S P Q K) j, ∑ v ∈ S P Q K j, ∑ v' ∈ S P Q K j,
          (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) *
          (if Ev r p' (Fin.snoc h v' : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
        ((Ω (S P Q K) j).card * (S P Q K j).card * (S P Q K j).card) := by
    unfold EU fP
    have e : ∀ h : Fin j → Fin K → ZMod (bigM P),
        (∑ v ∈ S P Q K j, (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
            (S P Q K j).card *
          ((∑ v ∈ S P Q K j, (if Ev r p' (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
            (S P Q K j).card) =
        (∑ v ∈ S P Q K j, ∑ v' ∈ S P Q K j,
          (if Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0) *
          (if Ev r p' (Fin.snoc h v' : Fin (j + 1) → Fin K → ZMod (bigM P)) then (1 : ℝ) else 0)) /
          ((S P Q K j).card * (S P Q K j).card) := by
      intro h; rw [div_mul_div_comm, Finset.sum_mul_sum]
    simp only [e]
    rw [← Finset.sum_div, div_div]
    congr 1; ring
  rw [hEU, hE]
  exact hpair p p' (Fact.out) (Fact.out) hpp' H ((dense_rpow hd).trans (by exact_mod_cast hH1))
    ((dense_rpow hd').trans (by exact_mod_cast hH2)) (r p) (r p')

end Erdos10.E0.Avoid

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

theorem EU_smul' {V : Type*} [DecidableEq V] (S' : ℕ → Finset V) (n : ℕ) (c : ℝ)
    (f : (Fin n → V) → ℝ) : EU S' n (fun ω => c * f ω) = c * EU S' n f := by
  unfold EU; rw [← Finset.mul_sum, mul_div_assoc]

theorem prime_lt_of_layer {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q ∣ ordTwo p) : q < p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ordTwo p ∣ p - 1 := by
    rw [ordTwo]
    exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp2)
  have h2 := hp.two_le
  have h3 : q ≤ p - 1 := Nat.le_of_dvd (by omega) (hq.trans h1)
  omega

/-- **Leak of one dense layer**. -/
theorem layer_leak (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    {C4 B1 B2 : ℝ} (hC4 : 0 ≤ C4) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hatom : AtomAt K C4)
    (hsingle : ∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ,
      (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H → ∀ c : ZMod p,
        (cnt H (fun _ : Fin K => (1 : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤ B1 / p)
    (hpair : ∀ (p p' : ℕ) [NeZero p] [NeZero p'], p.Prime → p'.Prime → p ≠ p' →
      ∀ H : Subgroup (ZMod p × ZMod p')ˣ,
        (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H) → (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H) →
        ∀ (c₁ : ZMod p) (c₂ : ZMod p'), (cnt2 H K c₁ c₂ : ℝ) / (Nat.card H : ℝ) ^ K ≤ B2 / (p * p'))
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ nb P Q) :
    Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (liftD (badInd P Pc Q K r j)) ≤
      1 / (δ P Q j * (1 - δ P Q j)) * cdom P Pc Q K r 0 *
        (B2 * (∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) ^ 2 +
          B1 * ((∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) / (qOf P Q j : ℝ) +
            C4 * ((qOf P Q j : ℕ) : ℝ) ^ (-(4 : ℝ)) * ∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p)) := by
  have hκ := isKernel (r := r) (Pc := Pc) hQ hG
  have hS : ∀ i, (S P Q K i).Nonempty := fun i => S_nonempty i
  obtain ⟨hδ0, hδ1⟩ := δ_pos_lt (P := P) hQ j
  set δj := δ P Q j
  set q := qOf P Q j
  set L := layer P Pc Q j
  set W := ∑ p ∈ L, theta Q (ordTwo p) / p
  have hc0 : 0 ≤ cdom P Pc Q K r 0 := le_trans zero_le_one (cdom_ge_one hQ hG 0)
  have hjN : j + 1 ≤ nb P Q + 1 := by omega
  have hj0 : j ≠ 0 := by omega
  -- facts about layer members
  have hmem : ∀ p ∈ L, p ∈ P ∧ p.Prime ∧ p ≠ 2 ∧ Dense p ∧ topBlock P Q p = j ∧ topP (ordTwo p) = q ∧
      q < p := by
    intro p hp
    obtain ⟨hpPc, hd, hns, htop⟩ := Finset.mem_filter.1 hp
    have hpP := hPc hpPc
    obtain ⟨hq, hqd⟩ := topP_spec hP hpP
    have hQq : Q < topP (ordTwo p) := by
      by_contra hle; push_neg at hle
      exact hns ((smooth_iff_topP (two_le_ordTwo hP hpP)).2 hle)
    have hqeq : topP (ordTwo p) = q := by
      simp only [q]; rw [← htop]; exact (qOf_blockOf hP hq (hqd.trans (ordTwo_dvd_bigM hpP)) hQq).symm
    exact ⟨hpP, (hP p hpP).1, (hP p hpP).2, hd, htop, hqeq,
      hqeq ▸ prime_lt_of_layer (hP p hpP).1 (hP p hpP).2 hqd⟩
  -- step 1: leak ≤ E α² / (δ(1−δ))
  have h1 : Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (liftD (badInd P Pc Q K r j)) ≤
      Enu (S P Q K) (κ P Pc Q K r) j (fun h => alpha (S P Q K) j (bad P Pc Q K r j) h ^ 2 / (δj * (1 - δj))) := by
    unfold liftD
    rw [dif_pos hjN]
    exact Enu_bad_le hκ hS j (bad P Pc Q K r j) hδ0 (by linarith)
      (fun h _ v _ => by unfold κ; rw [if_neg hj0]) (nb P Q + 1) hjN
  refine h1.trans ?_
  have h2 : Enu (S P Q K) (κ P Pc Q K r) j (fun h => alpha (S P Q K) j (bad P Pc Q K r j) h ^ 2 / (δj * (1 - δj))) =
      1 / (δj * (1 - δj)) * Enu (S P Q K) (κ P Pc Q K r) j (fun h => alpha (S P Q K) j (bad P Pc Q K r j) h ^ 2) := by
    rw [← Enu_smul]; congr 1; funext h; ring
  rw [h2, mul_assoc]
  have hδpos : 0 < 1 / (δj * (1 - δj)) := by
    have : 0 < 1 - δj := by linarith
    positivity
  apply mul_le_mul_of_nonneg_left _ hδpos.le
  -- step 2: α² ≤ ∑∑ f f'
  have h3 : Enu (S P Q K) (κ P Pc Q K r) j (fun h => alpha (S P Q K) j (bad P Pc Q K r j) h ^ 2) ≤
      ∑ p ∈ L, ∑ p' ∈ L, Enu (S P Q K) (κ P Pc Q K r) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) := by
    have e : Enu (S P Q K) (κ P Pc Q K r) j (fun h => ∑ p ∈ L, ∑ p' ∈ L, fP P Q K r p j h * fP P Q K r p' j h) =
        ∑ p ∈ L, ∑ p' ∈ L, Enu (S P Q K) (κ P Pc Q K r) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) := by
      rw [Enu_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Enu_sum]
    rw [← e]
    apply Enu_mono hκ
    intro h _
    have ha := alpha_le_sum (Pc := Pc) (r := r) (Q := Q) j h
    have ha0 : 0 ≤ alpha (S P Q K) j (bad P Pc Q K r j) h := alpha_nonneg _ _ _ _
    calc alpha (S P Q K) j (bad P Pc Q K r j) h ^ 2 ≤ (∑ p ∈ L, fP P Q K r p j h) ^ 2 :=
          pow_le_pow_left₀ ha0 ha 2
      _ = ∑ p ∈ L, ∑ p' ∈ L, fP P Q K r p j h * fP P Q K r p' j h := by
          rw [sq, Finset.sum_mul_sum]
  refine h3.trans ?_
  -- step 3: each pair
  have hpairb : ∀ p ∈ L, ∀ p' ∈ L,
      Enu (S P Q K) (κ P Pc Q K r) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) ≤
        (if p = p' then cdom P Pc Q K r 0 * theta Q (ordTwo p) * ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p))
          else 0) +
        cdom P Pc Q K r 0 * (theta Q (ordTwo p) / p) * (theta Q (ordTwo p') / p') * B2 := by
    intro p hp p' hp'
    obtain ⟨hpP, hpp, hp2, hd, htop, hqe, hqp⟩ := hmem p hp
    obtain ⟨hp'P, hp'p, hp'2, hd', htop', hqe', hqp'⟩ := hmem p' hp'
    haveI : Fact p.Prime := ⟨hpp⟩
    haveI : Fact p'.Prime := ⟨hp'p⟩
    have hθ := theta_nonneg Q (ordTwo p)
    have hθ' := theta_nonneg Q (ordTwo p')
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp'0 : (0 : ℝ) < p' := by exact_mod_cast hp'p.pos
    have hdom := Enu_le_dom hκ hS (cdom P Pc Q K r) (fun i h _ v _ => κ_le_cdom hQ i h v)
      (meets P Q p ∪ meets P Q p') j (fun h => fP P Q K r p j h * fP P Q K r p' j h)
      (fun h _ => mul_nonneg (fP_nonneg _ _ _) (fP_nonneg _ _ _))
      (by
        intro h hh h' hh' hag
        simp only
        rw [fP_depOn hP hp2 hpP j Finset.subset_union_left hh hh' hag,
          fP_depOn hP hp'2 hp'P j Finset.subset_union_right hh hh' hag])
    have hEU0 : 0 ≤ EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) :=
      EU_nonneg _ _ (fun h _ => mul_nonneg (fP_nonneg _ _ _) (fP_nonneg _ _ _))
    by_cases hpp' : p = p'
    · subst hpp'
      rw [if_pos rfl]
      have hdom1 := Enu_le_dom hκ hS (cdom P Pc Q K r) (fun i h _ v _ => κ_le_cdom hQ i h v)
        (meets P Q p) j (fun h => fP P Q K r p j h * fP P Q K r p j h)
        (fun h _ => mul_nonneg (fP_nonneg _ _ _) (fP_nonneg _ _ _))
        (by
          intro h hh h' hh' hag
          simp only
          rw [fP_depOn hP hp2 hpP j subset_rfl hh hh' hag])
      have hprod := prod_cdom_meets (r := r) (Pc := Pc) (K := K) hP hQ hG hpP
        ((meets P Q p).filter (· < j)) (Finset.filter_subset _ _)
      have hfle : ∀ h, fP P Q K r p j h ≤ 1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ)) := by
        intro h
        have := fP_le (Q := Q) (r := r) hP hC4 hatom hp2 hpP (htop ▸ h)
        rw [hqe] at this
        subst htop
        exact this
      have hEUf : EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p j h) ≤
          (1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p) := by
        calc EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p j h)
            ≤ EU (S P Q K) j (fun h => (1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * fP P Q K r p j h) :=
              EU_mono _ _ (fun h _ => mul_le_mul_of_nonneg_right (hfle h) (fP_nonneg _ _ _))
          _ = (1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * EU (S P Q K) j (fP P Q K r p j) := EU_smul' _ _ _ _
          _ ≤ (1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p) := by
              apply mul_le_mul_of_nonneg_left
              · have := EU_fP_le (Q := Q) (r := r) hP hsingle hp2 hpP hd
                rw [htop] at this; exact this
              · positivity
      have hEU1 : 0 ≤ EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p j h) :=
        EU_nonneg _ _ (fun h _ => mul_nonneg (fP_nonneg _ _ _) (fP_nonneg _ _ _))
      have hlast : 0 ≤ cdom P Pc Q K r 0 * (theta Q (ordTwo p) / p) * (theta Q (ordTwo p) / p) * B2 := by
        positivity
      calc _ ≤ (∏ i ∈ (meets P Q p).filter (· < j), cdom P Pc Q K r i) *
            EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p j h) := hdom1
        _ ≤ (cdom P Pc Q K r 0 * theta Q (ordTwo p)) *
            ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p)) :=
            mul_le_mul hprod hEUf hEU1 (mul_nonneg hc0 hθ)
        _ ≤ _ := by linarith
    · rw [if_neg hpp', zero_add]
      have hprod := prod_cdom_two (r := r) (Pc := Pc) (K := K) hP hQ hG hpP hp'P
        ((meets P Q p ∪ meets P Q p').filter (· < j)) (Finset.filter_subset _ _)
      have hEUp := EU_fP_pair (Q := Q) (r := r) hP hpair hp2 hp'2 hpP hp'P hpp' hd hd' j htop htop'
      calc _ ≤ (∏ i ∈ (meets P Q p ∪ meets P Q p').filter (· < j), cdom P Pc Q K r i) *
            EU (S P Q K) j (fun h => fP P Q K r p j h * fP P Q K r p' j h) := hdom
        _ ≤ (cdom P Pc Q K r 0 * theta Q (ordTwo p) * theta Q (ordTwo p')) * (B2 / (p * p')) :=
            mul_le_mul hprod hEUp hEU0 (mul_nonneg (mul_nonneg hc0 hθ) hθ')
        _ = _ := by field_simp
  -- step 4: sum
  calc ∑ p ∈ L, ∑ p' ∈ L, Enu (S P Q K) (κ P Pc Q K r) j (fun h => fP P Q K r p j h * fP P Q K r p' j h)
      ≤ ∑ p ∈ L, ∑ p' ∈ L, ((if p = p' then cdom P Pc Q K r 0 * theta Q (ordTwo p) *
            ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p)) else 0) +
          cdom P Pc Q K r 0 * (theta Q (ordTwo p) / p) * (theta Q (ordTwo p') / p') * B2) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hpairb p hp p' hp'
    _ = ∑ p ∈ L, cdom P Pc Q K r 0 * theta Q (ordTwo p) * ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p)) +
          cdom P Pc Q K r 0 * B2 * W ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, if_true]
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [if_pos hp]
        · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p' _ => ?_
          ring
    _ ≤ cdom P Pc Q K r 0 * (B2 * W ^ 2 + B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W)) := by
        have hdiag : ∑ p ∈ L, cdom P Pc Q K r 0 * theta Q (ordTwo p) *
            ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p)) ≤
            cdom P Pc Q K r 0 * (B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W)) := by
          rw [show cdom P Pc Q K r 0 * (B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W)) =
              ∑ p ∈ L, cdom P Pc Q K r 0 * B1 * (theta Q (ordTwo p) / p) * (1 / q + C4 * (q : ℝ) ^ (-(4 : ℝ))) by
            have e2 : ∀ p : ℕ, cdom P Pc Q K r 0 * B1 * (theta Q (ordTwo p) / p) * (1 / q + C4 * (q : ℝ) ^ (-(4 : ℝ))) =
                (cdom P Pc Q K r 0 * B1 * (1 / q + C4 * (q : ℝ) ^ (-(4 : ℝ)))) * (theta Q (ordTwo p) / p) := by
              intro p; ring
            simp only [e2, ← Finset.mul_sum]
            simp only [W]; ring]
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpP, hpp, hp2, hd, htop, hqe, hqp⟩ := hmem p hp
          have hθ := theta_nonneg Q (ordTwo p)
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have hq0 : (0 : ℝ) < q := by
            have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (by
              have := (topP_spec hP hpP).1.pos; rw [hqe] at this; exact this)
            exact_mod_cast this
          have hpq : (1 : ℝ) / p ≤ 1 / q := one_div_le_one_div_of_le hq0 (by exact_mod_cast hqp.le)
          have hC4q : 0 ≤ C4 * (q : ℝ) ^ (-(4 : ℝ)) := by positivity
          have : cdom P Pc Q K r 0 * theta Q (ordTwo p) * ((1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) * (B1 / p)) =
              cdom P Pc Q K r 0 * B1 * (theta Q (ordTwo p) / p) * (1 / p + C4 * (q : ℝ) ^ (-(4 : ℝ))) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith [hdiag]

end Erdos10.E0.Avoid
