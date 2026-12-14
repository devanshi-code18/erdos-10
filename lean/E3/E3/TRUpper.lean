import E3.TRTailMain
import E3.Complete
import E3.MSPMeans
import E3.MainS

/-!
# Theorem R: `CondUpperR`

`condUpper_of : BourgainArbitrary → BetaSieveFL → TRMassR → CondUpperR`.

Conditioning on `j mod t_p` (on which `p ∣ m` depends), the joint law of the `P'_p`-hits on each
cell is the level-of-distribution law of `level_cell` (since `gcd(t_p, t_q) = 1` for `q ∈ P'_p`); the
upper β-sieve tree (parity `0`) then gives `Pr(p ∣ m, (m, P'_p) = 1) ≤ 1.01 V(P'_p) Pr(p ∣ m)`.
-/

namespace E3

namespace R

open Finset Real

lemma ord2_dvd_mul_tR (p M : ℕ) (hM : 0 < M) : ord2 p ∣ M * tR M p := by
  unfold tR
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right (ord2 p) M
  obtain ⟨o', ho'⟩ := Nat.gcd_dvd_left (ord2 p) M
  set g := Nat.gcd (ord2 p) M with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hM
  have hdiv : ord2 p / g = o' := by
    conv_lhs => rw [ho']
    exact Nat.mul_div_cancel_left o' hg0
  rw [hdiv]
  refine ⟨m', ?_⟩
  conv_lhs => rw [hm']
  conv_rhs => rw [ho']
  ring

/-- `p ∣ m` depends on `j` only through `j mod t_p`. -/
lemma hitR_mod {K : ℕ} (p n M : ℕ) (hM : 0 < M) (β j : Fin K → ℕ) :
    hitR p n M β j ↔ hitR p n M β (fun i => j i % tR M p) := by
  unfold hitR
  have h : ∀ i, 2 ^ (β i + 1 + M * j i) % p = 2 ^ (β i + 1 + M * (j i % tR M p)) % p := by
    intro i
    apply pow_mod_ord
    obtain ⟨k, hk⟩ := ord2_dvd_mul_tR p M hM
    have e : M * j i = M * (j i % tR M p) + (M * tR M p) * (j i / tR M p) := by
      conv_lhs => rw [← Nat.mod_add_div (j i) (tR M p)]
      ring
    rw [e, hk]
    rw [show β i + 1 + (M * (j i % tR M p) + ord2 p * k * (j i / tR M p))
        = (β i + 1 + M * (j i % tR M p)) + ord2 p * (k * (j i / tR M p)) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_nat_mod]

/-- Counting over the box cell by cell. -/
lemma card_filter_cells {K : ℕ} (J t : ℕ) (ht : 0 < t) (ev : (Fin K → ℕ) → Prop) [DecidablePred ev] :
    ((box K J).filter ev).card
      = ∑ r ∈ box K t, ((E3.MS.cellBox K J (fun _ => t) r).filter ev).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun j => fun i => j i % t) (t := box K t)]
  · refine sum_congr rfl (fun r hr => ?_)
    congr 1
    ext j
    have hr' : ∀ i, r i < t := fun i => by
      have := Fintype.mem_piFinset.1 hr i; exact mem_range.1 this
    simp only [mem_filter, E3.MS.cellBox]
    constructor
    · rintro ⟨⟨hj, hev⟩, hf⟩
      refine ⟨⟨hj, fun i => ?_⟩, hev⟩
      rw [Nat.mod_eq_of_lt (hr' i)]; exact congrFun hf i
    · rintro ⟨⟨hj, hc⟩, hev⟩
      refine ⟨⟨hj, hev⟩, funext fun i => ?_⟩
      have := hc i; rw [Nat.mod_eq_of_lt (hr' i)] at this; exact this
  · intro j _
    rw [mem_coe, box, Fintype.mem_piFinset]
    exact fun i => mem_range.2 (Nat.mod_lt _ ht)

open Classical in
lemma cell_filter_hit {K : ℕ} (p n M J : ℕ) (hM : 0 < M) (β r : Fin K → ℕ) (hr : ∀ i, r i < tR M p)
    (ev : (Fin K → ℕ) → Prop) [DecidablePred ev] :
    (E3.MS.cellBox K J (fun _ => tR M p) r).filter (fun j => hitR p n M β j ∧ ev j)
      = if hitR p n M β r then (E3.MS.cellBox K J (fun _ => tR M p) r).filter ev else ∅ := by
  have hmod : ∀ j ∈ E3.MS.cellBox K J (fun _ => tR M p) r, (fun i => j i % tR M p) = r := by
    intro j hj
    simp only [E3.MS.cellBox, mem_filter] at hj
    funext i
    have := hj.2 i; rwa [Nat.mod_eq_of_lt (hr i)] at this
  split_ifs with h
  · ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hj, _, he⟩; exact ⟨hj, he⟩
    · rintro ⟨hj, he⟩
      refine ⟨hj, ?_, he⟩
      rw [hitR_mod p n M hM, hmod j hj]; exact h
  · ext j
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hj hp
    rw [hitR_mod p n M hM, hmod j hj] at hp
    exact absurd hp h

open Classical in
lemma cell_filter_hit_only {K : ℕ} (p n M J : ℕ) (hM : 0 < M) (β r : Fin K → ℕ) (hr : ∀ i, r i < tR M p) :
    (E3.MS.cellBox K J (fun _ => tR M p) r).filter (fun j => hitR p n M β j)
      = if hitR p n M β r then E3.MS.cellBox K J (fun _ => tR M p) r else ∅ := by
  have hmod : ∀ j ∈ E3.MS.cellBox K J (fun _ => tR M p) r, (fun i => j i % tR M p) = r := by
    intro j hj
    simp only [E3.MS.cellBox, mem_filter] at hj
    funext i
    have := hj.2 i; rwa [Nat.mod_eq_of_lt (hr i)] at this
  split_ifs with h
  · apply Finset.filter_true_of_mem
    intro j hj
    rw [hitR_mod p n M hM, hmod j hj]; exact h
  · apply Finset.filter_false_of_mem
    intro j hj hp
    rw [hitR_mod p n M hM, hmod j hj] at hp
    exact h hp

open Classical in
/-- **Joint level**: on each cell the `S`-hits follow the level law, so the same holds jointly with
`p ∣ m`. -/
lemma joint_level {K : ℕ} (p n M J : ℕ) (hM : 0 < M) (hJ : 1 ≤ J) (ht : 0 < tR M p) (β : Fin K → ℕ)
    (S : Finset ℕ) (N η : ℝ)
    (hcell : ∀ r ∈ box K (tR M p),
      |N * (((E3.MS.cellBox K J (fun _ => tR M p) r).filter (fun j => ∀ q ∈ S, hitR q n M β j)).card : ℝ)
        - ((E3.MS.cellBox K J (fun _ => tR M p) r).card : ℝ)|
        ≤ ((E3.MS.cellBox K J (fun _ => tR M p) r).card : ℝ) * η) :
    |N * probJ J (fun j => hitR p n M β j ∧ ∀ q ∈ S, hitR q n M β j) - probJ J (fun j => hitR p n M β j)|
      ≤ η * probJ J (fun j => hitR p n M β j) := by
  have hr : ∀ r ∈ box K (tR M p), ∀ i, r i < tR M p := fun r hr i => mem_range.1 (Fintype.mem_piFinset.1 hr i)
  have hc1 : (((box K J).filter (fun j => hitR p n M β j ∧ ∀ q ∈ S, hitR q n M β j)).card : ℝ)
      = ∑ r ∈ box K (tR M p), (if hitR p n M β r then
          (((E3.MS.cellBox K J (fun _ => tR M p) r).filter (fun j => ∀ q ∈ S, hitR q n M β j)).card : ℝ) else 0) := by
    rw [card_filter_cells J (tR M p) ht]
    push_cast
    refine sum_congr rfl (fun r hrm => ?_)
    rw [cell_filter_hit p n M J hM β r (hr r hrm)]
    split_ifs <;> simp
  have hc2 : (((box K J).filter (fun j => hitR p n M β j)).card : ℝ)
      = ∑ r ∈ box K (tR M p), (if hitR p n M β r then ((E3.MS.cellBox K J (fun _ => tR M p) r).card : ℝ) else 0) := by
    rw [card_filter_cells J (tR M p) ht]
    push_cast
    refine sum_congr rfl (fun r hrm => ?_)
    rw [cell_filter_hit_only p n M J hM β r (hr r hrm)]
    split_ifs <;> simp
  have hJK : (0 : ℝ) < (J : ℝ) ^ K := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    positivity
  unfold probJ
  rw [hc1, hc2]
  rw [mul_div_assoc', ← sub_div, abs_div, abs_of_pos hJK, mul_div_assoc', div_le_div_iff_of_pos_right hJK]
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r hrm => ?_))
  split_ifs with h
  · have := hcell r hrm
    rw [mul_comm η]; exact this
  · simp

open Classical in
/-- Even stops (upper sieve), with a scale `w`. -/
theorem stops_up (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (D : ℝ) (M : ℕ) (ε : ℝ) (sm : ℕ) (hsm : 0 < sm)
    (w : ℝ) (hw : 0 ≤ w) (pr : Finset ℕ → ℝ) (hpr0 : ∀ d, 0 ≤ pr d) (hmono : ∀ d a, a ∈ d → pr d ≤ pr (d.erase a))
    (hT : ∀ S ∈ treeR P D 0 M ε sm, pr S ≤ 2 * w * (1 / ∏ s ∈ S, (s : ℝ)))
    (hsp : ∀ d ∈ E3.RT.bdry P (treeR P D 0 M ε sm), spreadR M ε d → d.card = sm →
      pr d ≤ 2 * w * (1 / ∏ s ∈ d, (s : ℝ))) :
    ∑ d ∈ (E3.RT.bdry P (treeR P D 0 M ε sm)).filter (fun d => Even d.card), pr d
      ≤ 2 * w * (∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
          ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)),
            (1 : ℝ) / ∏ s ∈ S, (s : ℝ))
        + 2 * w * ∑ d ∈ P.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) := by
  set T := treeR P D 0 M ε sm
  set B := (E3.RT.bdry P T).filter (fun d => Even d.card)
  -- data of a stop
  have hdata : ∀ d ∈ B, ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ d.erase a ∈ T ∧ d ⊆ P ∧
      (¬ spreadR M ε d ∨ (spreadR M ε d ∧ d.card = sm)) := by
    intro d hd
    obtain ⟨hdP, a, ha, hmin, haT, hfail⟩ := bdry_fail (mem_filter.1 hd).1
    have hodd := (mem_filter.1 hd).2
    have hcard : (d.erase a).card + 1 = d.card := card_erase_add_one ha
    have hins : insert a (d.erase a) = d := insert_erase ha
    refine ⟨a, ha, hmin, haT, hdP, ?_⟩
    have hgate : gateQ D 0 (d.erase a) a := by
      intro h1
      exfalso
      obtain ⟨k, hk⟩ := hodd
      have : 1 ≤ d.card := card_pos.2 ⟨a, ha⟩
      omega
    have hTsp := treeR_spread hsm haT
    by_cases hs : spreadR M ε d
    · right
      refine ⟨hs, ?_⟩
      have : ¬ (d.erase a).card + 1 < sm := fun h => hfail ⟨hgate, by rw [hins]; exact hs, h⟩
      omega
    · left; exact hs
  let mn : Finset ℕ → ℕ := fun d => if h : d.Nonempty then d.min' h else 0
  have hmn : ∀ d ∈ B, ∃ a ∈ d, (∀ x ∈ d, a ≤ x) ∧ mn d = a := by
    intro d hd
    obtain ⟨a, ha, hmin, -⟩ := hdata d hd
    have hne : d.Nonempty := ⟨a, ha⟩
    refine ⟨a, ha, hmin, ?_⟩
    simp only [mn, dif_pos hne]
    exact le_antisymm (min'_le d a ha) (hmin _ (min'_mem d hne))
  have hdata' : ∀ d ∈ B, mn d ∈ d ∧ (∀ x ∈ d, mn d ≤ x) ∧ d.erase (mn d) ∈ T ∧ d ⊆ P ∧
      (¬ spreadR M ε d ∨ (spreadR M ε d ∧ d.card = sm)) := by
    intro d hd
    obtain ⟨a, ha, hmin, haT, hdP, hcase⟩ := hdata d hd
    obtain ⟨a', ha', hmin', hmn'⟩ := hmn d hd
    have : a = a' := le_antisymm (hmin a' ha') (hmin' a ha)
    rw [hmn', ← this]
    exact ⟨ha, hmin, haT, hdP, hcase⟩
  rw [← sum_filter_add_sum_filter_not B (fun d => ¬ spreadR M ε d)]
  apply add_le_add
  · -- non-spread stops
    have h1 : ∀ d ∈ B.filter (fun d => ¬ spreadR M ε d), pr d ≤ 2 * w * (1 / ∏ s ∈ d.erase (mn d), (s : ℝ)) := by
      intro d hd
      obtain ⟨hmem, _, hT', _, _⟩ := hdata' d (mem_filter.1 hd).1
      exact (hmono d (mn d) hmem).trans (hT _ hT')
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hrhs : ∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ)
        = ∑ x ∈ ((P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm)) ×ˢ P).filter
            (fun x => (∀ s ∈ x.1, x.2 < s) ∧ ¬ spreadR M ε (insert x.2 x.1)), (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ) := by
      conv_rhs => rw [sum_filter, sum_product]
      refine sum_congr rfl (fun S _ => ?_)
      rw [sum_filter]
    rw [hrhs]
    have hinj : Set.InjOn (fun d : Finset ℕ => (d.erase (mn d), mn d)) ↑(B.filter (fun d => ¬ spreadR M ε d)) := by
      intro d₁ h₁ d₂ h₂ h
      rw [mem_coe] at h₁ h₂
      have e1 := (hdata' d₁ (mem_filter.1 h₁).1).1
      have e2 := (hdata' d₂ (mem_filter.1 h₂).1).1
      simp only [Prod.mk.injEq] at h
      rw [← insert_erase e1, ← insert_erase e2, h.1, h.2]
    have himg := sum_image (f := fun x : Finset ℕ × ℕ => (1 : ℝ) / ∏ s ∈ x.1, (s : ℝ)) hinj
    rw [← himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      obtain ⟨hmem, hmin, hT', hdP, _⟩ := hdata' d (mem_filter.1 hd).1
      have hns := (mem_filter.1 hd).2
      obtain ⟨hsp', hcard⟩ := treeR_spread hsm hT'
      simp only [mem_filter, mem_product, mem_powerset]
      refine ⟨⟨⟨(erase_subset _ _).trans hdP, hsp', hcard⟩, hdP hmem⟩, ?_, ?_⟩
      · intro s hs
        exact lt_of_le_of_ne (hmin s (mem_of_mem_erase hs)) (Ne.symm (ne_of_mem_erase hs))
      · rw [insert_erase hmem]; exact hns
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  · -- spread full-size stops
    have h1 : ∀ d ∈ B.filter (fun d => ¬ ¬ spreadR M ε d), pr d ≤ 2 * w * (1 / ∏ s ∈ d, (s : ℝ)) := by
      intro d hd
      have hdB := (mem_filter.1 hd).1
      obtain ⟨_, _, _, _, hcase⟩ := hdata' d hdB
      have hs : spreadR M ε d := by have := (mem_filter.1 hd).2; push_neg at this; exact this
      rcases hcase with h | ⟨_, hc⟩
      · exact absurd hs h
      · exact hsp d (mem_filter.1 hdB).1 hs hc
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      have hdB := (mem_filter.1 hd).1
      obtain ⟨_, _, _, hdP, hcase⟩ := hdata' d hdB
      have hs : spreadR M ε d := by have := (mem_filter.1 hd).2; push_neg at this; exact this
      rcases hcase with h | ⟨_, hc⟩
      · exact absurd hs h
      · simp only [mem_filter, mem_powerset]; exact ⟨hdP, hc⟩
    · intro x _ _
      apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)


open Classical in
lemma NS_mono (P' P : Finset ℕ) (h : P' ⊆ P) (M : ℕ) (ε : ℝ) (sm : ℕ) :
    (∑ S ∈ P'.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P'.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ))
      ≤ ∑ S ∈ P.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ) := by
  have hnn : ∀ S : Finset ℕ, 0 ≤ (1 : ℝ) / ∏ s ∈ S, (s : ℝ) := fun S => by
    apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc _ ≤ ∑ S ∈ P'.powerset.filter (fun S => spreadR M ε S ∧ S.card < sm),
        ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR M ε (insert q S)), (1 : ℝ) / ∏ s ∈ S, (s : ℝ) := by
        apply sum_le_sum; intro S _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun _ _ _ => hnn S)
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro S hS
          simp only [mem_filter, mem_powerset] at hS ⊢
          exact ⟨hS.1.trans h, hS.2⟩
        · intro S _ _; exact sum_nonneg (fun _ _ => hnn S)

open Classical in
lemma SZ_mono (P' P : Finset ℕ) (h : P' ⊆ P) (sm : ℕ) :
    (∑ d ∈ P'.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ))
      ≤ ∑ d ∈ P.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS ⊢
    exact ⟨hS.1.trans h, hS.2⟩
  · intro S _ _
    apply div_nonneg zero_le_one; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma Pi_mono (P' P : Finset ℕ) (h : P' ⊆ P) :
    ∏ p ∈ P', (1 + 1 / (p : ℝ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  rw [← prod_sdiff h]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ P \ P', (1 + 1 / (p : ℝ)) := by
    calc (1 : ℝ) = ∏ p ∈ P \ P', (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith)
  have h0 : 0 ≤ ∏ p ∈ P', (1 + 1 / (p : ℝ)) := prod_nonneg (fun p _ => by positivity)
  nlinarith

lemma V_anti (P' P : Finset ℕ) (h : P' ⊆ P) (hP : ∀ p ∈ P, 1 ≤ p) : Vprod P ≤ Vprod P' := by
  unfold Vprod
  rw [← prod_sdiff h]
  have hf : ∀ p ∈ P, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have h2 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    have h3 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    constructor <;> linarith
  have h1 : ∏ p ∈ P \ P', (1 - 1 / (p : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun p hp => (hf p (mem_sdiff.1 hp).1).1) (fun p hp => (hf p (mem_sdiff.1 hp).1).2)
  have h0 : 0 ≤ ∏ p ∈ P', (1 - 1 / (p : ℝ)) := prod_nonneg (fun p hp => (hf p (h hp)).1)
  nlinarith

lemma cube_slack (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1 / 100) :
    ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
      (E : ℝ) ^ c * (((E : ℝ) ^ ((3 : ℝ) / 20) * (E : ℝ) ^ c) ^ 3 + 1) ≤ (E : ℝ) ^ ((3 : ℝ) / 5) := by
  refine ⟨Real.exp 10, fun E hE => ?_⟩
  have hE0 : (0 : ℝ) < E := lt_of_lt_of_le (Real.exp_pos 10) hE
  have hL : 10 ≤ Real.log E := by rw [Real.le_log_iff_exp_le hE0]; exact hE
  have hE1 : (1 : ℝ) ≤ E := le_trans (by have := Real.add_one_le_exp 10; linarith) hE
  have e1 : (E : ℝ) ^ c * ((E : ℝ) ^ ((3 : ℝ) / 20) * (E : ℝ) ^ c) ^ 3 = (E : ℝ) ^ (9 / 20 + 4 * c) := by
    rw [← Real.rpow_add hE0, ← Real.rpow_natCast, ← Real.rpow_mul hE0.le, ← Real.rpow_add hE0]
    congr 1; push_cast; ring
  have h1 : (E : ℝ) ^ (9 / 20 + 4 * c) ≤ (E : ℝ) ^ ((49 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
  have h2 : (E : ℝ) ^ c ≤ (E : ℝ) ^ ((49 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
  have h3 : (2 : ℝ) ≤ (E : ℝ) ^ ((11 : ℝ) / 100) := by
    rw [Real.rpow_def_of_pos hE0]
    have : Real.log 2 ≤ Real.log E * (11 / 100) := by
      have := Real.log_two_lt_d9; linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  have e2 : (E : ℝ) ^ ((3 : ℝ) / 5) = (E : ℝ) ^ ((11 : ℝ) / 100) * (E : ℝ) ^ ((49 : ℝ) / 100) := by
    rw [← Real.rpow_add hE0]; norm_num
  rw [mul_add, mul_one, e1, e2]
  have h4 : 0 ≤ (E : ℝ) ^ ((49 : ℝ) / 100) := by positivity
  nlinarith

open Classical in
lemma probJ_and_sub {K : ℕ} (P S : Finset ℕ) (hS : S ⊆ P) (J n M p : ℕ) (β : Fin K → ℕ) :
    probJ J (fun j => hitR p n M β j ∧ ∀ q ∈ S, hitR q n M β j)
      = ∑ j ∈ box K J, (if S ⊆ hitSet P n M β j then
          (if hitR p n M β j then 1 / (J : ℝ) ^ K else 0) else 0) := by
  rw [probJ_eq_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have hiff : (∀ q ∈ S, hitR q n M β j) ↔ S ⊆ hitSet P n M β j := by
    constructor
    · intro h q hq; exact mem_filter.2 ⟨hS hq, h q hq⟩
    · intro h q hq; exact (mem_filter.1 (h hq)).2
  by_cases h1 : hitR p n M β j <;> by_cases h2 : S ⊆ hitSet P n M β j <;> simp [h1, h2, hiff]

open Classical in
lemma probJ_and_avoid {K : ℕ} (P : Finset ℕ) (J n M p : ℕ) (β : Fin K → ℕ) :
    probJ J (fun j => hitR p n M β j ∧ ∀ q ∈ P, ¬ hitR q n M β j)
      = ∑ j ∈ box K J, (if hitSet P n M β j = ∅ then
          (if hitR p n M β j then 1 / (J : ℝ) ^ K else 0) else 0) := by
  rw [probJ_eq_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have hiff : (∀ q ∈ P, ¬ hitR q n M β j) ↔ hitSet P n M β j = ∅ := by
    rw [hitSet, filter_eq_empty_iff]
  by_cases h1 : hitR p n M β j <;> by_cases h2 : hitSet P n M β j = ∅ <;> simp [h1, h2, hiff]

lemma tR_pos_cu (M p : ℕ) (hM : 0 < M) (hp : p.Prime) (hp2 : p ≠ 2) : 0 < tR M p := by
  unfold tR
  exact Nat.div_pos (Nat.gcd_le_left _ (ord2_pos hp hp2)) (Nat.gcd_pos_of_pos_right _ hM)

lemma tR_le (M p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : tR M p ≤ p := by
  unfold tR
  exact (Nat.div_le_self _ _).trans (ord2_lt hp hp2).le

lemma div_nat_ge (J t : ℕ) (ht : 0 < t) : (J : ℝ) / t - 1 ≤ ((J / t : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod J t
  have h2 := Nat.mod_lt J ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [div_sub_one ht'.ne', div_le_iff₀ ht']
  have : (J : ℝ) = t * ((J / t : ℕ) : ℝ) + ((J % t : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h3 : ((J % t : ℕ) : ℝ) < t := by exact_mod_cast h2
  nlinarith

lemma UB_mem {E : ℕ} {ε₁ c : ℝ} {p : ℕ} (hp : p ∈ UB E ε₁ c) :
    p.Prime ∧ p ≠ 2 ∧ p ≤ ⌊(E : ℝ) ^ c⌋₊ := by
  unfold UB at hp
  rw [mem_filter, mem_range] at hp
  exact ⟨hp.2.1, hp.2.2.1, by omega⟩

set_option maxHeartbeats 16000000 in
open Classical in
/-- **`CondUpperR`** from Bourgain, the β-sieve fundamental lemma and the masses. -/
theorem condUpper_of (hB : BourgainArbitrary) (hFL : MS.BetaSieveFL) (hMass : TRMassR) : CondUpperR := by
  intro ε₁ hε₁ hε₁'
  have hε : 0 < epsR ε₁ := by unfold epsR; positivity
  obtain ⟨δ, hδ, hδ1, hlev⟩ := level_cell hB (epsR ε₁) hε
  refine ⟨2 * ⌈10 / δ⌉₊, fun K hK hKe => ?_⟩
  have hδK : 10 ≤ δ * K := by
    have h1 : 10 / δ ≤ (⌈10 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2 * ⌈10 / δ⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast hK
    push_cast at h2
    have h3 : 10 / δ ≤ K := by
      have : (0 : ℝ) ≤ ⌈10 / δ⌉₊ := Nat.cast_nonneg _
      linarith
    rw [div_le_iff₀ hδ] at h3; linarith
  obtain ⟨Kd, hKd1, hKd⟩ := MS.refMertens_filter_bounds
  obtain ⟨c₀, hc₀, hc₀1, hpar⟩ := fl_params (1 + Kd / Real.log 2)
    (le_add_of_nonneg_right (div_nonneg (by linarith) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le))
  refine ⟨c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨E₁, hE₁⟩ := hMass ε₁ hε₁ hε₁' c hc (hcc.trans hc₀1)
  obtain ⟨E₂, hE₂⟩ := eta_small K δ hδK (1 / 1000) (by norm_num)
  obtain ⟨E₃, hE₃⟩ := hpar c hc hcc
  obtain ⟨E₄, hE₄⟩ := cube_slack c hc (hcc.trans hc₀1)
  refine ⟨max (max E₁ E₂) (max E₃ E₄), fun E hE n β p hpUB => ?_⟩
  obtain ⟨hNS, hSZ, hEU, hVL, hJL⟩ := hE₁ E (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hE)
  have hη := hE₂ E (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hE)
  obtain ⟨hz2, hzD, hεF, hxD, hcube, hL140⟩ :=
    hE₃ E (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hE)
  have hslack := hE₄ E (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hE)
  -- notation
  set P := Ptail E ε₁ c with hPdef
  set P' := Pprime E ε₁ c p with hP'def
  set Y := Ypar E with hYdef
  set Mm := Mlcm Y with hMm
  set J := Jlen E with hJdef
  set sm := smaxR E with hsm
  set ε := epsR ε₁ with hεdef
  set D : ℝ := (E : ℝ) ^ ((3 : ℝ) / 20) with hDdef
  set x : ℝ := (E : ℝ) ^ c with hxdef
  set z : ℝ := (⌊x⌋₊ : ℝ) + 1 with hzdef
  set L := Real.log E with hLdef
  set η : ℝ := (2 : ℝ) ^ K * (2 ^ sm * (Y : ℝ) ^ (1 - δ * K)) with hηdef
  set T := treeR P' D 0 Mm ε sm with hTdef
  set G := P'.powerset.filter (MS.GateOK 10 D D 0 0) with hGdef
  set Pp := probJ J (fun j => hitR p n Mm β j) with hPpdef
  set pr : Finset ℕ → ℝ := fun S => probJ J (fun j => hitR p n Mm β j ∧ ∀ q ∈ S, hitR q n Mm β j) with hprdef
  set NS := ∑ S ∈ P'.powerset.filter (fun S => spreadR Mm ε S ∧ S.card < sm),
      ∑ q ∈ P'.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR Mm ε (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ) with hNSdef
  set SZ := ∑ d ∈ P'.powerset.filter (fun d => d.card = sm), (1 : ℝ) / ∏ s ∈ d, (s : ℝ) with hSZdef
  set Pi := ∏ q ∈ P', (1 + 1 / (q : ℝ)) with hPidef
  set V := Vprod P' with hVdef
  set εF := Real.exp (10 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10 with hεFdef
  -- basic facts
  have hE0 : (0 : ℝ) < E := by
    by_contra h; push_neg at h
    have : Real.log E ≤ 0 := Real.log_nonpos (by positivity) (by linarith); linarith
  have hE1 : (1 : ℝ) ≤ E := by
    by_contra h; push_neg at h
    have : Real.log E < 0 := Real.log_neg hE0 h; linarith
  have hY := Ypar_ge E (by linarith)
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hsm0 : 0 < sm := by
    rw [hsm]; unfold smaxR
    apply Nat.ceil_pos.2
    have : 1 < Real.log E := by linarith
    have := Real.log_pos this
    positivity
  have hP'P : P' ⊆ P := filter_subset _ _
  have hPp : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ Y < q ∧ (q : ℝ) ≤ x ∧ (q : ℝ) < z := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := Ptail_mem (hP'P hq)
    have h4 : (q : ℝ) ≤ x := le_trans (by exact_mod_cast h3) (Nat.floor_le (by positivity))
    have h5 : (q : ℝ) < z := by rw [hzdef]; exact_mod_cast Nat.lt_succ_of_le h3
    have hY2 : 2 ≤ Y := by
      have : (2 : ℝ) ≤ Y := by linarith
      exact_mod_cast this
    exact ⟨h1, by omega, h2, h4, h5⟩
  have hP1 : ∀ q ∈ P', 1 ≤ q := fun q hq => (hPp q hq).1.one_lt.le
  have hPall1 : ∀ q ∈ P, 1 ≤ q := fun q hq => (Ptail_mem hq).1.one_lt.le
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := le_trans (Real.one_le_rpow hE1 (by norm_num)) hJL
    exact_mod_cast this
  have hM0 : 0 < Mm := by
    rw [hMm]; unfold Mlcm
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]; simp
  obtain ⟨hpP, hp2, hpx⟩ := UB_mem hpUB
  have ht0 : 0 < tR Mm p := tR_pos_cu Mm p hM0 hpP hp2
  have htx : (tR Mm p : ℝ) ≤ x := by
    have h1 : (tR Mm p : ℝ) ≤ p := by exact_mod_cast tR_le Mm p hpP hp2
    have h2 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by rw [hxdef]; exact_mod_cast hpx
    exact le_trans h1 (le_trans h2 (Nat.floor_le (by positivity)))
  have hD1 : 1 ≤ D := Real.one_le_rpow hE1 (by norm_num)
  have hL0 : 0 < L := by linarith
  have hPp0 : 0 ≤ Pp := by rw [hPpdef]; exact probJ_nonneg _ _
  -- cell lengths
  have hlen : ∀ r : Fin K → ℕ, (∀ i, r i < tR Mm p) → ∀ i, (D * x) ^ 3 ≤ (progLen J (tR Mm p) (r i) : ℝ) := by
    intro r hr i
    have h1 : ((J / tR Mm p : ℕ) : ℝ) ≤ progLen J (tR Mm p) (r i) := by exact_mod_cast progLen_ge J _ _ (hr i)
    have h2 := div_nat_ge J (tR Mm p) ht0
    have ht' : (0 : ℝ) < tR Mm p := by exact_mod_cast ht0
    have h3 : (tR Mm p : ℝ) * ((D * x) ^ 3 + 1) ≤ J := by
      calc (tR Mm p : ℝ) * ((D * x) ^ 3 + 1) ≤ x * ((D * x) ^ 3 + 1) :=
            mul_le_mul_of_nonneg_right htx (by positivity)
        _ ≤ _ := hslack.trans hJL
    have h4 : (D * x) ^ 3 + 1 ≤ (J : ℝ) / tR Mm p := by rw [le_div_iff₀ ht']; linarith
    linarith
  -- joint level on spread sets with small product
  have hlevS : ∀ S ⊆ P', spreadR Mm ε S → S.card ≤ sm → ((∏ q ∈ S, q : ℕ) : ℝ) ≤ D * x →
      |pr S - MS.pS S * Pp| ≤ η * (MS.pS S * Pp) := by
    intro S hSP hsp hcard hprod
    have hSodd : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hPp q (hSP hq)).1, (hPp q (hSP hq)).2.1⟩
    have hcop : Nat.Coprime (tR Mm p) (S.lcm (tR Mm)) := by
      apply MSP.coprime_finset_lcm
      intro q hq
      have := (mem_filter.1 (hSP hq)).2
      exact this.symm
    have h2 := node_err_le S (Y : ℝ) (δ * K) hY1 (by linarith)
      (fun q hq => by exact_mod_cast (hPp q (hSP hq)).2.2.1)
    have h3 : (2 : ℝ) ^ S.card ≤ 2 ^ sm := pow_le_pow_right₀ (by norm_num) hcard
    have h4 : (2 : ℝ) ^ K * ∑ A ∈ S.powerset.filter (fun A => A.Nonempty), ((∏ q ∈ A, q : ℕ) : ℝ) ^ (1 - δ * K) ≤ η := by
      rw [hηdef]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have hjl := joint_level p n Mm J hM0 hJ1 ht0 β S ((∏ q ∈ S, q : ℕ) : ℝ) η (fun r hr => by
      have hr' : ∀ i, r i < tR Mm p := fun i => mem_range.1 (Fintype.mem_piFinset.1 hr i)
      have hc := hlev K Mm J n (tR Mm p) β r S hM0 ht0 hr' hSodd hsp hcop
        (fun i => le_trans (pow_le_pow_left₀ (by positivity) hprod 3) (hlen r hr' i))
      refine hc.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)))
    have hgN := pS_mul_prod S (fun q hq => (hSodd q hq).1.pos)
    have hg0 := pS_nonneg S
    have e : pr S - MS.pS S * Pp = MS.pS S * (((∏ q ∈ S, q : ℕ) : ℝ) * pr S - Pp) := by
      have : MS.pS S * ((∏ q ∈ S, q : ℕ) : ℝ) * pr S = pr S := by rw [hgN, one_mul]
      linarith [this]
    rw [e, abs_mul, abs_of_nonneg hg0]
    calc MS.pS S * |((∏ q ∈ S, q : ℕ) : ℝ) * pr S - Pp| ≤ MS.pS S * (η * Pp) :=
          mul_le_mul_of_nonneg_left hjl hg0
      _ = η * (MS.pS S * Pp) := by ring
  -- tree nodes
  have hTP : ∀ S ∈ T, S ⊆ P' := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hTprod : ∀ S ∈ T, (∏ q ∈ S, (q : ℝ)) ≤ D := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using hD1
    · have hch := (mem_filter.1 hS).2
      exact (prod_le_D D x 0 (by norm_num) hxD S
        (fun q hq => ⟨hP1 q (hTP S hS hq), (hPp q (hTP S hS hq)).2.2.2.1⟩)
        (fun q hq => (hch q hq).1)).1 hne
  have hTlev : ∀ S ∈ T, |pr S - MS.pS S * Pp| ≤ η * (MS.pS S * Pp) := by
    intro S hS
    obtain ⟨hsp, hcard⟩ := treeR_spread hsm0 hS
    apply hlevS S (hTP S hS) hsp hcard.le
    rw [Nat.cast_prod]
    exact (hTprod S hS).trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hE1 hc.le))
  have hη1 : η ≤ 1 := by
    have : (1 : ℝ) / 1000 * L ^ (-(2 : ℝ)) ≤ 1 := by
      have : L ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      linarith
    linarith
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  -- step 1: tree inequality
  have hA := E3.RT.avg_upper P' T (treeR_prefixClosed P' D 0 Mm ε sm) (box K J)
    (fun j => if hitR p n Mm β j then 1 / (J : ℝ) ^ K else 0)
    (fun _ _ => by split_ifs <;> positivity) (hitSet P' n Mm β) (fun j _ => hitSet_sub P' n Mm β j)
  rw [← probJ_and_avoid] at hA
  have hT1 : ∑ S ∈ T, (-1 : ℝ) ^ S.card * ∑ j ∈ box K J, (if S ⊆ hitSet P' n Mm β j then
        (if hitR p n Mm β j then 1 / (J : ℝ) ^ K else 0) else 0)
      = ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S := by
    refine sum_congr rfl (fun S hS => ?_)
    rw [hprdef]; simp only; rw [probJ_and_sub P' S (hTP S hS)]
  have hB1 : ∑ d ∈ (E3.RT.bdry P' T).filter (fun d => Even d.card),
        ∑ j ∈ box K J, (if d ⊆ hitSet P' n Mm β j then
          (if hitR p n Mm β j then 1 / (J : ℝ) ^ K else 0) else 0)
      = ∑ d ∈ (E3.RT.bdry P' T).filter (fun d => Even d.card), pr d := by
    refine sum_congr rfl (fun d hd => ?_)
    have hdP : d ⊆ P' := (bdry_fail (mem_filter.1 hd).1).1
    rw [hprdef]; simp only; rw [probJ_and_sub P' d hdP]
  rw [hT1, hB1] at hA
  -- step 2: main term
  have hmain : ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S ≤ Pp * ((1 + εF) * V + (NS + SZ) * Pi + η * Pi) := by
    have hFLb := (hFL P' z D Kd (fun q hq => ⟨(hPp q hq).1, (hPp q hq).2.2.2.2⟩) hz2 hzD hKd1
      (MS.sub_of_uniform Kd (fun R z₁ hR w hw hwz => (hKd R w z₁ hw hwz.le
        (fun p hp => ⟨(hR p hp).1, (hR p hp).2.le⟩)).1) P' z
        (fun q hq => ⟨(hPp q hq).1, (hPp q hq).2.2.2.2⟩))).1
    have hsub : T ⊆ G := treeR_sub_gate P' D 0 Mm ε sm
    have hsplit : ∑ S ∈ G, (-1 : ℝ) ^ S.card * MS.pS S
        = ∑ S ∈ G \ T, (-1 : ℝ) ^ S.card * MS.pS S + ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S :=
      (sum_sdiff hsub).symm
    have hGT : -∑ S ∈ G \ T, MS.pS S ≤ ∑ S ∈ G \ T, (-1 : ℝ) ^ S.card * MS.pS S := by
      rw [← sum_neg_distrib]
      apply sum_le_sum; intro S _
      have h0 := pS_nonneg S
      rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith
    have hprune : ∑ S ∈ G \ T, MS.pS S ≤ (NS + SZ) * Pi := by
      have h1 := gate_minus_tree_le P' D 0 Mm ε sm
      have h2 := failPairs_le P' hP1 D 0 Mm ε sm hsm0
      calc ∑ S ∈ G \ T, MS.pS S = ∑ S ∈ G \ T, ∏ q ∈ S, (1 / (q : ℝ)) := rfl
        _ ≤ _ := h1
        _ ≤ (NS + SZ) * Pi := mul_le_mul_of_nonneg_right h2 (prod_nonneg (fun q _ => by positivity))
    have hsumT : ∑ S ∈ T, MS.pS S ≤ Pi := by
      calc ∑ S ∈ T, MS.pS S ≤ ∑ S ∈ P'.powerset, MS.pS S :=
            sum_le_sum_of_subset_of_nonneg (fun S hS => (mem_filter.1 hS).1) (fun S _ _ => pS_nonneg S)
        _ = Pi := by rw [hPidef, prod_one_add]; rfl
    have hTg : ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S ≤ (1 + εF) * V + (NS + SZ) * Pi := by linarith
    have hlevsum : ∑ S ∈ T, (-1 : ℝ) ^ S.card * pr S
        ≤ Pp * ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S + η * Pp * ∑ S ∈ T, MS.pS S := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro S hS
      have h := abs_le.1 (hTlev S hS)
      rcases neg_one_pow_eq_or ℝ S.card with e | e <;> rw [e] <;> nlinarith
    have h1 : Pp * ∑ S ∈ T, (-1 : ℝ) ^ S.card * MS.pS S ≤ Pp * ((1 + εF) * V + (NS + SZ) * Pi) :=
      mul_le_mul_of_nonneg_left hTg hPp0
    have h2 : η * Pp * ∑ S ∈ T, MS.pS S ≤ η * Pp * Pi :=
      mul_le_mul_of_nonneg_left hsumT (mul_nonneg hη0 hPp0)
    nlinarith
  -- step 3: stops
  have hstops : ∑ d ∈ (E3.RT.bdry P' T).filter (fun d => Even d.card), pr d ≤ 2 * Pp * NS + 2 * Pp * SZ := by
    apply stops_up P' hP1 D Mm ε sm hsm0 Pp hPp0 pr (fun d => by rw [hprdef]; exact probJ_nonneg _ _)
    · intro d a ha
      rw [hprdef]
      exact probJ_mono J _ _ (fun j hj => ⟨hj.1, fun q hq => hj.2 q (mem_of_mem_erase hq)⟩)
    · intro S hS
      have h := abs_le.1 (hTlev S hS)
      rw [← pS_eq_inv]
      have h0 := mul_nonneg (pS_nonneg S) hPp0
      nlinarith
    · intro d hd hsp hcard
      obtain ⟨hdP, a, ha, _, haT, _⟩ := bdry_fail hd
      have hprod : ((∏ q ∈ d, q : ℕ) : ℝ) ≤ D * x := by
        rw [Nat.cast_prod, ← insert_erase ha, prod_insert (notMem_erase a d)]
        have h1 := hTprod _ haT
        have h2 : (a : ℝ) ≤ x := (hPp a (hdP ha)).2.2.2.1
        have h3 : 0 ≤ ∏ q ∈ d.erase a, (q : ℝ) := prod_nonneg (fun _ _ => by positivity)
        nlinarith
      have h := abs_le.1 (hlevS d hdP hsp hcard.le hprod)
      rw [← pS_eq_inv]
      have h0 := mul_nonneg (pS_nonneg d) hPp0
      nlinarith
  -- step 4: bookkeeping (masses of `P'` are dominated by those of `P`)
  have hNS' : NS ≤ L ^ (-(6 : ℝ)) := le_trans (NS_mono P' P hP'P Mm ε sm) hNS
  have hSZ' : SZ ≤ L ^ (-(6 : ℝ)) := le_trans (SZ_mono P' P hP'P sm) hSZ
  have hPi' : Pi ≤ L := le_trans (Pi_mono P' P hP'P) hEU
  have hV' : 1 / L ≤ V := le_trans hVL (V_anti P' P hP'P hPall1)
  have hbk := bookkeeping V Pi NS SZ η εF L 0 (2 * NS + 2 * SZ) (by linarith) hV' hNS' hSZ' hPi'
    (prod_nonneg (fun q _ => by positivity)) hη hεF le_rfl
  have hbk' := mul_le_mul_of_nonneg_left hbk hPp0
  have hEp : 0 ≤ (E : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
  show probJ J (fun j => hitR p n Mm β j ∧ ∀ q ∈ P', ¬ hitR q n Mm β j) ≤ 101 / 100 * V * Pp + (E : ℝ) ^ (-(1 / 5 : ℝ))
  nlinarith

end R

end E3
