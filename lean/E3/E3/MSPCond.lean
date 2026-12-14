import E3.MSPFibre
import E3.MSPMixedMain

/-!
# Theorem 10.31 (MS♮), piece P_c: conditioning on residues modulo `D`

* `hit_congr`: the hit of `q` depends only on the exponents modulo `ord_q 2`.
* `step_count`: if an event `E` depends only on the exponents modulo `D`, `ord_q 2 ∣ D N` and
  `ord_q 2 / gcd(ord_q 2, D) ≥ q^γ`, then on `[0, DN)^K` the hits of `q` inside `E` number
  `#E/q + O(#E/q²)` (BGK on the fibres modulo `D`).
* `iter_count`: iterating over a finite set `W` of tests.
-/

namespace E3

namespace MSP

open Finset Real

/-- Dependence on residues modulo `D`. -/
def DepMod {K : ℕ} (D : ℕ) (E : (Fin K → ℕ) → Prop) : Prop :=
  ∀ x y : Fin K → ℕ, (∀ i, x i % D = y i % D) → (E x ↔ E y)

lemma hit_congr {K : ℕ} (q : ℕ) (t : ℕ → ℕ) (x y : Fin K → ℕ) (h : ∀ i, x i % ord2 q = y i % ord2 q) :
    hit q t x ↔ hit q t y := by
  unfold hit
  have : (∑ i, 2 ^ x i) % q = (∑ i, 2 ^ y i) % q := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := univ) (f := fun i => 2 ^ y i)]
    congr 1
    exact sum_congr rfl (fun i _ => pow_mod_ord (x i) (y i) (h i))
  rw [this]

lemma depMod_hit {K : ℕ} (q D : ℕ) (t : ℕ → ℕ) (hD : ord2 q ∣ D) : DepMod (K := K) D (hit q t) := by
  intro x y h
  apply hit_congr
  intro i
  rw [← Nat.mod_mod_of_dvd (x i) hD, ← Nat.mod_mod_of_dvd (y i) hD, h i]

lemma depMod_of_dvd {K : ℕ} {D D' : ℕ} {E : (Fin K → ℕ) → Prop} (hE : DepMod D E) (h : D ∣ D') :
    DepMod D' E := by
  intro x y hxy
  apply hE
  intro i
  rw [← Nat.mod_mod_of_dvd (x i) h, ← Nat.mod_mod_of_dvd (y i) h, hxy i]

lemma depMod_and {K : ℕ} {D : ℕ} {E F : (Fin K → ℕ) → Prop} (hE : DepMod D E) (hF : DepMod D F) :
    DepMod D (fun x => E x ∧ F x) := by
  intro x y h
  show (E x ∧ F x) ↔ (E y ∧ F y)
  rw [hE x y h, hF x y h]

lemma depMod_hits {K : ℕ} (W : Finset ℕ) (D : ℕ) (t : ℕ → ℕ) (hD : ∀ q ∈ W, ord2 q ∣ D) :
    DepMod (K := K) D (fun x => ∀ q ∈ W, hit q t x) := by
  intro x y h
  exact forall₂_congr (fun q hq => depMod_hit q D t (hD q hq) x y h)

/-- The fibre of the residue map modulo `D` on `[0, DN)^K`. -/
lemma fibre_eq (K D N : ℕ) (hD : 0 < D) (o : Fin K → ℕ) (ho : ∀ j, o j < D) :
    (box K (D * N)).filter (fun x => (fun j => x j % D) = o)
      = Fintype.piFinset (fun j => prog (D * N) D (o j)) := by
  ext x
  simp only [box, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact (mem_prog hD (ho j)).2 ⟨h1 j, congrFun h2 j⟩
  · intro h
    exact ⟨fun j => ((mem_prog hD (ho j)).1 (h j)).1, funext fun j => ((mem_prog hD (ho j)).1 (h j)).2⟩

lemma card_fibre (K D N : ℕ) (hD : 0 < D) (o : Fin K → ℕ) (ho : ∀ j, o j < D) :
    ((Fintype.piFinset (fun j => prog (D * N) D (o j))).card : ℝ) = (N : ℝ) ^ K := by
  rw [Fintype.card_piFinset]
  push_cast
  have : ∀ j, ((prog (D * N) D (o j)).card : ℝ) = N := by
    intro j; rw [card_prog _ _ _ hD, mul_comm D N, HU.progLen_of_dvd N D (o j) hD (ho j)]
  simp only [this, prod_const, card_univ, Fintype.card_fin]

/-- Counting over `[0, DN)^K` by fibres modulo `D`. -/
lemma count_fibrewise (K D N : ℕ) (hD : 0 < D) (P : (Fin K → ℕ) → Prop) [DecidablePred P] :
    ((box K (D * N)).filter P).card
      = ∑ o ∈ box K D, ((Fintype.piFinset (fun j => prog (D * N) D (o j))).filter P).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x => fun j => x j % D) (t := box K D)]
  · refine sum_congr rfl (fun o ho => ?_)
    have ho' : ∀ j, o j < D := by
      intro j; have := Fintype.mem_piFinset.1 ho j; simpa using this
    rw [← fibre_eq K D N hD o ho', filter_filter, filter_filter]
    congr 1; ext x; simp only [mem_filter]; tauto
  · intro x _
    rw [Finset.mem_coe, box, Fintype.mem_piFinset]
    intro j; exact mem_range.2 (Nat.mod_lt _ hD)

/-- **One conditioning step.** -/
theorem step_count (hBGK : BGKPrime) (γ : ℝ) (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (D N q : ℕ) (t : ℕ → ℕ)
      (E : (Fin K → ℕ) → Prop) [DecidablePred E], 0 < D → 0 < N → q.Prime → q ≠ 2 →
      ord2 q ∣ D * N → (q : ℝ) ^ γ ≤ ((ord2 q / Nat.gcd (ord2 q) D : ℕ) : ℝ) → DepMod D E →
      |(((box K (D * N)).filter (fun x => E x ∧ hit q t x)).card : ℝ)
          - (((box K (D * N)).filter E).card : ℝ) / q|
        ≤ C * (((box K (D * N)).filter E).card : ℝ) / (q : ℝ) ^ 2 := by
  classical
  obtain ⟨K₀, C, hC, hfib⟩ := fibreHitG hBGK γ hγ
  refine ⟨K₀, C, hC, fun K hK D N q t E _ hD hN hq hq2 hdvd hratio hE => ?_⟩
  set R := ord2 q / Nat.gcd (ord2 q) D with hRdef
  have hord : orderOf ((2 : ZMod q) ^ D) = R := by
    rw [orderOf_pow' _ hD.ne']; rfl
  have hRN : R ∣ N := by
    have hg : 0 < Nat.gcd (ord2 q) D := Nat.gcd_pos_of_pos_right _ hD
    have h1 : Nat.Coprime (ord2 q / Nat.gcd (ord2 q) D) (D / Nat.gcd (ord2 q) D) :=
      Nat.coprime_div_gcd_div_gcd hg
    apply h1.dvd_of_dvd_mul_left
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have e1 : ord2 q = Nat.gcd (ord2 q) D * (ord2 q / Nat.gcd (ord2 q) D) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have e2 : D = Nat.gcd (ord2 q) D * (D / Nat.gcd (ord2 q) D) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have : Nat.gcd (ord2 q) D * ((D / Nat.gcd (ord2 q) D) * N)
        = Nat.gcd (ord2 q) D * ((ord2 q / Nat.gcd (ord2 q) D) * k) := by
      rw [← mul_assoc, ← e2, ← mul_assoc, ← e1]; exact hk
    exact Nat.eq_of_mul_eq_mul_left hg this
  -- fibrewise
  rw [count_fibrewise K D N hD (fun x => E x ∧ hit q t x), count_fibrewise K D N hD E]
  push_cast
  rw [sum_div, mul_sum, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun o ho => ?_))
  have ho' : ∀ j, o j < D := by
    intro j; have := Fintype.mem_piFinset.1 ho j; simpa using this
  have hEo : ∀ x ∈ Fintype.piFinset (fun j => prog (D * N) D (o j)), (E x ↔ E o) := by
    intro x hx
    apply hE
    intro i
    have := ((mem_prog hD (ho' i)).1 (Fintype.mem_piFinset.1 hx i)).2
    rw [this, Nat.mod_eq_of_lt (ho' i)]
  by_cases hEo' : E o
  · have h1 : (Fintype.piFinset (fun j => prog (D * N) D (o j))).filter E
        = Fintype.piFinset (fun j => prog (D * N) D (o j)) :=
      filter_true_of_mem (fun x hx => (hEo x hx).2 hEo')
    have h2 : (Fintype.piFinset (fun j => prog (D * N) D (o j))).filter (fun x => E x ∧ hit q t x)
        = (Fintype.piFinset (fun j => prog (D * N) D (o j))).filter (fun x => (∑ j, 2 ^ x j) % q = t q % q) := by
      apply filter_congr
      intro x hx
      unfold hit
      exact ⟨fun h => h.2, fun h => ⟨(hEo x hx).2 hEo', h⟩⟩
    rw [h1, h2, card_fibre K D N hD o ho']
    exact hfib K hK D N q R t o hD hN hq hq2 hord hRN hratio ho'
  · have h1 : (Fintype.piFinset (fun j => prog (D * N) D (o j))).filter E = ∅ :=
      filter_false_of_mem (fun x hx h => hEo' ((hEo x hx).1 h))
    have h2 : (Fintype.piFinset (fun j => prog (D * N) D (o j))).filter (fun x => E x ∧ hit q t x) = ∅ :=
      filter_false_of_mem (fun x hx h => hEo' ((hEo x hx).1 h.1))
    rw [h1, h2]
    simp

lemma ratio_mono (d D' D'' : ℕ) (hd : 0 < d) (h : D' ∣ D'') (hD'' : 0 < D'') :
    d / Nat.gcd d D'' ≤ d / Nat.gcd d D' := by
  apply Nat.div_le_div_left _ (Nat.gcd_pos_of_pos_left _ hd)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_dvd_gcd_of_dvd_right _ h)

lemma lcmOrd_pos (W : Finset ℕ) (hW : ∀ q ∈ W, q.Prime ∧ q ≠ 2) : 0 < lcmOrd W := by
  unfold lcmOrd
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨q, hq, h0⟩
  exact (ord2_pos' (hW q hq).1 (hW q hq).2).ne' h0

/-- **Iterated conditioning** over a finite set `W` of tests. -/
theorem iter_count (hBGK : BGKPrime) (γ : ℝ) (hγ : 0 < γ) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → ∀ (M D₀ : ℕ) (t : ℕ → ℕ)
      (E₀ : (Fin K → ℕ) → Prop) [DecidablePred E₀] (W : Finset ℕ), 0 < M → 0 < D₀ → D₀ ∣ M →
      (∀ q ∈ W, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ M) → DepMod D₀ E₀ →
      (∀ q ∈ W, (q : ℝ) ^ γ ≤ ((ord2 q / Nat.gcd (ord2 q) (Nat.lcm D₀ (lcmOrd (W.erase q))) : ℕ) : ℝ)) →
      (((box K M).filter (fun x => E₀ x ∧ ∀ q ∈ W, hit q t x)).card : ℝ)
          ≤ (((box K M).filter E₀).card : ℝ) * ∏ q ∈ W, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) ∧
      ((∀ q ∈ W, C ≤ (q : ℝ)) →
        (((box K M).filter E₀).card : ℝ) * ∏ q ∈ W, (1 / (q : ℝ) - C / (q : ℝ) ^ 2)
          ≤ (((box K M).filter (fun x => E₀ x ∧ ∀ q ∈ W, hit q t x)).card : ℝ)) := by
  classical
  obtain ⟨K₀, C, hC, hstep⟩ := step_count hBGK γ hγ
  refine ⟨K₀, C, hC, fun K hK M D₀ t E₀ _ W hM hD₀ hD₀M => ?_⟩
  induction W using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty, mul_one]
    exact ⟨le_refl _, fun _ => le_refl _⟩
  | insert q W' hqW' ih =>
    intro hW hE₀ hrat
    have hW' : ∀ q' ∈ W', q'.Prime ∧ q' ≠ 2 ∧ ord2 q' ∣ M := fun q' hq' => hW q' (mem_insert_of_mem hq')
    have hq := hW q (mem_insert_self q W')
    have hrat' : ∀ q' ∈ W', (q' : ℝ) ^ γ ≤ ((ord2 q' / Nat.gcd (ord2 q') (Nat.lcm D₀ (lcmOrd (W'.erase q'))) : ℕ) : ℝ) := by
      intro q' hq'
      refine (hrat q' (mem_insert_of_mem hq')).trans ?_
      have hsub : W'.erase q' ⊆ (insert q W').erase q' := erase_subset_erase _ (subset_insert _ _)
      have hdvd : Nat.lcm D₀ (lcmOrd (W'.erase q')) ∣ Nat.lcm D₀ (lcmOrd ((insert q W').erase q')) :=
        Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((Finset.lcm_mono hsub).trans (Nat.dvd_lcm_right _ _))
      have hpos : 0 < Nat.lcm D₀ (lcmOrd ((insert q W').erase q')) :=
        Nat.lcm_pos hD₀ (lcmOrd_pos _ (fun x hx => ⟨(hW x (mem_of_mem_erase hx)).1, (hW x (mem_of_mem_erase hx)).2.1⟩))
      exact_mod_cast ratio_mono _ _ _ (ord2_pos' (hW' q' hq').1 (hW' q' hq').2.1) hdvd hpos
    obtain ⟨ihU, ihL⟩ := ih hW' hE₀ hrat'
    set D' := Nat.lcm D₀ (lcmOrd W') with hD'def
    have hD'pos : 0 < D' := Nat.lcm_pos hD₀ (lcmOrd_pos _ (fun x hx => ⟨(hW' x hx).1, (hW' x hx).2.1⟩))
    have hD'M : D' ∣ M := Nat.lcm_dvd hD₀M (Finset.lcm_dvd (fun x hx => (hW' x hx).2.2))
    set N := M / D' with hNdef
    have hMN : D' * N = M := Nat.mul_div_cancel' hD'M
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, mul_zero] at hMN; omega
      · exact h
    set E' : (Fin K → ℕ) → Prop := fun x => E₀ x ∧ ∀ q' ∈ W', hit q' t x with hE'def
    have hE'dep : DepMod D' E' :=
      depMod_and (depMod_of_dvd hE₀ (Nat.dvd_lcm_left _ _))
        (depMod_hits W' D' t (fun x hx => (Finset.dvd_lcm hx).trans (Nat.dvd_lcm_right _ _)))
    have hrq : (q : ℝ) ^ γ ≤ ((ord2 q / Nat.gcd (ord2 q) D' : ℕ) : ℝ) := by
      have := hrat q (mem_insert_self q W')
      rwa [erase_insert hqW'] at this
    have hs := hstep K hK D' N q t E' hD'pos hNpos hq.1 hq.2.1 (hMN ▸ hq.2.2) hrq hE'dep
    rw [hMN] at hs
    have hfilt : (box K M).filter (fun x => E₀ x ∧ ∀ q'' ∈ insert q W', hit q'' t x)
        = (box K M).filter (fun x => E' x ∧ hit q t x) := by
      apply filter_congr
      intro x _
      simp only [hE'def, forall_mem_insert]
      tauto
    rw [hfilt]
    set c := (((box K M).filter (fun x => E' x ∧ hit q t x)).card : ℝ)
    set e' := (((box K M).filter E').card : ℝ)
    set e := (((box K M).filter E₀).card : ℝ)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1.pos
    have habs := abs_le.1 hs
    have he'0 : 0 ≤ e' := Nat.cast_nonneg _
    rw [prod_insert hqW', prod_insert hqW']
    constructor
    · have h1 : c ≤ e' * (1 / q + C / (q : ℝ) ^ 2) := by
        have : e' * (1 / q + C / (q : ℝ) ^ 2) = e' / q + C * e' / (q : ℝ) ^ 2 := by ring
        rw [this]; linarith [habs.2]
      have hhi0 : 0 ≤ 1 / (q : ℝ) + C / (q : ℝ) ^ 2 := by positivity
      have h2 : e' * (1 / q + C / (q : ℝ) ^ 2) ≤ (e * ∏ x ∈ W', (1 / (x : ℝ) + C / (x : ℝ) ^ 2)) * (1 / q + C / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right ihU hhi0
      calc c ≤ _ := h1
        _ ≤ _ := h2
        _ = e * ((1 / q + C / (q : ℝ) ^ 2) * ∏ x ∈ W', (1 / (x : ℝ) + C / (x : ℝ) ^ 2)) := by ring
    · intro hCq
      have hCq' : C ≤ (q : ℝ) := hCq q (mem_insert_self q W')
      have hlo0 : 0 ≤ 1 / (q : ℝ) - C / (q : ℝ) ^ 2 := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) hq0]; nlinarith
      have h1 : e' * (1 / q - C / (q : ℝ) ^ 2) ≤ c := by
        have : e' * (1 / q - C / (q : ℝ) ^ 2) = e' / q - C * e' / (q : ℝ) ^ 2 := by ring
        rw [this]; linarith [habs.1]
      have h2 := ihL (fun x hx => hCq x (mem_insert_of_mem hx))
      calc e * ((1 / q - C / (q : ℝ) ^ 2) * ∏ x ∈ W', (1 / (x : ℝ) - C / (x : ℝ) ^ 2))
          = (e * ∏ x ∈ W', (1 / (x : ℝ) - C / (x : ℝ) ^ 2)) * (1 / q - C / (q : ℝ) ^ 2) := by ring
        _ ≤ e' * (1 / q - C / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 hlo0
        _ ≤ c := h1

end MSP

end E3
