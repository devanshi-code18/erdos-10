import Mathlib

/-!
# Layered distortion on a finite product space (abstract framework for Theorem 9.4 and (5))

Blocks `S j : Finset V` (`j : ℕ`), sample space `Ω n = ∏_{j<n} S j ⊆ (Fin n → V)` with the uniform
law. A *kernel* `κ j h v` is the density (w.r.t. the uniform law on `S j`) of block `j` given the
history `h ∈ Ω j`. The distorted law is `ν_n(ω) = ∏_{j<n} κ j (ω|_j) (ω j) / |S j|`.

* `sum_Ω_succ`: `∑_{Ω(n+1)} F = ∑_{ω∈Ω n} ∑_{v∈S n} F (snoc ω v)`.
* `Enu_lift`: marginals (events depending on the first `m` blocks).
* `Enu_le_dom`: density domination `E_ν f ≤ (∏_{j∈T} c_j) E_U f` for `f ≥ 0` depending only on the
  blocks in `T`, when `κ j ≤ c j`.
* `exists_of_Enu_pos`: a positive `ν`-probability event has a point.
-/

namespace Erdos10.E0.Distort

open Finset

variable {V : Type*} [DecidableEq V]

/-- The sample space `Ω n = ∏_{j<n} S j`. -/
def Ω (S : ℕ → Finset V) (n : ℕ) : Finset (Fin n → V) := Fintype.piFinset fun i : Fin n => S i

theorem mem_Ω {S : ℕ → Finset V} {n : ℕ} {ω : Fin n → V} : ω ∈ Ω S n ↔ ∀ i : Fin n, ω i ∈ S i := by
  simp [Ω]

theorem snoc_mem_Ω {S : ℕ → Finset V} {n : ℕ} {ω : Fin n → V} {v : V} :
    (Fin.snoc ω v : Fin (n + 1) → V) ∈ Ω S (n + 1) ↔ ω ∈ Ω S n ∧ v ∈ S n := by
  rw [mem_Ω, mem_Ω, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]

theorem sum_Ω_succ (S : ℕ → Finset V) (n : ℕ) {M : Type*} [AddCommMonoid M]
    (F : (Fin (n + 1) → V) → M) :
    ∑ ω ∈ Ω S (n + 1), F ω = ∑ ω ∈ Ω S n, ∑ v ∈ S n, F (Fin.snoc ω v) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x : (Fin n → V) × V => (Fin.snoc x.1 x.2 : Fin (n + 1) → V))
    (fun ω => (Fin.init ω, ω (Fin.last n))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product] at hx
    exact snoc_mem_Ω.2 hx
  · intro ω hω
    rw [Finset.mem_product]
    have h := (mem_Ω.1 hω)
    refine ⟨mem_Ω.2 fun i => ?_, ?_⟩
    · simpa [Fin.init] using h i.castSucc
    · simpa using h (Fin.last n)
  · intro x _; simp [Fin.init_snoc, Fin.snoc_last]
  · intro ω _; simp [Fin.snoc_init_self]
  · intro x _; rfl

theorem card_Ω_succ (S : ℕ → Finset V) (n : ℕ) : (Ω S (n + 1)).card = (Ω S n).card * (S n).card := by
  rw [Finset.card_eq_sum_ones, sum_Ω_succ, Finset.card_eq_sum_ones, Finset.sum_mul]
  simp

theorem card_Ω_zero (S : ℕ → Finset V) : (Ω S 0).card = 1 := by
  simp [Ω]

theorem card_Ω_pos (S : ℕ → Finset V) (hS : ∀ j, (S j).Nonempty) (n : ℕ) : 0 < (Ω S n).card := by
  induction n with
  | zero => simp [card_Ω_zero]
  | succ n ih => rw [card_Ω_succ]; exact Nat.mul_pos ih (hS n).card_pos

/-- Uniform expectation. -/
noncomputable def EU (S : ℕ → Finset V) (n : ℕ) (f : (Fin n → V) → ℝ) : ℝ :=
  (∑ ω ∈ Ω S n, f ω) / (Ω S n).card

theorem EU_succ (S : ℕ → Finset V) (n : ℕ) (f : (Fin (n + 1) → V) → ℝ) :
    EU S (n + 1) f = EU S n (fun ω => (∑ v ∈ S n, f (Fin.snoc ω v)) / (S n).card) := by
  unfold EU
  rw [sum_Ω_succ, card_Ω_succ, ← Finset.sum_div, Nat.cast_mul, div_div, mul_comm ((S n).card : ℝ)]

theorem EU_mono (S : ℕ → Finset V) (n : ℕ) {f g : (Fin n → V) → ℝ}
    (h : ∀ ω ∈ Ω S n, f ω ≤ g ω) : EU S n f ≤ EU S n g := by
  unfold EU
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem EU_nonneg (S : ℕ → Finset V) (n : ℕ) {f : (Fin n → V) → ℝ}
    (h : ∀ ω ∈ Ω S n, 0 ≤ f ω) : 0 ≤ EU S n f := by
  unfold EU
  exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

/-- The distorted law, built block by block. -/
noncomputable def nu (S : ℕ → Finset V) (κ : (j : ℕ) → (Fin j → V) → V → ℝ) :
    (n : ℕ) → (Fin n → V) → ℝ
  | 0, _ => 1
  | n + 1, ω => nu S κ n (Fin.init ω) * (κ n (Fin.init ω) (ω (Fin.last n)) / (S n).card)

theorem nu_snoc (S : ℕ → Finset V) (κ : (j : ℕ) → (Fin j → V) → V → ℝ) (n : ℕ) (ω : Fin n → V)
    (v : V) : nu S κ (n + 1) (Fin.snoc ω v) = nu S κ n ω * (κ n ω v / (S n).card) := by
  simp only [nu, Fin.init_snoc, Fin.snoc_last]

/-- Kernel hypotheses: nonnegative, averaging to `1` over each block. -/
structure IsKernel (S : ℕ → Finset V) (κ : (j : ℕ) → (Fin j → V) → V → ℝ) : Prop where
  nonneg : ∀ j (h : Fin j → V), h ∈ Ω S j → ∀ v ∈ S j, 0 ≤ κ j h v
  avg : ∀ j (h : Fin j → V), h ∈ Ω S j → ∑ v ∈ S j, κ j h v = (S j).card

/-- `ν`-expectation. -/
noncomputable def Enu (S : ℕ → Finset V) (κ : (j : ℕ) → (Fin j → V) → V → ℝ) (n : ℕ)
    (f : (Fin n → V) → ℝ) : ℝ :=
  ∑ ω ∈ Ω S n, nu S κ n ω * f ω

variable {S : ℕ → Finset V} {κ : (j : ℕ) → (Fin j → V) → V → ℝ}

theorem Enu_succ (n : ℕ) (f : (Fin (n + 1) → V) → ℝ) :
    Enu S κ (n + 1) f = Enu S κ n (fun ω => ∑ v ∈ S n, κ n ω v / (S n).card * f (Fin.snoc ω v)) := by
  unfold Enu
  rw [sum_Ω_succ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nu_snoc]; ring

theorem nu_nonneg (hκ : IsKernel S κ) (n : ℕ) : ∀ ω ∈ Ω S n, 0 ≤ nu S κ n ω := by
  induction n with
  | zero => intro ω _; simp [nu]
  | succ n ih =>
    intro ω hω
    rw [← Fin.snoc_init_self ω] at hω ⊢
    obtain ⟨h1, h2⟩ := snoc_mem_Ω.1 hω
    rw [nu_snoc]
    exact mul_nonneg (ih _ h1) (div_nonneg (hκ.nonneg n _ h1 _ h2) (Nat.cast_nonneg _))

theorem Enu_mono (hκ : IsKernel S κ) (n : ℕ) {f g : (Fin n → V) → ℝ}
    (h : ∀ ω ∈ Ω S n, f ω ≤ g ω) : Enu S κ n f ≤ Enu S κ n g :=
  Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (nu_nonneg hκ n ω hω)

theorem Enu_nonneg (hκ : IsKernel S κ) (n : ℕ) {f : (Fin n → V) → ℝ}
    (h : ∀ ω ∈ Ω S n, 0 ≤ f ω) : 0 ≤ Enu S κ n f :=
  Finset.sum_nonneg fun ω hω => mul_nonneg (nu_nonneg hκ n ω hω) (h ω hω)

theorem Enu_add (n : ℕ) (f g : (Fin n → V) → ℝ) :
    Enu S κ n (fun ω => f ω + g ω) = Enu S κ n f + Enu S κ n g := by
  unfold Enu; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring

theorem Enu_smul (n : ℕ) (c : ℝ) (f : (Fin n → V) → ℝ) :
    Enu S κ n (fun ω => c * f ω) = c * Enu S κ n f := by
  unfold Enu; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring

theorem Enu_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → (Fin n → V) → ℝ) :
    Enu S κ n (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Enu S κ n (f i) := by
  unfold Enu
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem Enu_congr (n : ℕ) {f g : (Fin n → V) → ℝ} (h : ∀ ω ∈ Ω S n, f ω = g ω) :
    Enu S κ n f = Enu S κ n g :=
  Finset.sum_congr rfl fun ω hω => by rw [h ω hω]

theorem Enu_const (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (n : ℕ) (c : ℝ) :
    Enu S κ n (fun _ => c) = c := by
  induction n with
  | zero => simp [Enu, nu, Ω]
  | succ n ih =>
    rw [Enu_succ]
    rw [Enu_congr n (g := fun _ => c)]
    · exact ih
    · intro ω hω
      rw [← Finset.sum_mul, ← Finset.sum_div, hκ.avg n ω hω,
        div_self (Nat.cast_ne_zero.2 (hS n).card_pos.ne'), one_mul]

/-- Lift a function of the first `m` blocks. -/
def lift {m n : ℕ} (hmn : m ≤ n) (g : (Fin m → V) → ℝ) : (Fin n → V) → ℝ :=
  fun ω => g (fun i => ω (Fin.castLE hmn i))

theorem lift_snoc {m n : ℕ} (hmn : m ≤ n) (g : (Fin m → V) → ℝ) (ω : Fin n → V) (v : V) :
    lift (hmn.trans (Nat.le_succ n)) g (Fin.snoc ω v) = lift hmn g ω := by
  unfold lift
  congr 1
  funext i
  have : (Fin.castLE (hmn.trans (Nat.le_succ n)) i : Fin (n + 1)) = (Fin.castLE hmn i).castSucc := by
    ext; simp
  rw [this, Fin.snoc_castSucc]

/-- **Marginals**: the `ν`-expectation of a function of the first `m` blocks is computed by
`ν_m`. -/
theorem Enu_lift (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) {m : ℕ} (g : (Fin m → V) → ℝ) :
    ∀ (n : ℕ) (hmn : m ≤ n), Enu S κ n (lift hmn g) = Enu S κ m g := by
  intro n
  induction n with
  | zero =>
    intro hmn
    have : m = 0 := Nat.le_zero.1 hmn
    subst this
    unfold Enu lift
    congr 1
  | succ n ih =>
    intro hmn
    rcases Nat.lt_or_ge n m with h | h
    · have : m = n + 1 := by omega
      subst this
      unfold Enu lift
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 2
    · rw [Enu_succ]
      rw [Enu_congr n (g := lift h g)]
      · exact ih h
      · intro ω hω
        have e : ∀ v, lift hmn g (Fin.snoc ω v) = lift h g ω := fun v => lift_snoc h g ω v
        simp_rw [e]
        rw [← Finset.sum_mul, ← Finset.sum_div, hκ.avg n ω hω,
          div_self (Nat.cast_ne_zero.2 (hS n).card_pos.ne'), one_mul]

/-- `f` depends (on the sample space) only on the blocks with index in `T`. -/
def DepOn (S : ℕ → Finset V) {n : ℕ} (T : Finset ℕ) (f : (Fin n → V) → ℝ) : Prop :=
  ∀ ω ∈ Ω S n, ∀ ω' ∈ Ω S n, (∀ i : Fin n, (i : ℕ) ∈ T → ω i = ω' i) → f ω = f ω'

/-- **Density domination**. -/
theorem Enu_le_dom (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (c : ℕ → ℝ)
    (hc : ∀ j (h : Fin j → V), h ∈ Ω S j → ∀ v ∈ S j, κ j h v ≤ c j) (T : Finset ℕ) :
    ∀ (n : ℕ) (f : (Fin n → V) → ℝ), (∀ ω ∈ Ω S n, 0 ≤ f ω) → DepOn S T f →
      Enu S κ n f ≤ (∏ j ∈ T.filter (· < n), c j) * EU S n f := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    simp [Enu, EU, nu, Ω]
  | succ n ih =>
    intro f hf hdep
    rw [Enu_succ, EU_succ]
    set fbar : (Fin n → V) → ℝ := fun ω => (∑ v ∈ S n, f (Fin.snoc ω v)) / (S n).card
    have hfbar0 : ∀ ω ∈ Ω S n, 0 ≤ fbar ω := fun ω hω =>
      div_nonneg (Finset.sum_nonneg fun v hv => hf _ (snoc_mem_Ω.2 ⟨hω, hv⟩)) (Nat.cast_nonneg _)
    have hfbardep : DepOn S T fbar := by
      intro ω hω ω' hω' hωω'
      simp only [fbar]
      congr 1
      refine Finset.sum_congr rfl fun v hv => hdep _ (snoc_mem_Ω.2 ⟨hω, hv⟩) _ (snoc_mem_Ω.2 ⟨hω', hv⟩)
        fun i hi => ?_
      refine Fin.lastCases ?_ (fun i hi => ?_) i hi
      · intro _; simp
      · simp only [Fin.snoc_castSucc]; exact hωω' i hi
    have hSpos : (0 : ℝ) < (S n).card := Nat.cast_pos.2 (hS n).card_pos
    by_cases hn : n ∈ T
    · have hprod : ∏ j ∈ T.filter (· < n + 1), c j = c n * ∏ j ∈ T.filter (· < n), c j := by
        have : T.filter (· < n + 1) = insert n (T.filter (· < n)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl h
          · rintro (h | ⟨h1, h2⟩); · subst h; exact ⟨hn, by omega⟩
            · exact ⟨h1, by omega⟩
        rw [this, Finset.prod_insert (by simp)]
      have hcn : 0 ≤ c n := by
        obtain ⟨v, hv⟩ := hS n
        obtain ⟨h0, hh0⟩ : (Ω S n).Nonempty := Finset.card_pos.1 (card_Ω_pos S hS n)
        exact (hκ.nonneg n h0 hh0 v hv).trans (hc n h0 hh0 v hv)
      calc Enu S κ n (fun ω => ∑ v ∈ S n, κ n ω v / (S n).card * f (Fin.snoc ω v))
          ≤ Enu S κ n (fun ω => c n * fbar ω) := by
            apply Enu_mono hκ
            intro ω hω
            simp only [fbar]
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_le_sum fun v hv => ?_
            rw [div_mul_eq_mul_div]
            apply div_le_div_of_nonneg_right _ hSpos.le
            exact mul_le_mul_of_nonneg_right (hc n ω hω v hv) (hf _ (snoc_mem_Ω.2 ⟨hω, hv⟩))
        _ = c n * Enu S κ n fbar := Enu_smul n _ _
        _ ≤ c n * ((∏ j ∈ T.filter (· < n), c j) * EU S n fbar) :=
            mul_le_mul_of_nonneg_left (ih fbar hfbar0 hfbardep) hcn
        _ = _ := by rw [hprod]; ring
    · have hprod : ∏ j ∈ T.filter (· < n + 1), c j = ∏ j ∈ T.filter (· < n), c j := by
        congr 1; ext j; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact h
          · subst h; exact absurd h1 hn
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      obtain ⟨v₀, hv₀⟩ := hS n
      have hconst : ∀ ω ∈ Ω S n, ∀ v ∈ S n, f (Fin.snoc ω v) = f (Fin.snoc ω v₀) := by
        intro ω hω v hv
        apply hdep _ (snoc_mem_Ω.2 ⟨hω, hv⟩) _ (snoc_mem_Ω.2 ⟨hω, hv₀⟩)
        intro i hi
        refine Fin.lastCases ?_ (fun i _ => ?_) i hi
        · intro h; simp at h; exact absurd h hn
        · simp only [Fin.snoc_castSucc]
      have e1 : ∀ ω ∈ Ω S n, (∑ v ∈ S n, κ n ω v / (S n).card * f (Fin.snoc ω v)) = fbar ω := by
        intro ω hω
        simp only [fbar]
        rw [Finset.sum_congr rfl (fun v hv => by rw [hconst ω hω v hv]),
          Finset.sum_congr rfl (g := fun _ => f (Fin.snoc ω v₀)) (fun v hv => hconst ω hω v hv)]
        rw [← Finset.sum_mul, ← Finset.sum_div, hκ.avg n ω hω, div_self hSpos.ne', one_mul,
          Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hSpos.ne']
      rw [Enu_congr n e1, hprod]
      exact ih fbar hfbar0 hfbardep

/-- A positive `ν`-expectation of an indicator has a witness. -/
theorem exists_of_Enu_pos {n : ℕ} (G : (Fin n → V) → Prop) [DecidablePred G]
    (h : 0 < Enu S κ n (fun ω => if G ω then 1 else 0)) : ∃ ω ∈ Ω S n, G ω := by
  by_contra hne
  push_neg at hne
  apply lt_irrefl (0 : ℝ)
  calc (0 : ℝ) < _ := h
    _ = 0 := Finset.sum_eq_zero fun ω hω => by simp [hne ω hω]

/-! ### The distortion kernel of one layer -/

/-- `α(h)`: the uniform probability that block `j` is bad given history `h`. -/
noncomputable def alpha (S : ℕ → Finset V) (j : ℕ) (bad : (Fin j → V) → V → Prop)
    [∀ h, DecidablePred (bad h)] (h : Fin j → V) : ℝ :=
  ((S j).filter (bad h)).card / (S j).card

/-- The paper's distortion rule: if `α ≤ δ`, block `j` is uniform on the good values; otherwise
the bad values keep total mass `(α − δ)/(1 − δ)` and every good value has density `1/(1 − δ)`. -/
noncomputable def layerKernel (S : ℕ → Finset V) (j : ℕ) (bad : (Fin j → V) → V → Prop)
    [∀ h, DecidablePred (bad h)] (δ : ℝ) (h : Fin j → V) (v : V) : ℝ :=
  if alpha S j bad h ≤ δ then (if bad h v then 0 else 1 / (1 - alpha S j bad h))
  else (if bad h v then (alpha S j bad h - δ) / (alpha S j bad h * (1 - δ)) else 1 / (1 - δ))

section Layer

variable (S) (j : ℕ) (bad : (Fin j → V) → V → Prop) [∀ h, DecidablePred (bad h)] {δ : ℝ}

theorem alpha_nonneg (h : Fin j → V) : 0 ≤ alpha S j bad h := by
  unfold alpha; positivity

theorem alpha_le_one (h : Fin j → V) : alpha S j bad h ≤ 1 := by
  unfold alpha
  rcases Nat.eq_zero_or_pos (S j).card with h0 | h0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast Finset.card_filter_le _ _

theorem card_filter_bad (hS : (S j).Nonempty) (h : Fin j → V) :
    (((S j).filter (bad h)).card : ℝ) = alpha S j bad h * (S j).card := by
  unfold alpha
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hS.card_pos.ne')]

theorem card_filter_good (hS : (S j).Nonempty) (h : Fin j → V) :
    (((S j).filter (fun v => ¬ bad h v)).card : ℝ) = (1 - alpha S j bad h) * (S j).card := by
  have e := Finset.card_filter_add_card_filter_not (s := S j) (bad h)
  have : (((S j).filter (bad h)).card : ℝ) + ((S j).filter (fun v => ¬ bad h v)).card = (S j).card := by
    exact_mod_cast e
  rw [card_filter_bad S j bad hS] at this
  linarith

variable (hδ0 : 0 < δ) (hδ1 : δ < 1)
include hδ0 hδ1

theorem layerKernel_nonneg (h : Fin j → V) (v : V) : 0 ≤ layerKernel S j bad δ h v := by
  have ha0 := alpha_nonneg S j bad h
  unfold layerKernel
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact div_nonneg zero_le_one (by linarith)
  · push_neg at h1
    exact div_nonneg (by linarith) (mul_nonneg ha0 (by linarith))
  · exact div_nonneg zero_le_one (by linarith)

theorem layerKernel_le (h : Fin j → V) (v : V) : layerKernel S j bad δ h v ≤ 1 / (1 - δ) := by
  have ha0 := alpha_nonneg S j bad h
  have h1δ : 0 < 1 - δ := by linarith
  unfold layerKernel
  split_ifs with h1 h2 h2
  · positivity
  · exact one_div_le_one_div_of_le h1δ (by linarith)
  · push_neg at h1
    have hapos : 0 < alpha S j bad h := by linarith
    rw [div_le_div_iff₀ (by positivity) h1δ]
    nlinarith
  · exact le_rfl

theorem layerKernel_avg (hS : (S j).Nonempty) (h : Fin j → V) :
    ∑ v ∈ S j, layerKernel S j bad δ h v = (S j).card := by
  have ha0 := alpha_nonneg S j bad h
  have hSpos : (0 : ℝ) < (S j).card := Nat.cast_pos.2 hS.card_pos
  have hb := card_filter_bad S j bad hS h
  have hg := card_filter_good S j bad hS h
  by_cases h1 : alpha S j bad h ≤ δ
  · simp only [layerKernel, h1, if_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, hg]
    have : 1 - alpha S j bad h ≠ 0 := by linarith
    field_simp
  · simp only [layerKernel, h1, if_false]
    push_neg at h1
    have hapos : 0 < alpha S j bad h := by linarith
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hb, hg]
    have : 1 - δ ≠ 0 := by linarith
    field_simp
    ring

/-- Bad mass of the distorted block: `≤ α² / (δ (1 − δ))`. -/
theorem layerKernel_bad_mass (hS : (S j).Nonempty) (h : Fin j → V) :
    (∑ v ∈ S j, layerKernel S j bad δ h v / (S j).card * (if bad h v then 1 else 0)) ≤
      alpha S j bad h ^ 2 / (δ * (1 - δ)) := by
  have ha0 := alpha_nonneg S j bad h
  have hSpos : (0 : ℝ) < (S j).card := Nat.cast_pos.2 hS.card_pos
  have h1δ : 0 < 1 - δ := by linarith
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hb := card_filter_bad S j bad hS h
  by_cases h1 : alpha S j bad h ≤ δ
  · rw [Finset.sum_eq_zero (fun v hv => by
      simp only [layerKernel, h1, if_true, (Finset.mem_filter.1 hv).2, zero_div])]
    positivity
  · push_neg at h1
    have hapos : 0 < alpha S j bad h := by linarith
    rw [Finset.sum_congr rfl (g := fun _ => (alpha S j bad h - δ) / (alpha S j bad h * (1 - δ)) / (S j).card)
        (fun v hv => by simp only [layerKernel, not_le.2 h1, if_false, (Finset.mem_filter.1 hv).2, if_true]),
      Finset.sum_const, nsmul_eq_mul, hb]
    have e : alpha S j bad h * (S j).card * ((alpha S j bad h - δ) / (alpha S j bad h * (1 - δ)) / (S j).card)
        = (alpha S j bad h - δ) / (1 - δ) := by field_simp
    rw [e, div_le_div_iff₀ h1δ (by positivity)]
    have key : (alpha S j bad h - δ) * δ ≤ alpha S j bad h ^ 2 := by
      nlinarith [sq_nonneg (alpha S j bad h - δ / 2), sq_nonneg δ]
    have := mul_le_mul_of_nonneg_right key h1δ.le
    linarith

end Layer

/-- **Leak of one layer**: the `ν`-probability that block `j` is bad is `≤ E_ν α_j² / (δ(1−δ))`. -/
theorem Enu_bad_le (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (j : ℕ)
    (bad : (Fin j → V) → V → Prop) [∀ h, DecidablePred (bad h)] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hκj : ∀ h ∈ Ω S j, ∀ v ∈ S j, κ j h v = layerKernel S j bad δ h v) (n : ℕ) (hjn : j + 1 ≤ n) :
    Enu S κ n (lift hjn (fun ω : Fin (j + 1) → V =>
        if bad (Fin.init ω) (ω (Fin.last j)) then 1 else 0)) ≤
      Enu S κ j (fun h => alpha S j bad h ^ 2 / (δ * (1 - δ))) := by
  rw [Enu_lift hκ hS _ n hjn, Enu_succ]
  apply Enu_mono hκ
  intro h hh
  simp only [Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_congr rfl (g := fun v => layerKernel S j bad δ h v / (S j).card *
    (if bad h v then 1 else 0)) (fun v hv => by rw [hκj h hh v hv])]
  exact layerKernel_bad_mass S j bad hδ0 hδ1 (hS j) h

end Erdos10.E0.Distort
