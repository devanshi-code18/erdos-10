import E3.RInterface

/-!
# Theorem R, U1: the upper-bound sieve input and its application

`SieveUpperHR`: an upper-bound sieve of dimension `κ`, in the residue-class formulation. **Superseded and
not a faithful transcription of Halberstam–Richert Theorem 2.2**: its dimension condition is assumed only
on intervals `[w, z)` ending at `z` (HR's `Ω₂(κ)` is on all intervals), and with only that form the claimed
reduction to IK Lemma 6.3 at a smaller sifting range does not go through. `theoremR_lit'` does not use it:
the U1 sieve bound is proved from IK Lemma 6.3 (`E3.R.sieveN_of_gen`).
Halberstam–Richert, *Sieve Methods* (1974), Theorem 2.2 (`S(𝒜;𝒫,z) ≪ X W(z)` for `z ≤ X` under
`(Ω₁)`, `(Ω₂(κ))`, `(R)`: `|R_d| ≤ ω(d)`); the dimension condition is used in the multiplicative form
of Iwaniec–Kowalski (6.34), under which the same bound is the upper half of the β-sieve fundamental
lemma (IK Lemma 6.3, `β = 9κ + 1`) applied at `z' = min(z, X^{1/(10κ+2)})`.

Counting tools: `count_periodic` (periodic sets in intervals), `count_crt` (Chinese remainder count).
-/

namespace E3

namespace R

open Finset Real

/-- **Upper-bound sieve of dimension `κ`** (Halberstam–Richert Theorem 2.2; Iwaniec–Kowalski Lemma 6.3).
`A` a finite set of integers, `P` sifting primes below `z`, `Ω p` the forbidden residues mod `p`,
`ω(p) = |Ω p|`. If `ω(p)/p ≤ 1 − 1/A₁`, `∏_{p ∈ P, w ≤ p}(1 − ω(p)/p)^{-1} ≤ (log z/log w)^κ (1 + A₂/log w)`
for `2 ≤ w < z`, and `|#{n ∈ A : n mod p ∈ Ω p ∀ p ∈ S} − X ∏_{p∈S} ω(p)/p| ≤ ∏_{p∈S} ω(p)` for
`S ⊆ P`, then for `z ≤ X` the number of `n ∈ A` avoiding every `Ω p` is `≤ C X ∏_{p∈P}(1 − ω(p)/p)`. -/
def SieveUpperHR : Prop :=
  ∀ κ A₁ A₂ : ℝ, 0 < κ → 1 < A₁ → 0 ≤ A₂ → ∃ C : ℝ, 0 < C ∧
  ∀ (A P : Finset ℕ) (Ω : ℕ → Finset ℕ) (X z : ℝ),
    2 ≤ z → z ≤ X → (∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) → (∀ p ∈ P, Ω p ⊆ Finset.range p) →
    (∀ p ∈ P, ((Ω p).card : ℝ) / p ≤ 1 - 1 / A₁) →
    (∀ w : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - ((Ω p).card : ℝ) / p)⁻¹
        ≤ (Real.log z / Real.log w) ^ κ * (1 + A₂ / Real.log w)) →
    (∀ S ⊆ P, |((A.filter (fun n => ∀ p ∈ S, n % p ∈ Ω p)).card : ℝ) - X * ∏ p ∈ S, ((Ω p).card : ℝ) / p|
        ≤ ∏ p ∈ S, ((Ω p).card : ℝ)) →
    ((A.filter (fun n => ∀ p ∈ P, n % p ∉ Ω p)).card : ℝ) ≤ C * X * ∏ p ∈ P, (1 - ((Ω p).card : ℝ) / p)

/-! ### Counting periodic sets -/

section Periodic

variable (R : ℕ → Prop) [DecidablePred R]

/-- Number of `n ∈ [N, N+T)` with `R n`. -/
def cntI (N T : ℕ) : ℕ := ((Finset.Ico N (N + T)).filter R).card

lemma cntI_add (N T U : ℕ) : cntI R N (T + U) = cntI R N T + cntI R (N + T) U := by
  unfold cntI
  rw [show N + (T + U) = N + T + U by ring,
    ← Finset.Ico_union_Ico_eq_Ico (show N ≤ N + T by omega) (show N + T ≤ N + T + U by omega),
    Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]

lemma cntI_one (N : ℕ) : cntI R N 1 = if R N then 1 else 0 := by
  unfold cntI
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

lemma cntI_succ_shift (m N : ℕ) (hper : ∀ n, R (n + m) ↔ R n) :
    cntI R (N + 1) m = cntI R N m := by
  have h1 := cntI_add R N 1 m
  have h2 := cntI_add R N m 1
  rw [add_comm 1 m] at h1
  have e1 := cntI_one R N
  have e2 : cntI R (N + m) 1 = if R N then 1 else 0 := by
    rw [cntI_one]
    by_cases h : R N
    · simp [h, (hper N).2 h]
    · simp [h, show ¬ R (N + m) from fun h' => h ((hper N).1 h')]
  omega

lemma cntI_window (m N : ℕ) (hper : ∀ n, R (n + m) ↔ R n) :
    cntI R N m = ((Finset.range m).filter R).card := by
  induction N with
  | zero => unfold cntI; rw [zero_add, Finset.range_eq_Ico]
  | succ k ih => rw [cntI_succ_shift R m k hper, ih]

lemma cntI_mul (m N k : ℕ) (hper : ∀ n, R (n + m) ↔ R n) :
    cntI R N (k * m) = k * ((Finset.range m).filter R).card := by
  induction k with
  | zero => unfold cntI; simp
  | succ k ih =>
    rw [Nat.succ_mul, cntI_add, ih, cntI_window R m _ hper]; ring

lemma cntI_mono (N T U : ℕ) (h : T ≤ U) : cntI R N T ≤ cntI R N U := by
  unfold cntI
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl (by omega)))

/-- A set periodic mod `m` with `r` elements in `[0,m)` has `T r/m + O(r)` elements in any interval of
length `T`. -/
lemma count_periodic (m N T : ℕ) (hm : 0 < m) (hper : ∀ n, R (n + m) ↔ R n) :
    |(cntI R N T : ℝ) - (T : ℝ) * (((Finset.range m).filter R).card : ℝ) / m|
      ≤ (((Finset.range m).filter R).card : ℝ) := by
  set r := ((Finset.range m).filter R).card with hr
  set k := T / m with hk
  have hT : T = k * m + T % m := by rw [hk]; exact (Nat.div_add_mod' T m).symm
  have hlow : k * r ≤ cntI R N T := by
    rw [← cntI_mul R m N k hper]; exact cntI_mono R N _ _ (by rw [hT]; omega)
  have hup : cntI R N T ≤ k * r + r := by
    have := cntI_mono R N T ((k + 1) * m) (by rw [hT]; have := Nat.mod_lt T hm; nlinarith)
    rw [cntI_mul R m N (k + 1) hper] at this
    linarith [show (k + 1) * r = k * r + r by ring]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTR : (T : ℝ) = k * m + (T % m : ℕ) := by exact_mod_cast hT
  have hmod : ((T % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt T hm
  have hmod0 : (0 : ℝ) ≤ ((T % m : ℕ) : ℝ) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have e : (T : ℝ) * r / m = k * r + ((T % m : ℕ) : ℝ) * r / m := by
    rw [hTR]; field_simp
  have h1 : ((T % m : ℕ) : ℝ) * r / m ≤ r := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h2 : 0 ≤ ((T % m : ℕ) : ℝ) * r / m := div_nonneg (mul_nonneg hmod0 hr0) hmR.le
  have hlowR : (k : ℝ) * r ≤ cntI R N T := by exact_mod_cast hlow
  have hupR : (cntI R N T : ℝ) ≤ k * r + r := by exact_mod_cast hup
  rw [abs_le, e]
  constructor <;> linarith

end Periodic

/-! ### Chinese remainder count -/

lemma card_range_mul_filter (m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hcop : Nat.Coprime m l)
    (R : ℕ → Prop) [DecidablePred R] (hper : ∀ n, R n ↔ R (n % m)) (Ω : Finset ℕ) (hΩ : Ω ⊆ Finset.range l) :
    ((Finset.range (m * l)).filter (fun n => R n ∧ n % l ∈ Ω)).card
      = ((Finset.range m).filter R).card * Ω.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun n => (n % m, n % l))
    (fun pr => (Nat.chineseRemainder hcop pr.1 pr.2 : ℕ) % (m * l)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, (hper n).1 hn.2.1⟩, hn.2.2⟩
  · intro pr hpr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hpr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hc1 := (Nat.chineseRemainder hcop pr.1 pr.2).2
    have hcm : (Nat.chineseRemainder hcop pr.1 pr.2 : ℕ) % (m * l) % m = pr.1 := by
      rw [Nat.mod_mul_right_mod]
      have := hc1.1
      rw [Nat.ModEq] at this; rw [this, Nat.mod_eq_of_lt hpr.1.1]
    have hcl : (Nat.chineseRemainder hcop pr.1 pr.2 : ℕ) % (m * l) % l = pr.2 := by
      rw [Nat.mod_mul_left_mod]
      have := hc1.2
      rw [Nat.ModEq] at this; rw [this, Nat.mod_eq_of_lt (Finset.mem_range.1 (hΩ hpr.2))]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [hper, hcm]; exact hpr.1.2
    · rw [hcl]; exact hpr.2
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    have hc1 := (Nat.chineseRemainder hcop (n % m) (n % l)).2
    have h1 : (Nat.chineseRemainder hcop (n % m) (n % l) : ℕ) ≡ n [MOD m * l] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact ⟨hc1.1.trans (Nat.mod_modEq n m), hc1.2.trans (Nat.mod_modEq n l)⟩
    simp only
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mod_eq_of_lt hn.1]
  · intro pr hpr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hpr
    have hc1 := (Nat.chineseRemainder hcop pr.1 pr.2).2
    simp only
    ext
    · show (Nat.chineseRemainder hcop pr.1 pr.2 : ℕ) % (m * l) % m = pr.1
      rw [Nat.mod_mul_right_mod]
      have := hc1.1; rw [Nat.ModEq] at this; rw [this, Nat.mod_eq_of_lt hpr.1.1]
    · show (Nat.chineseRemainder hcop pr.1 pr.2 : ℕ) % (m * l) % l = pr.2
      rw [Nat.mod_mul_left_mod]
      have := hc1.2; rw [Nat.ModEq] at this
      rw [this, Nat.mod_eq_of_lt (Finset.mem_range.1 (hΩ hpr.2))]

/-- CRT count: residues mod `m₀ ∏ S` that are `≡ b (m₀)` and lie in `Ω ℓ` mod each `ℓ ∈ S`. -/
lemma count_crt (m₀ b : ℕ) (hm₀ : 0 < m₀) (hb : b < m₀) (Ω : ℕ → Finset ℕ) :
    ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ m₀ ∧ Ω ℓ ⊆ Finset.range ℓ) →
    ((Finset.range (m₀ * ∏ ℓ ∈ S, ℓ)).filter (fun n => n % m₀ = b ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card
      = ∏ ℓ ∈ S, (Ω ℓ).card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    rw [Finset.card_eq_one]
    refine ⟨b, ?_⟩
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; rw [Nat.mod_eq_of_lt h1] at h2; exact h2
    · rintro rfl; exact ⟨hb, Nat.mod_eq_of_lt hb⟩
  | insert ℓ S hℓS ih =>
    intro hS
    have hℓ := hS ℓ (Finset.mem_insert_self ℓ S)
    have hS' : ∀ ℓ' ∈ S, ℓ'.Prime ∧ ¬ ℓ' ∣ m₀ ∧ Ω ℓ' ⊆ Finset.range ℓ' :=
      fun ℓ' h => hS ℓ' (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hℓS, Finset.prod_insert hℓS]
    set m' := m₀ * ∏ ℓ' ∈ S, ℓ' with hm'
    have hm'pos : 0 < m' := Nat.mul_pos hm₀ (Finset.prod_pos (fun ℓ' h => (hS' ℓ' h).1.pos))
    have hcop : Nat.Coprime m' ℓ := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.1]
      intro hdvd
      rcases (Nat.Prime.dvd_mul hℓ.1).1 hdvd with h | h
      · exact hℓ.2.1 h
      · rcases (Prime.dvd_finsetProd_iff hℓ.1.prime _).1 h with ⟨ℓ', hℓ', hdv⟩
        have := (Nat.prime_dvd_prime_iff_eq hℓ.1 (hS' ℓ' hℓ').1).1 hdv
        exact hℓS (this ▸ hℓ')
    have e : m₀ * (ℓ * ∏ ℓ' ∈ S, ℓ') = m' * ℓ := by rw [hm']; ring
    rw [e]
    have hper : ∀ n, (n % m₀ = b ∧ ∀ ℓ' ∈ S, n % ℓ' ∈ Ω ℓ') ↔
        (n % m' % m₀ = b ∧ ∀ ℓ' ∈ S, n % m' % ℓ' ∈ Ω ℓ') := by
      intro n
      have h1 : n % m' % m₀ = n % m₀ := Nat.mod_mod_of_dvd n (Dvd.intro _ rfl)
      have h2 : ∀ ℓ' ∈ S, n % m' % ℓ' = n % ℓ' := fun ℓ' h =>
        Nat.mod_mod_of_dvd n (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ h) _)
      constructor
      · rintro ⟨ha, hb'⟩; exact ⟨h1 ▸ ha, fun ℓ' h => (h2 ℓ' h) ▸ hb' ℓ' h⟩
      · rintro ⟨ha, hb'⟩; exact ⟨h1 ▸ ha, fun ℓ' h => (h2 ℓ' h) ▸ hb' ℓ' h⟩
    have hfilt : (Finset.range (m' * ℓ)).filter (fun n => n % m₀ = b ∧ ∀ ℓ' ∈ insert ℓ S, n % ℓ' ∈ Ω ℓ')
        = (Finset.range (m' * ℓ)).filter (fun n => (n % m₀ = b ∧ ∀ ℓ' ∈ S, n % ℓ' ∈ Ω ℓ') ∧ n % ℓ ∈ Ω ℓ) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hfilt, card_range_mul_filter m' ℓ hm'pos hℓ.1.pos hcop _ hper (Ω ℓ) hℓ.2.2, ih hS', mul_comm]

/-- The arithmetic-progression count in an interval, for the sieve hypothesis. -/
lemma count_ap (q N T : ℕ) (hq : 0 < q) (Ω : ℕ → Finset ℕ) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ q ∧ Ω ℓ ⊆ Finset.range ℓ) :
    |((((Finset.Ico N (N + T)).filter (fun n => n % q = 1 % q)).filter
        (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ)
      - (T : ℝ) / q * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ| ≤ ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) := by
  set m := q * ∏ ℓ ∈ S, ℓ with hm
  have hmpos : 0 < m := Nat.mul_pos hq (Finset.prod_pos (fun ℓ h => (hS ℓ h).1.pos))
  have hper : ∀ n, (fun n => n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ) (n + m) ↔
      (fun n => n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ) n := by
    intro n
    have h1 : (n + m) % q = n % q := by
      rw [hm, Nat.add_mul_mod_self_left]
    have h2 : ∀ ℓ ∈ S, (n + m) % ℓ = n % ℓ := by
      intro ℓ h
      have : ℓ ∣ m := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ h) _
      obtain ⟨k, hk⟩ := this
      rw [hk, Nat.add_mul_mod_self_left]
    show ((n + m) % q = 1 % q ∧ ∀ ℓ ∈ S, (n + m) % ℓ ∈ Ω ℓ) ↔ (n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)
    rw [h1]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨ha, fun ℓ h => (h2 ℓ h) ▸ hb ℓ h⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, fun ℓ h => (h2 ℓ h).symm ▸ hb ℓ h⟩
  have hcnt := count_periodic (fun n => n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ) m N T hmpos hper
  have hcrt := count_crt q (1 % q) hq (Nat.mod_lt _ hq) Ω S hS
  have hfilt : ((Finset.Ico N (N + T)).filter (fun n => n % q = 1 % q)).filter
        (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ) = (Finset.Ico N (N + T)).filter
          (fun n => n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ) := by
    rw [Finset.filter_filter]
  rw [hfilt]
  have hr : (((Finset.range m).filter (fun n => n % q = 1 % q ∧ ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ)
      = ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) := by
    rw [hm, hcrt]; push_cast; rfl
  unfold cntI at hcnt
  rw [hr] at hcnt
  have e : (T : ℝ) / q * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ = (T : ℝ) * (∏ ℓ ∈ S, ((Ω ℓ).card : ℝ)) / m := by
    rw [Finset.prod_div_distrib, div_mul_div_comm, hm]; push_cast; ring
  rw [e]
  exact hcnt

end R

end E3
