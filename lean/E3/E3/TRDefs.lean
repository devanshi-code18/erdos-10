import E3.RInterface

/-!
# Theorem R, tail sieve: shared definitions

* `spreadR M ε S`: every nonempty `A ⊆ S` has `(∏ A)^ε ≤ lcm_{p∈A} t_p` (`t_p = tR M p`), so the subgroup
  `⟨2^M⟩` modulo `∏ A` has order at least `(∏ A)^ε`.
* `smaxR E = ⌈e² log log E⌉`: the cap on the number of primes in a sieve node.
* `epsR ε₁ = ε₁²/40`.
-/

namespace E3

namespace R

open Finset Real

/-- Spread sets of primes. -/
def spreadR (M : ℕ) (ε : ℝ) (S : Finset ℕ) : Prop :=
  ∀ A ⊆ S, A.Nonempty → ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm (tR M) : ℕ) : ℝ)

/-- Cap on the number of primes in a node. -/
noncomputable def smaxR (E : ℕ) : ℕ := ⌈Real.exp 2 * Real.log (Real.log E)⌉₊

/-- Spreadness exponent `ε = ε₁²/40`. -/
noncomputable def epsR (ε₁ : ℝ) : ℝ := ε₁ ^ 2 / 40

open Classical in
/-- **Masses for the tail sieve.** For `P = Ptail E ε₁ c`, `M = lcm(1..Y)`, `ε = ε₁²/40`:
(NS) the stops at a first non-spread node (a spread prefix `S` of fewer than `smax` primes and a smaller
prime `q` with `S ∪ {q}` not spread), weighted `1/∏S`, total at most `(log E)^{-6}`;
(SZ) the sets of exactly `smax` primes, weighted `1/∏d`, total at most `(log E)^{-6}`;
(EU) `∏_{p∈P}(1 + 1/p) ≤ log E`; (VL) `V(P) ≥ 1/log E`; (JL) `J = ⌊E/M⌋ ≥ E^{3/5}`. -/
def TRMassR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ c : ℝ, 0 < c → c ≤ 1 / 100 → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
    (∑ S ∈ (Ptail E ε₁ c).powerset.filter
        (fun S => spreadR (Mlcm (Ypar E)) (epsR ε₁) S ∧ S.card < smaxR E),
      ∑ q ∈ (Ptail E ε₁ c).filter
        (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR (Mlcm (Ypar E)) (epsR ε₁) (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ)) ≤ Real.log E ^ (-(6 : ℝ)) ∧
    (∑ d ∈ (Ptail E ε₁ c).powerset.filter (fun d => d.card = smaxR E), (1 : ℝ) / ∏ s ∈ d, (s : ℝ))
      ≤ Real.log E ^ (-(6 : ℝ)) ∧
    (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ))) ≤ Real.log E ∧
    1 / Real.log E ≤ Vprod (Ptail E ε₁ c) ∧
    (E : ℝ) ^ (3 / 5 : ℝ) ≤ Jlen E

open Classical in
/-- (NS) alone. -/
def TRNSR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ c : ℝ, 0 < c → c ≤ 1 / 100 → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
    (∑ S ∈ (Ptail E ε₁ c).powerset.filter
        (fun S => spreadR (Mlcm (Ypar E)) (epsR ε₁) S ∧ S.card < smaxR E),
      ∑ q ∈ (Ptail E ε₁ c).filter
        (fun q => (∀ s ∈ S, q < s) ∧ ¬ spreadR (Mlcm (Ypar E)) (epsR ε₁) (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ)) ≤ Real.log E ^ (-(6 : ℝ))

open Classical in
/-- (SZ), (EU), (VL), (JL). -/
def TRAuxR : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 12 → ∀ c : ℝ, 0 < c → c ≤ 1 / 100 → ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
    (∑ d ∈ (Ptail E ε₁ c).powerset.filter (fun d => d.card = smaxR E), (1 : ℝ) / ∏ s ∈ d, (s : ℝ))
      ≤ Real.log E ^ (-(6 : ℝ)) ∧
    (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ))) ≤ Real.log E ∧
    1 / Real.log E ≤ Vprod (Ptail E ε₁ c) ∧
    (E : ℝ) ^ (3 / 5 : ℝ) ≤ Jlen E

theorem trMass_of (h1 : TRNSR) (h2 : TRAuxR) : TRMassR := by
  intro ε₁ hε₁ hε₁' c hc hc'
  obtain ⟨E₁, hE₁⟩ := h1 ε₁ hε₁ hε₁' c hc hc'
  obtain ⟨E₂, hE₂⟩ := h2 ε₁ hε₁ hε₁' c hc hc'
  refine ⟨max E₁ E₂, fun E hE => ?_⟩
  exact ⟨hE₁ E (le_trans (le_max_left _ _) hE), hE₂ E (le_trans (le_max_right _ _) hE)⟩

end R

end E3
