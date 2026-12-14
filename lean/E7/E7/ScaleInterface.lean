import E7.Level84
import E7.LS85c
import E7.FL2Final

/-!
# E7 / Theorem 8.6 `thm:fixed-scale` (critical scale): interface for the split work

Objects (paper §8.4, `k ≥ 2`): `L = ⌊log₂(X/4k)⌋` (`exponentBoxLength`), `N = L^k`,
`I' = [3X/4, 2X]` (as `Icc (3X/4) (2X)`, integer division), `S(α) = Σ_{m∈I'} Λ(m)e(mα)`,
`S_Q(α) = Σ_{m∈I'} Λ_Q(m)e(mα)` (`LamQ`, 8.5), `U(α) = Σ_{a=1}^L e(2^aα)` (`Usum`, 8.4),
`R(n) = Σ_a Λ(n − s(a))` (`RR`), `R_Q(n) = Σ_a Λ_Q(n − s(a))` (`RS` over odd `q ≤ Q`),
`Var_Q = Σ_{n∈(X,2X]} (R(n) − R_Q(n))²`, `Q_c = ⌊√X exp(−(c/2)L^{1−1/k})⌋`.

Pieces:
* `P1Parseval` (E7/Q3): `Σ_{n∈(X,2X]} (Σ_a t(n−s(a)))² ≤ ∫_0^1 |T|²|U|^{2k}` for `t` supported on `I'`
  (`T = Σ_{m∈I'} t(m)e(mα)`); this is (eq:fixed-layer) before the layer-cake rewriting.
* `P2Core k c` (E7/Q3): the (a) core, `Var_{Q_c} ≤ XN²(K(8π²c)^k + δ)` eventually, under the pointwise
  hypothesis `|S − S_{Q_c}| ≤ √X exp(cL^{1−1/k})`.
* `P3Chebyshev k c` (P4 agent): from `Var_{Q_c}` bounds to the failure density
  (`Var(R − R_z) ≤ 2Var_{Q_c} + 2XN²ε_k(z)` via 8.5(iii), Ramanujan identity `Λ_z = (2/V)1[odd, unit]`,
  Chebyshev and martingale steps of 8.3).
* `FixedScaleB k` (P4 agent): the necessity direction (b).
* `P5Floor` (P4 agent): the floor estimates (Mertens III / `q/φ(q) ≪ log log q`; Vinogradov's lemma
  as a named input).
`thm_fixed_scale_of_pieces`: `P2Core k c → P3Chebyshev k c → FixedScaleA k c` (part (a)).
-/

open Finset BigOperators MeasureTheory Filter Topology

namespace E7.Scale

open E7.Char

/-- `I' = [3X/4, 2X]` -/
def Ip (X : ℕ) : Finset ℕ := Icc (3 * X / 4) (2 * X)

/-- `S(α) = Σ_{m∈I'} Λ(m) e(mα)` -/
noncomputable def Sexp (X : ℕ) (α : ℝ) : ℂ := ∑ m ∈ Ip X, (ArithmeticFunction.vonMangoldt m : ℂ) * ee (m * α)

/-- `S_Q(α) = Σ_{m∈I'} Λ_Q(m) e(mα)` -/
noncomputable def SQexp (Q X : ℕ) (α : ℝ) : ℂ := ∑ m ∈ Ip X, (E7.LS.LamQ Q m : ℂ) * ee (m * α)

/-- `Var_Q = Σ_{n∈(X,2X]} (R(n) − R_Q(n))²` -/
noncomputable def VarQ (k X Q : ℕ) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), (E7.FL2.RR k (Erdos10.E1.exponentBoxLength k X) n -
    E7.LS.RS k (Erdos10.E1.exponentBoxLength k X) ((Icc 1 Q).filter Odd) n) ^ 2

/-- `L^{1−1/k}` -/
noncomputable def Lpow (k X : ℕ) : ℝ := (Erdos10.E1.exponentBoxLength k X : ℝ) ^ (1 - 1 / (k : ℝ))

/-- `Q_c = ⌊√X exp(−(c/2) L^{1−1/k})⌋` -/
noncomputable def Qc (c : ℝ) (k X : ℕ) : ℕ := ⌊Real.sqrt X * Real.exp (-(c / 2) * Lpow k X)⌋₊

/-- the pointwise hypothesis of 8.6(a) at `X` -/
def PointwiseHyp (c : ℝ) (k X : ℕ) : Prop :=
  ∀ α : ℝ, ‖Sexp X α - SQexp (Qc c k X) X α‖ ≤ Real.sqrt X * Real.exp (c * Lpow k X)

/-- **P1** (eq:fixed-layer, Parseval form) -/
def P1Parseval : Prop :=
  ∀ (k X : ℕ) (t : ℕ → ℝ), 4 * k ≤ X → (∀ m, t m ≠ 0 → m ∈ Ip X) →
    ∑ n ∈ Ioc X (2 * X), (∑ a : Fin k → Fin (Erdos10.E1.exponentBoxLength k X),
        t (n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a)) ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖∑ m ∈ Ip X, (t m : ℂ) * ee (m * α)‖ ^ 2 *
        ‖E7.Level.Usum (Erdos10.E1.exponentBoxLength k X) α‖ ^ (2 * k)

/-- **P2** (the (a) core) -/
def P2Core (k : ℕ) (c : ℝ) : Prop :=
  ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop, PointwiseHyp c k X →
    VarQ k X (Qc c k X) ≤ X * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 * (K * (8 * Real.pi ^ 2 * c) ^ k + δ)

/-- **P3** (Chebyshev + martingale, from `Var_{Q_c}` to the density) -/
def P3Chebyshev (k : ℕ) (c : ℝ) : Prop :=
  ∃ K' : ℝ, ∀ B : ℝ, (∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
      VarQ k X (Qc c k X) ≤ X * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 * (B + δ)) →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
      Erdos10.E1.dyadicOddFailureDensity k X ≤
        Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r ≤ ε} + K' * B / ε ^ 2 + δ

/-- **Theorem 8.6 (a)** (sufficiency): if the pointwise bound holds for all large `X`, the upper density of
`F_k` is at most `Pr(D_∞ ≤ ε) + O_k((8π²c)^k/ε²)` for every `ε > 0`. -/
def FixedScaleA (k : ℕ) (c : ℝ) : Prop :=
  ∃ K : ℝ, (∀ᶠ X : ℕ in atTop, PointwiseHyp c k X) → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℕ in atTop, Erdos10.E1.dyadicOddFailureDensity k X ≤
      Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r ≤ ε} + K * (8 * Real.pi ^ 2 * c) ^ k / ε ^ 2 + δ

/-- **Theorem 8.6 (b)** (necessity), with `C₀` the constant of Lemma 8.5(ii)
(`Σ_{m∈I'} (Λ − Λ_Q)(m)² ≤ C₀ X log X` for `Q ≤ √X/2`): if the lower density of `F_k` exceeds
`Pr(D_∞ = 0) + δ`, then for some `ε > 0`, with `δ' = δ/2`, `c_δ = (δ'ε²/(64C₀ ln 2))^{1/k}/(8π²)` and
`Q_δ = Q_{c_δ}`, `sup_α |S − S_{Q_δ}| ≥ (δ'ε²/32)^{1/2} √X exp(c_δ L^{1−1/k})` for all large `X`. -/
def FixedScaleB (k : ℕ) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    (∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 4 * Q ^ 2 ≤ X →
      ∑ m ∈ Ip X, ((ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m) ^ 2 ≤ C₀ * X * Real.log X) →
    ∀ δ : ℝ, 0 < δ →
      (∀ᶠ X : ℕ in atTop, Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r = 0} + δ ≤
        Erdos10.E1.dyadicOddFailureDensity k X) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∃ α : ℝ,
        Real.sqrt (δ / 2 * ε ^ 2 / 32) * Real.sqrt X *
            Real.exp ((δ / 2 * ε ^ 2 / (64 * C₀ * Real.log 2)) ^ (1 / (k : ℝ)) / (8 * Real.pi ^ 2) * Lpow k X) ≤
          ‖Sexp X α - SQexp (Qc ((δ / 2 * ε ^ 2 / (64 * C₀ * Real.log 2)) ^ (1 / (k : ℝ)) / (8 * Real.pi ^ 2)) k X) X α‖

/-- **P5** (the floor): the main term of a missing denominator, and the model off the arcs. -/
def P5Floor (k : ℕ) : Prop :=
  (∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ᶠ X : ℕ in atTop, ∀ q₀ : ℕ, Qc c k X < q₀ → q₀ ≤ X →
    1.25 * X / Nat.totient q₀ ≤ 1.25 * X / Qc c k X * (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log X) + K)) ∧
  (∃ K : ℝ, ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → 4 * Q ^ 2 ≤ X → ∀ α : ℝ,
    (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, (Q : ℝ) / (q * X) < |2 * α - a / q|) →
      ‖SQexp Q X α‖ ≤ K * (X / Q) * Real.log X ^ 2 * Real.log (Real.log X))

/-- **Theorem 8.6 (a) from the pieces** -/
theorem thm_fixed_scale_of_pieces (k : ℕ) (c : ℝ) (h2 : P2Core k c) (h3 : P3Chebyshev k c) :
    FixedScaleA k c := by
  obtain ⟨K, hK⟩ := h2
  obtain ⟨K', hK'⟩ := h3
  refine ⟨K' * K, fun hhyp ε hε δ hδ => ?_⟩
  have hvar : ∀ δ₁ : ℝ, 0 < δ₁ → ∀ᶠ X : ℕ in atTop,
      VarQ k X (Qc c k X) ≤ X * ((Erdos10.E1.exponentBoxLength k X : ℝ) ^ k) ^ 2 * (K * (8 * Real.pi ^ 2 * c) ^ k + δ₁) := by
    intro δ₁ hδ₁
    filter_upwards [hK δ₁ hδ₁, hhyp] with X h1 h2 using h1 h2
  have := hK' (K * (8 * Real.pi ^ 2 * c) ^ k) hvar ε hε δ hδ
  filter_upwards [this] with X hX
  have e : K' * (K * (8 * Real.pi ^ 2 * c) ^ k) / ε ^ 2 = K' * K * (8 * Real.pi ^ 2 * c) ^ k / ε ^ 2 := by ring
  linarith

end E7.Scale
