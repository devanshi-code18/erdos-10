import E3.NCKDefs
import E3.HeadInputs
import E3.HeadLowerStep

/-!
# Theorem 10.31 (MS♮, `thm:barriers-MSnat`): interface for the pieces of the proof

Shared definitions and the statements (`Prop`s) of the pieces of the proof of the fixed-gap
middle sieve, following the paper's proof outline (v26 §10, Theorem 10.31). The assembly
`MSnatOfPieces` (pieces ⇒ `MSnatBox`) is proved in `E3/MSnatAssembly.lean`.

| piece | owner | statement |
|---|---|---|
| weights: graph-pruned two-gate β-sieve tree, bracket (2), level (3), `|λ| ≤ 1` | E0 | `PrunedTree` |
| reference expectations (fundamental lemma, two gates, graph) | E3 | `RefExpect` |
| mass of correction and bad supports; total mass | E3 | `NonIndMass`, `PowMass` |
| complete moments (4), (5), corrections, bad singletons | E6 | `CompleteMoments` |
| mixed tail Fourier estimate (6), both laws, on cells | E6 | `MixedTail` |
| head sandwich (S′), head insertion, box transport | X1 | `HeadBox` |

Conventions. `K` exponents; the box law is `boxMean K H` (uniform on `[0,H)^K`); the complete law at
modulus `M` is `cplxMean K M` (uniform on `(ℤ/M)^K`); `B_q = {∑ 2^{a_j} ≡ t_q (mod q)}`,
`x_S = ∏_{q∈S} 1_{B_q}` (`xS`), `G = ⋂_{p∈P₀} B_p^c` (`avoidI P₀`). The head level is
`Z₁ = exp((log H)^{c'})`; the block cutoff is `Y = (log H)^{20}`; `I(q)` is the set of primes
`ℓ > Y` dividing `ord_q 2` (`Ival Y q`); `Δ = (log H)(1 + log log H)/Y`.
-/

namespace E3

namespace MS

open Finset Real

/-- Head level `Z₁ = exp((log H)^{c'})`. -/
noncomputable def Z1 (c' : ℝ) (H : ℕ) : ℝ := Real.exp (Real.log H ^ c')

/-- Block cutoff `Y = (log H)^{20}`. -/
noncomputable def Ycut (H : ℕ) : ℝ := Real.log H ^ (20 : ℝ)

/-- `Δ = (log H)(1 + log log H)/Y`, the touching budget (1). -/
noncomputable def Delta (H : ℕ) : ℝ := Real.log H * (1 + Real.log (Real.log H)) / Ycut H

/-- Additive error per support for box transport: `H^{-a-(1-2a)/4}` (`≥ H^{a-1+o(1)}` for `a < 1/2`;
summed over `≤ H^a` supports it is `H^{-(1-2a)/4}`). -/
noncomputable def addErr (a : ℝ) (H : ℕ) : ℝ := (H : ℝ) ^ (-a - (1 - 2 * a) / 4)

/-- Head prime: odd, order at most `Z₁`. -/
def IsHead (c' : ℝ) (H p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Z1 c' H

/-- Dense middle prime: `Z₁ < ord_q 2 < H^η`, `q < (ord_q 2)^b`. -/
def IsMid (c' η b : ℝ) (H q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ Z1 c' H < ord2 q ∧ (ord2 q : ℝ) < (H : ℝ) ^ η ∧ (q : ℝ) < (ord2 q : ℝ) ^ b

/-- Tail prime: `p ≤ A₁ H`, `ord_p 2 ≥ H^η`. -/
def IsTail (η A₁ : ℝ) (H p : ℕ) : Prop := p.Prime ∧ (p : ℝ) ≤ A₁ * H ∧ (H : ℝ) ^ η ≤ ord2 p

/-- Good middle prime: the `Y`-rough part of `ord_q 2` is at least `√(ord_q 2)`. -/
def IsGood (H q : ℕ) : Prop := Real.sqrt (ord2 q) ≤ roughPart (Ycut H) (ord2 q)

/-- Edge of the middle graph: distinct primes whose large-prime blocks meet. -/
def Edge (H p q : ℕ) : Prop := p ≠ q ∧ ¬ Disjoint (Ival (Ycut H) p) (Ival (Ycut H) q)

/-- Independent set of the middle graph. -/
def Indep (H : ℕ) (S : Finset ℕ) : Prop := ∀ p ∈ S, ∀ q ∈ S, ¬ Edge H p q

/-- `p_S = ∏_{q∈S} 1/q`. -/
noncomputable def pS (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1 : ℝ) / q

/-- Independent-prefix support: good, independent, inside `Q`. -/
def IndSupp (H : ℕ) (Q S : Finset ℕ) : Prop := S ⊆ Q ∧ (∀ q ∈ S, IsGood H q) ∧ Indep H S

/-- Correction support `S' ∪ {p, q}`: `S'` independent, `p q` an edge, both available
(no edge to `S'`). -/
def CorrSupp (H : ℕ) (Q S : Finset ℕ) : Prop :=
  ∃ (S' : Finset ℕ) (p q : ℕ), IndSupp H Q S' ∧ p ∈ Q ∧ q ∈ Q ∧ IsGood H p ∧ IsGood H q ∧
    p ∉ S' ∧ q ∉ S' ∧ Edge H p q ∧ (∀ r ∈ S', ¬ Edge H p r ∧ ¬ Edge H q r) ∧
    S = insert p (insert q S')

/-- Bad singleton support. -/
def BadSupp (H : ℕ) (Q S : Finset ℕ) : Prop := ∃ q ∈ Q, ¬ IsGood H q ∧ S = {q}

/-- Level condition (3): `∏_{q∈S} q ≤ H^a` and `∏_{q∈S, q ≤ H^ω} q ≤ H^{η/4}`. -/
def LevelOK (a η ω : ℝ) (H : ℕ) (S : Finset ℕ) : Prop :=
  (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a ∧
    (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ)) ≤ (H : ℝ) ^ (η / 4)

/-- `S` listed in decreasing order. -/
noncomputable def sortDesc (S : Finset ℕ) : List ℕ := S.sort (fun x y => y ≤ x)

open Classical in
/-- The two β-sieve gates at the tested depths: with `S = {p₀ > p₁ > ⋯}`, at every index `m` with
`m ≡ par (mod 2)` (child depth `m + 1`), `p₀⋯p_{m-1} · p_m^{β+1} ≤ D₀` and, if `p_m ≤ x`,
`(∏_{i<m, p_i ≤ x} p_i) · p_m^{β+1} ≤ D_s`. Upper sieve: `par = 0` (odd child depths); lower
sieve: `par = 1`. -/
def GateOK (β D₀ Ds x : ℝ) (par : ℕ) (S : Finset ℕ) : Prop :=
  ∀ m < S.card, m % 2 = par →
    (((sortDesc S).take m).prod : ℝ) * ((sortDesc S).getD m 0 : ℝ) ^ (β + 1) ≤ D₀ ∧
    (((sortDesc S).getD m 0 : ℝ) ≤ x →
      ((((sortDesc S).take m).filter (fun y : ℕ => decide ((y : ℝ) ≤ x))).prod : ℝ) *
        ((sortDesc S).getD m 0 : ℝ) ^ (β + 1) ≤ Ds)

/-- The gates used: `β = 10`, `D₀ = H^{a/2}`, `D_s = H^{η/8}`, `x = H^ω`. -/
def Gates (a η ω : ℝ) (H : ℕ) (par : ℕ) (S : Finset ℕ) : Prop :=
  GateOK 10 ((H : ℝ) ^ (a / 2)) ((H : ℝ) ^ (η / 8)) ((H : ℝ) ^ ω) par S

/-- The complete law at modulus `M`: exponents uniform on `(ℤ/M)^K`. -/
noncomputable def cplxMean (K M : ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ :=
  (∑ c : Fin K → Fin M, f (fun i => (c i : ℕ))) / (M : ℝ) ^ K

/-- Box cell `{a ∈ [0,H)^K : a_j ≡ b_j (mod M_j)}`. -/
def cellBox (K H : ℕ) (Mv bv : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  (box K H).filter (fun x => ∀ j, x j % Mv j = bv j % Mv j)

/-- Box law conditioned on a cell. -/
noncomputable def cellBoxMean (K H : ℕ) (Mv bv : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ cellBox K H Mv bv, f x) / ((cellBox K H Mv bv).card : ℝ)

/-- Complete cell `{c ∈ (ℤ/M)^K : c_j ≡ b_j (mod M_j)}`. -/
def cellCplx (K M : ℕ) (Mv bv : Fin K → ℕ) : Finset (Fin K → Fin M) :=
  Finset.univ.filter (fun c => ∀ j, (c j : ℕ) % Mv j = bv j % Mv j)

/-- Complete law conditioned on a cell. -/
noncomputable def cellCplxMean (K M : ℕ) (Mv bv : Fin K → ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ :=
  (∑ c ∈ cellCplx K M Mv bv, f (fun i => (c i : ℕ))) / ((cellCplx K M Mv bv).card : ℝ)

/-- `N_J = ∏_{p∈J} p`. -/
noncomputable def NJ (J : Finset ℕ) : ℝ := ∏ p ∈ J, (p : ℝ)

/-! ## The pieces -/

/-- **Weights (E0).** The graph-pruned two-gate β-sieve tree on the good middle primes, with the
correction pairs and the bad singletons: supports inside `Q`, level (3), `|λ_S| ≤ 1`, each support an
independent prefix, a correction or a bad singleton; the pointwise bracket (2) (for every `K`,
targets and tuple); the independent-prefix supports of `w^+` (`w^-`) are exactly the independent good
sets passing the gates at parity `0` (`1`), with coefficient `(-1)^{|S|}`. -/
def PrunedTree : Prop :=
  ∀ c' a b η ω : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b → 0 < η → η < a / (4 * b) →
  0 < ω → ω < η / 32 →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
  ∃ wm wp : SieveWeight,
    (∀ w ∈ [wm, wp], ∀ S ∈ w.supp, S ⊆ Q ∧ LevelOK a η ω H S ∧ |w.coef S| ≤ 1 ∧
      (IndSupp H Q S ∨ CorrSupp H Q S ∨ BadSupp H Q S)) ∧
    (∀ (K : ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ), wm.eval t x ≤ avoidI Q t x ∧ avoidI Q t x ≤ wp.eval t x) ∧
    (∀ S : Finset ℕ, (S ∈ wp.supp ∧ IndSupp H Q S) ↔ (IndSupp H Q S ∧ Gates a η ω H 0 S)) ∧
    (∀ S : Finset ℕ, (S ∈ wm.supp ∧ IndSupp H Q S) ↔ (IndSupp H Q S ∧ Gates a η ω H 1 S)) ∧
    (∀ w ∈ [wm, wp], ∀ S ∈ w.supp, IndSupp H Q S → w.coef S = (-1) ^ S.card)

open Classical in
/-- **The β-sieve fundamental lemma** (named input; H. Iwaniec and E. Kowalski, *Analytic Number Theory*,
AMS 2004, Lemma 6.3), verbatim in IK's form: let `κ > 0`, `z ≥ 2`, `D ≥ z^{9κ+1}`, `P` a set of primes
below `z`, and `g` a multiplicative density with `0 ≤ g(p) < 1` satisfying IK's dimension condition (6.34),
`∏_{p∈P, w ≤ p < z₁}(1 − g(p))^{-1} ≤ K (log z₁/log w)^κ` for all `2 ≤ w < z₁ ≤ z`. Then the upper and lower
β-sieve weights with `β = 9κ + 1` satisfy `∑ λ⁺_d g(d) ≤ (1 + e^{9κ+1−s} K^{10}) V` and
`∑ λ⁻_d g(d) ≥ (1 − e^{9κ+1−s} K^{10}) V`, `s = log D/log z`, `V = ∏_{p∈P}(1 − g(p))`.
The weights are `μ(d)` on `d = p₁⋯p_r` (`p₁ > ⋯ > p_r` in `P`) with `p₁⋯p_{m-1} p_m^{β+1} ≤ D` at every
odd (upper) / even (lower) depth `m`: `GateOK β D D 0 par` with `par = 0` (upper) / `1` (lower); the
second gate is void at `x = 0`. (IK state the gate with `< D`. Since `P` is finite, the gate values
`p₁⋯p_{m-1} p_m^{β+1}` over subsets of `P` are finitely many; for `D″ > D` below the least gate value
exceeding `D` (any `D″ > D` if there is none), the `≤ D` weights are IK's weights at level `D″`, and
`D″ ≥ z^{9κ+1}`, `log D″/log z ≥ s`, so IK's error at level `D″` is at most the one stated.) -/
def BetaSieveIK : Prop :=
  ∀ (κ : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) (z D Kd : ℝ), 0 < κ → (∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) →
    (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) → 2 ≤ z → z ^ (9 * κ + 1) ≤ D → 1 ≤ Kd →
    (∀ w z₁ : ℝ, 2 ≤ w → w < z₁ → z₁ ≤ z →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - g p)⁻¹
        ≤ Kd * (Real.log z₁ / Real.log w) ^ κ) →
    (∑ S ∈ P.powerset.filter (GateOK (9 * κ + 1) D D 0 0), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p
        ≤ (1 + Real.exp (9 * κ + 1 - Real.log D / Real.log z) * Kd ^ 10) * ∏ p ∈ P, (1 - g p)) ∧
    ((1 - Real.exp (9 * κ + 1 - Real.log D / Real.log z) * Kd ^ 10) * ∏ p ∈ P, (1 - g p)
        ≤ ∑ S ∈ P.powerset.filter (GateOK (9 * κ + 1) D D 0 1), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p)

open Classical in
/-- The fundamental lemma in the form used by the reference expectations and the Theorem R tail sieves
(dimension `κ = 1`, `g(p) = 1/p`, `β = 10`), with the dimension condition in the additive form
`∏_{p∈P, w ≤ p < z₁}(1 − 1/p)^{-1} ≤ (log z₁/log w)(1 + K/log w)` for all `2 ≤ w < z₁ ≤ z`. Not an input:
it is a consequence of `BetaSieveIK` (`betaSieveFL_of_IK`), because the additive form implies IK's (6.34)
with `K′ = 1 + K/log 2` (as `log w ≥ log 2`); hence the error factor `K′^{10} = (1 + K/log 2)^{10}`. -/
def BetaSieveFL : Prop :=
  ∀ (P : Finset ℕ) (z D Kd : ℝ), (∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) → 2 ≤ z → z ^ (10 : ℝ) ≤ D → 1 ≤ Kd →
    (∀ w z₁ : ℝ, 2 ≤ w → w < z₁ → z₁ ≤ z →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / (p : ℝ))⁻¹
        ≤ (Real.log z₁ / Real.log w) * (1 + Kd / Real.log w)) →
    (∑ S ∈ P.powerset.filter (GateOK 10 D D 0 0), (-1 : ℝ) ^ S.card * pS S
        ≤ (1 + Real.exp (10 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10) * Vprod P) ∧
    ((1 - Real.exp (10 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10) * Vprod P
        ≤ ∑ S ∈ P.powerset.filter (GateOK 10 D D 0 1), (-1 : ℝ) ^ S.card * pS S)

/-- The additive dimension condition implies IK's multiplicative one with `K′ = 1 + K/log 2`. -/
theorem dim_mul_of_add (κ z w Kd : ℝ) (hw : 2 ≤ w) (hwz : w < z) (hKd : 0 ≤ Kd) (Pr : ℝ)
    (h : Pr ≤ (Real.log z / Real.log w) ^ κ * (1 + Kd / Real.log w)) :
    Pr ≤ (1 + Kd / Real.log 2) * (Real.log z / Real.log w) ^ κ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hlw0 : 0 < Real.log w := lt_of_lt_of_le hl2 hlw
  have hlz : Real.log w ≤ Real.log z := Real.log_le_log (by linarith) hwz.le
  have h1 : Kd / Real.log w ≤ Kd / Real.log 2 := div_le_div_of_nonneg_left hKd hl2 hlw
  have h2 : 0 ≤ (Real.log z / Real.log w) ^ κ := Real.rpow_nonneg (div_nonneg (by linarith) hlw0.le) _
  have h3 : (Real.log z / Real.log w) ^ κ * (1 + Kd / Real.log w)
      ≤ (Real.log z / Real.log w) ^ κ * (1 + Kd / Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  linarith [mul_comm ((Real.log z / Real.log w) ^ κ) (1 + Kd / Real.log 2)]

/-- The sub-interval dimension condition for `g(p) = 1/p` from a bound that is uniform in the sifting set
(as Mertens gives): apply it to `P ∩ [0, z₁)`. -/
theorem sub_of_uniform (Kd : ℝ)
    (U : ∀ (R : Finset ℕ) (z₁ : ℝ), (∀ p ∈ R, p.Prime ∧ (p : ℝ) < z₁) → ∀ w : ℝ, 2 ≤ w → w < z₁ →
      ∏ p ∈ R.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - 1 / (p : ℝ))⁻¹
        ≤ (Real.log z₁ / Real.log w) * (1 + Kd / Real.log w))
    (P : Finset ℕ) (z : ℝ) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) :
    ∀ w z₁ : ℝ, 2 ≤ w → w < z₁ → z₁ ≤ z →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / (p : ℝ))⁻¹
        ≤ (Real.log z₁ / Real.log w) * (1 + Kd / Real.log w) := by
  intro w z₁ hw hwz _
  have h := U (P.filter (fun p : ℕ => (p : ℝ) < z₁)) z₁
    (fun p hp => ⟨(hP p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩) w hw hwz
  rw [Finset.filter_filter] at h
  have e : P.filter (fun p : ℕ => (p : ℝ) < z₁ ∧ w ≤ (p : ℝ))
      = P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) :=
    Finset.filter_congr (fun p _ => and_comm)
  rw [e] at h
  exact h

/-- `BetaSieveFL` from IK Lemma 6.3. -/
theorem betaSieveFL_of_IK (hIK : BetaSieveIK) : BetaSieveFL := by
  intro P z D Kd hP hz hD hK hdim
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : 1 ≤ 1 + Kd / Real.log 2 := le_add_of_nonneg_right (div_nonneg (by linarith) hl2.le)
  have e : (9 * (1 : ℝ) + 1) = 10 := by norm_num
  have hg : ∀ p ∈ P, 0 ≤ (fun p : ℕ => 1 / (p : ℝ)) p ∧ (fun p : ℕ => 1 / (p : ℝ)) p < 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    refine ⟨by positivity, ?_⟩
    show 1 / (p : ℝ) < 1
    rw [div_lt_one (by linarith)]; linarith
  have h := hIK 1 P (fun p => 1 / (p : ℝ)) z D (1 + Kd / Real.log 2) one_pos hP hg hz
    (by rw [e]; exact hD) hK'
    (fun w z₁ hw hwz _ => dim_mul_of_add 1 z₁ w Kd hw hwz (by linarith) _
      (by rw [Real.rpow_one]; exact hdim w z₁ hw hwz ‹_›))
  rw [e] at h
  have hpS : ∀ S : Finset ℕ, ∏ p ∈ S, (fun p : ℕ => 1 / (p : ℝ)) p = pS S := fun S => rfl
  simp only [hpS] at h
  exact ⟨h.1, h.2⟩

open Classical in
/-- **Reference expectations (E3).** In the independent reference law (hit probabilities `1/q`),
the independent gated sums are `V(Q)(1 + O(η³))`. -/
def RefExpect : Prop :=
  ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ < η / 32 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) → ∀ par : ℕ, par < 2 →
    |(∑ S ∈ Q.powerset.filter (fun S => IndSupp H Q S ∧ Gates a η ω H par S), (-1 : ℝ) ^ S.card * pS S)
      - Vprod Q| ≤ η ^ 3 * Vprod Q

open Classical in
/-- **Correction and bad mass (E3).** -/
def NonIndMass : Prop :=
  ∀ c' b η : ℝ, 0 < c' → c' < 1 / 3 → 2 < b → 0 < η → η < 1 →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
    (∑ S ∈ Q.powerset.filter (fun S => CorrSupp H Q S ∨ BadSupp H Q S), pS S) ≤ Real.log H ^ (-10 : ℝ)

open Classical in
/-- **Graph and bad-prime mass (E0).** Good sets containing an edge, and bad primes, have reference
mass below `(log H)^{-12}`. Used for `RefExpect`. -/
def GraphBadMass : Prop :=
  ∀ c' b η : ℝ, 0 < c' → c' < 1 / 3 → 2 < b → 0 < η → η < 1 →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
    (∑ S ∈ Q.powerset.filter (fun S => (∀ q ∈ S, IsGood H q) ∧ ¬ Indep H S), pS S) ≤ Real.log H ^ (-12 : ℝ) ∧
    (∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q) ≤ Real.log H ^ (-12 : ℝ)

/-- **Total mass (E3).** `∑_{S⊆Q} p_S (1 + |S|) ≤ (log H)²`. -/
def PowMass : Prop :=
  ∀ c' b η : ℝ, 0 < c' → c' < 1 / 3 → 2 < b → 0 < η → η < 1 →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
    (∑ S ∈ Q.powerset, pS S * (1 + S.card)) ≤ Real.log H ^ 2

/-- **Complete moments (E6).** (5) for independent prefixes; (4) for one head test against an
independent prefix (head prime dense if `p < (ord_p 2)^{4b+5}`); corrections; bad singletons. -/
def CompleteMoments : Prop :=
  ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
  ∀ (P₀ Q : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P₀, IsHead c' H p) → (∀ q ∈ Q, IsMid c' η b H q) →
    (∀ S : Finset ℕ, IndSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      |cplxMean K (lcmOrd (P₀ ∪ S)) (fun x => avoidI P₀ t x * xS S t x) - headProb K P₀ t * pS S|
        ≤ C * pS S * (S.card * Delta H + 1 / Z1 c' H)) ∧
    (∀ S : Finset ℕ, IndSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a → ∀ p ∈ P₀,
      cplxMean K (lcmOrd (insert p S)) (fun x => hitI p t x * xS S t x)
        ≤ C * pS S * (if (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5) then 1 / (p : ℝ) else (ord2 p : ℝ) ^ (-4 : ℝ))) ∧
    (∀ S : Finset ℕ, CorrSupp H Q S → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      cplxMean K (lcmOrd S) (xS S t) ≤ C * pS S) ∧
    (∀ q ∈ Q, cplxMean K (ord2 q) (xS {q} t) ≤ C / q)

/-- **Mixed tail estimate (6) (E6).** For a support `S` satisfying (3), a tail set `J` of at most `r`
primes with its own targets, and any cell with moduli at most `H^θ`, in the box law and in the
complete law: `L(x_S 1_{A_J} | cell) = L(x_S | cell)/N_J + O(H^{-L₀})`. `K₀` does not depend on `A₁`. -/
def MixedTail : Prop :=
  ∀ c' a b η ω : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b → 0 < η → η < a / (4 * b) →
  0 < ω → ω < η / 32 → ∀ (r : ℕ) (L₀ : ℝ),
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∃ θ : ℝ, 0 < θ ∧ ∀ A₁ : ℝ, 1 ≤ A₁ →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
  ∀ (Q S J : Finset ℕ) (t tJ : ℕ → ℕ) (Mv bv : Fin K → ℕ),
    (∀ q ∈ Q, IsMid c' η b H q) → S ⊆ Q → LevelOK a η ω H S → J.card ≤ r →
    (∀ p ∈ J, IsTail η A₁ H p) → (∀ j, 1 ≤ Mv j ∧ (Mv j : ℝ) ≤ (H : ℝ) ^ θ) →
    ((cellBox K H Mv bv).Nonempty →
      |cellBoxMean K H Mv bv (fun x => xS S t x * xS J tJ x) - cellBoxMean K H Mv bv (xS S t) / NJ J|
        ≤ (H : ℝ) ^ (-L₀)) ∧
    (∀ M : ℕ, lcmOrd (S ∪ J) ∣ M → (∀ j, Mv j ∣ M) → (cellCplx K M Mv bv).Nonempty →
      |cellCplxMean K M Mv bv (fun x => xS S t x * xS J tJ x) - cellCplxMean K M Mv bv (xS S t) / NJ J|
        ≤ (H : ℝ) ^ (-L₀))

/-- **Head insertion and box transport (X1).** For independent prefixes: the box mean of `1_G x_S`
is the complete mean up to `C p_S((log H)^{-8} + |S|Δ + 1/Z₁) + addErr`, and the mixed box count
with a tail set factors with the same error over `N_J`; for every support with product at most
`H^a`, the box mean of `x_S` is its complete mean up to `addErr`. `K₀` does not depend on `A₁`. -/
def HeadBox : Prop :=
  ∀ c' a b η ω : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b → 0 < η → η < a / (4 * b) →
  0 < ω → ω < η / 32 → ∀ r : ℕ,
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∃ C : ℝ, 0 ≤ C ∧ ∀ A₁ : ℝ, 1 ≤ A₁ →
  ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
  ∀ (P₀ Q : Finset ℕ) (t tJ : ℕ → ℕ), (∀ p ∈ P₀, IsHead c' H p) → (∀ q ∈ Q, IsMid c' η b H q) →
    (∀ S : Finset ℕ, IndSupp H Q S → LevelOK a η ω H S →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x)
          - cplxMean K (lcmOrd (P₀ ∪ S)) (fun x => avoidI P₀ t x * xS S t x)|
        ≤ C * pS S * (Real.log H ^ (-8 : ℝ) + S.card * Delta H + 1 / Z1 c' H) + addErr a H) ∧
    (∀ S : Finset ℕ, IndSupp H Q S → LevelOK a η ω H S → ∀ J : Finset ℕ, J.card ≤ r →
      (∀ p ∈ J, IsTail η A₁ H p) →
      |boxMean K H (fun x => avoidI P₀ t x * xS S t x * xS J tJ x)
          - boxMean K H (fun x => avoidI P₀ t x * xS S t x) / NJ J|
        ≤ (C * pS S * (Real.log H ^ (-8 : ℝ) + S.card * Delta H + 1 / Z1 c' H) + addErr a H) / NJ J) ∧
    (∀ S : Finset ℕ, S ⊆ Q → (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a →
      |boxMean K H (xS S t) - cplxMean K (lcmOrd S) (xS S t)| ≤ addErr a H)

/-- **The assembly** (proved in `E3/MSnatAssembly.lean`). -/
def MSnatOfPieces : Prop :=
  HeadDimOne → PrunedTree → RefExpect → NonIndMass → PowMass → CompleteMoments → MixedTail →
    HeadBox → MSnatBox

end MS

end E3
