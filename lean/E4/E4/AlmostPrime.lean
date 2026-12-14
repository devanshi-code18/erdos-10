import E4.Gaps

/-!
# Section 7: almost primes plus a fixed number of powers of two (statements)

Exact named statements of Theorems 7.1, 7.6, 7.8, Lemmas 7.2–7.5 and Hypothesis 7.7, in a common
setting, with the literature inputs as named `Prop`s; and the deduction of the conclusion step of
Theorem 7.8(ii) from Hypothesis 7.7 and the three estimates of its proof
(`thm78ii_block_of_inputs`).

Setting (paper, §7): `Y` large, `I = [Y, 2Y] ∩ ℤ`, `h` powers, `L = ⌊log₂(Y/(4h))⌋`, and `λ` the law
of `2^{e₁} + ⋯ + 2^{e_h}` with `e_i` independent uniform in `[1, L]`. Averages over `λ` are finite
sums over `e : Fin h → Fin L` (exponent `e_i + 1`).
-/

namespace E4

open Real Finset

noncomputable section

open Classical

/-! ## The setting -/

/-- the integers of `I = [Y, 2Y]` -/
def Ib (Y : ℝ) : Finset ℕ := Icc ⌈Y⌉₊ ⌊2 * Y⌋₊

/-- `L = ⌊log₂(Y/(4h))⌋` -/
def Lh (Y : ℝ) (h : ℕ) : ℕ := ⌊logb 2 (Y / (4 * h))⌋₊

/-- the shift `2^{e₁+1} + ⋯ + 2^{e_h+1}` of an exponent vector `e : Fin h → Fin L` -/
def shift {h L : ℕ} (e : Fin h → Fin L) : ℕ := ∑ i, 2 ^ ((e i : ℕ) + 1)

/-- `𝔼_{s∼λ} F(n - s)` -/
def lamAvg (h L : ℕ) (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((L : ℝ) ^ h)⁻¹ * ∑ e : Fin h → Fin L, F (n - shift e)

/-- `𝔼_{S,T∼λ} G(S, T)` -/
def lamAvg2 (h L : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ((L : ℝ) ^ h)⁻¹ ^ 2 * ∑ e : Fin h → Fin L, ∑ e' : Fin h → Fin L, G (shift e) (shift e')

/-- `p₁(t) = 1_{t prime} log t` -/
def p1 (t : ℕ) : ℝ := if t.Prime then Real.log t else 0

/-- `Ω(m)`, the number of prime factors counted with multiplicity -/
abbrev bigOmega (m : ℕ) : ℕ := ArithmeticFunction.cardFactors m

/-! ## Theorems 7.1 and 7.6 -/

/-- **Theorem 7.1 (`thm:almostprime-p2`).** For every `A > 0` there is `k_A` such that all but
`O_A(X/(log X)^A)` integers `n ≤ X` are a sum of at most `k_A` powers of two (`wt s ≤ k_A`) and an
integer with at most two prime factors counted with multiplicity. -/
def Thm71 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ kA : ℕ, ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    (((range (⌊X⌋₊ + 1)).filter (fun n => ¬ ∃ s m : ℕ, n = m + s ∧ wt s ≤ kA ∧ 2 ≤ m ∧
      bigOmega m ≤ 2)).card : ℝ) ≤ C * X / Real.log X ^ A

/-- **Theorem 7.6 (`thm:almostprime-p3`).** There is `H₀` such that for every fixed `h ≥ H₀` and
`0 < A < h - 5`, all but `O_{h,A}(Y/(log Y)^A)` odd `n ∈ I` are a sum of `h` positive powers of two
and an integer `m ≥ 3Y/4` with at most three prime factors counted with multiplicity, all at least
`Y^{3/20}`. -/
def Thm76 : Prop :=
  ∃ H0 : ℕ, ∀ h : ℕ, H0 ≤ h → ∀ A : ℝ, 0 < A → A < h - 5 → ∃ C Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    (((Ib Y).filter (fun n => Odd n ∧ ¬ ∃ e : Fin h → ℕ, ∃ m : ℕ,
      (∀ i, 1 ≤ e i) ∧ n = m + ∑ i, 2 ^ (e i) ∧ 3 * Y / 4 ≤ m ∧ bigOmega m ≤ 3 ∧
      ∀ p ∈ m.primeFactors, Y ^ (3 / 20 : ℝ) ≤ ((p : ℕ) : ℝ))).card : ℝ) ≤ C * Y / Real.log Y ^ A

/-! ## Lemmas 7.2–7.5 -/

/-- **Lemma 7.2 (`lem:almostprime-lowertail`), for the law `λ` plus a fixed even shift `s₀`.**
For `0 < ε < 1/2`, `A > 0`, `Z = (log Y)^B` (`B > 0`) or `Z = exp((log Y)^{1/2-ε})`, and `h`
large: all but `O(Y/log^A Y)` odd `n ∈ I` have
`∏_{3≤p≤Z}(1 - 1/p)^{-1} · Pr_S(p ∤ n - S for every odd p ≤ Z) ≥ c v^{-C}`, `v = log log Y`,
with an absolute `C`. (The paper allows any independent even shift; here it is fixed.) -/
def Lemma72 : Prop :=
  ∃ C : ℝ, ∀ ε A B : ℝ, 0 < ε → ε < 1 / 2 → 0 < A → 0 < B →
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → ∀ Zf : ℝ → ℝ,
      (Zf = (fun Y => Real.log Y ^ B) ∨ Zf = (fun Y => Real.exp (Real.log Y ^ (1 / 2 - ε)))) →
      ∃ c K Y0 : ℝ, 0 < c ∧ ∀ Y : ℝ, Y0 ≤ Y → ∀ s0 : ℕ, Even s0 →
        (((Ib Y).filter (fun n => Odd n ∧
          (∏ p ∈ (Icc 3 ⌊Zf Y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) *
            lamAvg h (Lh Y h) (fun t => if ∀ p ∈ (Icc 3 ⌊Zf Y⌋₊).filter Nat.Prime, ¬ p ∣ t - s0
              then 1 else 0) n < c * Real.log (Real.log Y) ^ (-C))).card : ℝ) ≤
          K * Y / Real.log Y ^ A

/-- `d = d₀ d₁` with `d₀` the `z`-smooth part -/
def smoothPart (z : ℝ) (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z),
  p ^ d.factorization p

/-- the divisor sum `F(t) = Σ_{d≤D} a_d(t) 1_{d∣t}` -/
def divSum (D : ℕ) (a : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, a d t * (if d ∣ t then 1 else 0)

/-- its model `F₀(t) = Σ_{d≤D} a_d(t) 1_{d₀∣t}/d₁` -/
def divModel (z : ℝ) (D : ℕ) (a : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, a d t * (if smoothPart z d ∣ t then 1 else 0) / (d / smoothPart z d : ℕ)

/-- **Lemma 7.3 (`lem:almostprime-typeI`).** For `z = (log Y)^B` (`B > 1`), `D ≤ Y^{1/2-η}` and
coefficients `a_d(t)` on `[3Y/4, 2Y]` with sup norm plus total variation at most `M` (here: the
bound `M_t` given as a hypothesis on the data),
`Σ_{n∈I} |((F - F₀) * λ)(n)|² ≪_h Y M² (L^{-h}(log Y)³ + (log Y)³(log 3z)³/z) + D² M²`. -/
def Lemma73 : Prop :=
  ∀ h : ℕ, ∀ B η : ℝ, 1 < B → 0 < η → ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ D : ℕ,
    (D : ℝ) ≤ Y ^ (1 / 2 - η) → ∀ (a : ℕ → ℕ → ℝ) (M : ℝ),
    (∀ d ∈ Icc 1 D, (⨆ t ∈ Icc ⌈3 * Y / 4⌉₊ ⌊2 * Y⌋₊, |a d t|) +
      ∑ t ∈ Icc ⌈3 * Y / 4⌉₊ ⌊2 * Y⌋₊, |a d (t + 1) - a d t| ≤ M) →
    ∑ n ∈ Ib Y, (lamAvg h (Lh Y h) (fun t => divSum D a t - divModel (Real.log Y ^ B) D a t) n) ^ 2
      ≤ K * (Y * M ^ 2 * ((Lh Y h : ℝ) ^ (-(h : ℝ)) * Real.log Y ^ 3 +
        Real.log Y ^ 3 * Real.log (3 * Real.log Y ^ B) ^ 3 / Real.log Y ^ B) + (D : ℝ) ^ 2 * M ^ 2)

/-- `τ₃(d)` -/
def tau3 (d : ℕ) : ℕ := ∑ a ∈ d.divisors, (d / a).divisors.card

/-- **Lemma 7.4 (`lem:almostprime-dispersion`), part (ii)** (part (i) is analogous with `|a_d| ≤ M`):
for `z = (log Y)^B`, `D ≤ Y^{64/125}`, `d₀ ≤ Y^{1/100}` whenever `a_d ≠ 0`, and `|a_d| ≤ τ₃(d)`,
`Σ_{n∈I} |((F - F₀) * λ)(n)|² ≪_h Y [L^{-h}(log Y)^{15} + (log Y)^7 (log 3z)^{23}/z + Y^{-δ}]`
for an effective absolute `δ > 0`. Rests on Bettin–Chandee, Theorem 1. -/
def Lemma74ii : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℕ, ∀ B : ℝ, 1 < B → ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ D : ℕ,
    (D : ℝ) ≤ Y ^ (64 / 125 : ℝ) → ∀ a : ℕ → ℝ,
    (∀ d ∈ Icc 1 D, a d ≠ 0 → (smoothPart (Real.log Y ^ B) d : ℝ) ≤ Y ^ (1 / 100 : ℝ)) →
    (∀ d, |a d| ≤ tau3 d) →
    ∑ n ∈ Ib Y, (lamAvg h (Lh Y h) (fun t => divSum D (fun d _ => a d) t -
        divModel (Real.log Y ^ B) D (fun d _ => a d) t) n) ^ 2
      ≤ K * Y * ((Lh Y h : ℝ) ^ (-(h : ℝ)) * Real.log Y ^ 15 +
        Real.log Y ^ 7 * Real.log (3 * Real.log Y ^ B) ^ 23 / Real.log Y ^ B + Y ^ (-δ))

/-- **Lemma 7.5, named input: Greaves, Acta Arith. 47 (1986) 71–96, Theorem 1, with
`δ₂ = 0.044560` from (1.4) and §5 (numerical).** Let `𝒜` be a finite sequence of `N` squarefree
positive integers at most `2Y` with no prime factor at most `z`, `g(p) = 1/p` (`p > z`), and `D₀`
with `log(2Y)/log D₀ ≤ 2 - 0.044560 - κ` (`κ > 0` fixed). If
`Σ_{d ≤ D₀} 3^{ω(d)} |#𝒜_d - g(d) N| ≤ N/(log Y)^B` for a sufficiently large fixed `B`
(squarefree `d` with prime factors above `z`), then `𝒜` contains an integer with at most two prime
factors.

The pre-sifting level is restricted to `z ≤ (log Y)^C` for a fixed `C > 0`, and `B`, `Y₀` may depend
on `C`: Theorem 1's error term `O((log z/log Y)^{1/5})` is `o(1)` only when `log z = o(log Y)`. This
covers the applications (`z = (log Y)^B` in Lemmas 7.3/7.4, `z = c log Y` in Theorem 7.8). -/
def Greaves : Prop :=
  ∀ κ C : ℝ, 0 < κ → 0 < C → ∃ B Y0 : ℝ, ∀ Y z D0 : ℝ, Y0 ≤ Y → 1 < D0 → z ≤ Real.log Y ^ C →
    Real.log (2 * Y) / Real.log D0 ≤ 2 - 0.044560 - κ → ∀ 𝒜 : Multiset ℕ,
    (∀ a ∈ 𝒜, Squarefree a ∧ 1 ≤ a ∧ (a : ℝ) ≤ 2 * Y ∧ ∀ p ∈ a.primeFactors, z < ((p : ℕ) : ℝ)) →
    ∑ d ∈ (Icc 1 ⌊D0⌋₊).filter (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, z < ((p : ℕ) : ℝ)),
      (3 : ℝ) ^ (ArithmeticFunction.cardDistinctFactors d) *
        |((𝒜.filter (fun a => d ∣ a)).card : ℝ) - 𝒜.card / d| ≤ 𝒜.card / Real.log Y ^ B →
    0 < 𝒜.card → ∃ a ∈ 𝒜, bigOmega a ≤ 2

/-! ## Hypothesis 7.7 and Theorem 7.8 -/

/-- `ν_p(Δ) = 1 + 1_{p∤Δ}` -/
def nuP (p : ℕ) (Δ : ℤ) : ℝ := if (p : ℤ) ∣ Δ then 1 else 2

/-- the singular series `𝔖(Δ) = 2 ∏_{p≥3} (1 - ν_p(Δ)/p)/(1 - 1/p)²` -/
def sing (Δ : ℤ) : ℝ :=
  2 * ∏' p : {p : ℕ // p.Prime ∧ 3 ≤ p}, (1 - nuP p Δ / p) / (1 - 1 / (p : ℝ)) ^ 2

/-- its truncation `𝔖_z` to `p ≤ z` -/
def singZ (z : ℝ) (Δ : ℤ) : ℝ :=
  2 * ∏ p ∈ (Icc 3 ⌊z⌋₊).filter Nat.Prime, (1 - nuP p Δ / p) / (1 - 1 / (p : ℝ)) ^ 2

/-- **Hypothesis 7.7 (`hyp:almostprime-H`), one-sided pair correlation on Hamming shifts.** For the
fixed `h` and some fixed `b > 0`:
`𝔼_{S,T}[1_{Δ≠0} Σ_{n∈I} p₁(n-S) p₁(n-T)] ≤ Y 𝔼_{S,T}[1_{Δ≠0} 𝔖(Δ)] + O_h(Y/log^b Y)`,
`Δ = S - T`. -/
def Hyp77 (h : ℕ) (b : ℝ) : Prop :=
  ∃ C Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    lamAvg2 h (Lh Y h) (fun S T => if S = T then 0 else
      ∑ n ∈ Ib Y, p1 (n - S) * p1 (n - T)) ≤
    Y * lamAvg2 h (Lh Y h) (fun S T => if S = T then 0 else sing ((S : ℤ) - T)) +
      C * Y / Real.log Y ^ b

/-- `W = ∏_{3≤p≤z} p` -/
def Wz (z : ℝ) : ℕ := ∏ p ∈ (Icc 3 ⌊z⌋₊).filter Nat.Prime, p

/-- the local model `m_z(t) = 2 (W/φ(W)) 1_{t odd, (t,W)=1}` -/
def mz (z : ℝ) (t : ℕ) : ℝ :=
  if Odd t ∧ Nat.Coprime t (Wz z) then 2 * (Wz z : ℝ) / (Nat.totient (Wz z) : ℝ) else 0

/-- `R(n) = 𝔼_s p₁(n - s)` and `M(n) = 𝔼_s m_z(n - s)` -/
def Rn (Y : ℝ) (h : ℕ) (n : ℕ) : ℝ := lamAvg h (Lh Y h) p1 n
def Mn (Y z : ℝ) (h : ℕ) (n : ℕ) : ℝ := lamAvg h (Lh Y h) (mz z) n

/-- **Theorem 7.8(i) (`thm:almostprime-cond`), unconditional part**: for `z = c log Y` and `h ≥ h₀`,
all but `O_h(Y (log log Y)^C / log Y)` odd `n ∈ I` have `M(n) ≥ c' (log log Y)^{-C}`. -/
def Thm78i (c : ℝ) : Prop :=
  ∃ h0 : ℕ, ∃ C c' : ℝ, 0 < c' ∧ ∀ h : ℕ, h0 ≤ h → ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    (((Ib Y).filter (fun n => Odd n ∧
      Mn Y (c * Real.log Y) h n < c' * Real.log (Real.log Y) ^ (-C))).card : ℝ) ≤
      K * Y * Real.log (Real.log Y) ^ C / Real.log Y

/-- **Theorem 7.8(ii)**: under Hypothesis 7.7 for `h ≥ h₀`, `E_{h+1}(X) ≪_{h,b'} X/(log X)^{b'}` for
every fixed `0 < b' < min(b, 1/2)`. -/
def Thm78ii : Prop :=
  ∃ h0 : ℕ, ∀ h : ℕ, h0 ≤ h → ∀ b : ℝ, 0 < b → Hyp77 h b → ∀ b' : ℝ, 0 < b' → b' < min b (1 / 2) →
    ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X → (Ek (h + 1) X : ℝ) ≤ K * X / Real.log X ^ b'

/-! ## The deduction of Theorem 7.8(ii), conclusion step -/

/-- second moment of the model (proof of 7.8(ii)): `Σ_{n∈I} M(n)² ≤ Y 𝔼 𝔖_z(Δ) + O(W (log z)²)` -/
def SecondMoment (h : ℕ) (c : ℝ) : Prop :=
  ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    ∑ n ∈ Ib Y, Mn Y (c * Real.log Y) h n ^ 2 ≤
      Y * lamAvg2 h (Lh Y h) (fun S T => singZ (c * Real.log Y) ((S : ℤ) - T)) +
        K * (Wz (c * Real.log Y) : ℝ) * Real.log (c * Real.log Y) ^ 2

/-- the cross term (proof of 7.8(ii)): `Σ_{n∈I} R(n)M(n) ≥ Y 𝔼 𝔖_z(Δ) - O(Y/log Y)` (effective
Vaughan mean value, Akbary–Hambrook; explicit formula; zero-free region; log-free density) -/
def CrossTerm (h : ℕ) (c : ℝ) : Prop :=
  ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    Y * lamAvg2 h (Lh Y h) (fun S T => singZ (c * Real.log Y) ((S : ℤ) - T)) - K * Y / Real.log Y ≤
      ∑ n ∈ Ib Y, Rn Y h n * Mn Y (c * Real.log Y) h n

/-- truncating the singular series: `𝔼[1_{Δ≠0} |𝔖(Δ) - 𝔖_z(Δ)|] ≪ (log Y)^{-1/2}` -/
def SingTrunc (h : ℕ) (c : ℝ) : Prop :=
  ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    lamAvg2 h (Lh Y h) (fun S T => if S = T then 0 else
      |sing ((S : ℤ) - T) - singZ (c * Real.log Y) ((S : ℤ) - T)|) ≤ K / Real.log Y ^ (1 / 2 : ℝ)

/-- the prime diagonal: `𝔼[1_{Δ=0} Σ_{n∈I} p₁(n-S)²] ≪_h Y log Y / L^h` -/
def PrimeDiag (h : ℕ) : Prop :=
  ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
    lamAvg2 h (Lh Y h) (fun S T => if S = T then ∑ n ∈ Ib Y, p1 (n - S) ^ 2 else 0) ≤
      K * Y * Real.log Y / (Lh Y h : ℝ) ^ h

lemma singZ_nonneg (z : ℝ) (Δ : ℤ) : 0 ≤ singZ z Δ := by
  unfold singZ
  apply mul_nonneg (by norm_num)
  apply Finset.prod_nonneg
  intro p hp
  simp only [mem_filter, mem_Icc] at hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
  have hν : nuP p Δ ≤ 2 := by unfold nuP; split_ifs <;> norm_num
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

lemma lamAvg2_add (h L : ℕ) (G1 G2 : ℕ → ℕ → ℝ) :
    lamAvg2 h L (fun S T => G1 S T + G2 S T) = lamAvg2 h L G1 + lamAvg2 h L G2 := by
  unfold lamAvg2
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_add_distrib]

lemma lamAvg2_mono (h L : ℕ) (G1 G2 : ℕ → ℕ → ℝ) (hG : ∀ S T, G1 S T ≤ G2 S T) :
    lamAvg2 h L G1 ≤ lamAvg2 h L G2 := by
  unfold lamAvg2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun e' _ => hG _ _))

/-- `Σ_n R(n)² = 𝔼_{S,T} Σ_n p₁(n-S) p₁(n-T)` -/
lemma sum_Rn_sq (Y : ℝ) (h : ℕ) :
    ∑ n ∈ Ib Y, Rn Y h n ^ 2 =
      lamAvg2 h (Lh Y h) (fun S T => ∑ n ∈ Ib Y, p1 (n - S) * p1 (n - T)) := by
  unfold Rn lamAvg lamAvg2
  have key : ∀ n : ℕ, (((Lh Y h : ℝ) ^ h)⁻¹ * ∑ e : Fin h → Fin (Lh Y h), p1 (n - shift e)) ^ 2 =
      ((Lh Y h : ℝ) ^ h)⁻¹ ^ 2 * ∑ e : Fin h → Fin (Lh Y h), ∑ e' : Fin h → Fin (Lh Y h),
        p1 (n - shift e) * p1 (n - shift e') := by
    intro n; rw [mul_pow, sq (∑ e : Fin h → Fin (Lh Y h), p1 (n - shift e)), Finset.sum_mul_sum]
  simp_rw [key]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]

/-- **Theorem 7.8(ii), conclusion step**: from Hypothesis 7.7 and the second-moment, cross-term,
truncation and diagonal estimates, `Σ_{n∈I}(R(n) - M(n))² ≪ Y(log^{-b} + log^{-1/2} + log^{-1}) +
Y log Y/L^h + W (log z)²`; hence, for every `δ > 0`, the number of `n ∈ I` with `M(n) ≥ δ` and
`R(n) = 0` (an exception at budget `h`) is at most that bound divided by `δ²` (Chebyshev). -/
theorem thm78ii_block (h : ℕ) (c b : ℝ) (hH : Hyp77 h b) (hSM : SecondMoment h c)
    (hCT : CrossTerm h c) (hST : SingTrunc h c) (hPD : PrimeDiag h) :
    ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ δ : ℝ, 0 < δ →
      (((Ib Y).filter (fun n => δ ≤ Mn Y (c * Real.log Y) h n ∧ Rn Y h n = 0)).card : ℝ) * δ ^ 2 ≤
        K * (Y / Real.log Y ^ b + Y / Real.log Y ^ (1 / 2 : ℝ) + Y / Real.log Y +
          Y * Real.log Y / (Lh Y h : ℝ) ^ h +
          (Wz (c * Real.log Y) : ℝ) * Real.log (c * Real.log Y) ^ 2) := by
  obtain ⟨K1, Y1, h1⟩ := hH
  obtain ⟨K2, Y2, h2⟩ := hSM
  obtain ⟨K3, Y3, h3⟩ := hCT
  obtain ⟨K4, Y4, h4⟩ := hST
  obtain ⟨K5, Y5, h5⟩ := hPD
  refine ⟨|K1| + |K2| + 2 * |K3| + |K4| + |K5|, max (max (max Y1 Y2) (max Y3 Y4)) (max Y5 1),
    fun Y hY δ hδ => ?_⟩
  have hY1 : Y1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hY)
  have hY2 : Y2 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hY)
  have hY3 : Y3 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hY)
  have hY4 : Y4 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hY)
  have hY5 : Y5 ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY)
  have hYp : 1 ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
  set z := c * Real.log Y
  set L := Lh Y h
  set E1 := lamAvg2 h L (fun S T => if S = T then (0 : ℝ) else sing ((S : ℤ) - T))
  set Ez := lamAvg2 h L (fun S T => singZ z ((S : ℤ) - T))
  -- `Σ R² ≤ Y E1 + K1 Y/log^b + diag`
  have hR2 : ∑ n ∈ Ib Y, Rn Y h n ^ 2 ≤ Y * E1 + K1 * Y / Real.log Y ^ b +
      K5 * Y * Real.log Y / (L : ℝ) ^ h := by
    rw [sum_Rn_sq]
    have hsplit : (fun S T => ∑ n ∈ Ib Y, p1 (n - S) * p1 (n - T)) =
        (fun S T => (if S = T then (0 : ℝ) else ∑ n ∈ Ib Y, p1 (n - S) * p1 (n - T)) +
          (if S = T then ∑ n ∈ Ib Y, p1 (n - S) ^ 2 else 0)) := by
      funext S T; split_ifs with hST
      · subst hST; simp [sq]
      · simp
    rw [hsplit, lamAvg2_add]
    have := h1 Y hY1
    have := h5 Y hY5
    linarith
  -- `E1 - Ez ≤ E[1_{Δ≠0}|𝔖 - 𝔖_z|]`
  have hE : E1 - Ez ≤ K4 / Real.log Y ^ (1 / 2 : ℝ) := by
    refine le_trans ?_ (h4 Y hY4)
    have : E1 ≤ Ez + lamAvg2 h L (fun S T => if S = T then 0 else
        |sing ((S : ℤ) - T) - singZ z ((S : ℤ) - T)|) := by
      rw [← lamAvg2_add]
      apply lamAvg2_mono
      intro S T
      split_ifs
      · simp; exact singZ_nonneg _ _
      · have := le_abs_self (sing ((S : ℤ) - T) - singZ z ((S : ℤ) - T)); linarith
    linarith
  -- the square of the difference
  have hdiff : ∑ n ∈ Ib Y, (Rn Y h n - Mn Y z h n) ^ 2 =
      ∑ n ∈ Ib Y, Rn Y h n ^ 2 - 2 * ∑ n ∈ Ib Y, Rn Y h n * Mn Y z h n +
        ∑ n ∈ Ib Y, Mn Y z h n ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _; ring
  have hM2 := h2 Y hY2
  have hRM := h3 Y hY3
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hYp
  have htot : ∑ n ∈ Ib Y, (Rn Y h n - Mn Y z h n) ^ 2 ≤
      Y * (K4 / Real.log Y ^ (1 / 2 : ℝ)) + K1 * Y / Real.log Y ^ b +
        K5 * Y * Real.log Y / (L : ℝ) ^ h + 2 * (K3 * Y / Real.log Y) +
        K2 * (Wz z : ℝ) * Real.log z ^ 2 := by
    rw [hdiff]
    have : Y * E1 - Y * Ez ≤ Y * (K4 / Real.log Y ^ (1 / 2 : ℝ)) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hE (by linarith)
    linarith
  -- Chebyshev
  have hcheb : (((Ib Y).filter (fun n => δ ≤ Mn Y z h n ∧ Rn Y h n = 0)).card : ℝ) * δ ^ 2 ≤
      ∑ n ∈ Ib Y, (Rn Y h n - Mn Y z h n) ^ 2 := by
    calc (((Ib Y).filter (fun n => δ ≤ Mn Y z h n ∧ Rn Y h n = 0)).card : ℝ) * δ ^ 2
        = ∑ n ∈ (Ib Y).filter (fun n => δ ≤ Mn Y z h n ∧ Rn Y h n = 0), δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Ib Y).filter (fun n => δ ≤ Mn Y z h n ∧ Rn Y h n = 0),
            (Rn Y h n - Mn Y z h n) ^ 2 := by
          apply Finset.sum_le_sum; intro n hn
          simp only [mem_filter] at hn
          rw [hn.2.2, zero_sub, neg_sq]
          exact pow_le_pow_left₀ hδ.le hn.2.1 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => sq_nonneg _)
  refine hcheb.trans (htot.trans ?_)
  -- constants
  have hW : 0 ≤ (Wz z : ℝ) * Real.log z ^ 2 := by positivity
  have hA1 : 0 ≤ Y / Real.log Y ^ b := by positivity
  have hA2 : 0 ≤ Y / Real.log Y ^ (1 / 2 : ℝ) := by positivity
  have hA3 : 0 ≤ Y / Real.log Y := by positivity
  have hA4 : 0 ≤ Y * Real.log Y / (L : ℝ) ^ h := by positivity
  have e1 : Y * (K4 / Real.log Y ^ (1 / 2 : ℝ)) = K4 * (Y / Real.log Y ^ (1 / 2 : ℝ)) := by ring
  have e2 : K1 * Y / Real.log Y ^ b = K1 * (Y / Real.log Y ^ b) := by ring
  have e3 : K5 * Y * Real.log Y / (L : ℝ) ^ h = K5 * (Y * Real.log Y / (L : ℝ) ^ h) := by ring
  have e4 : 2 * (K3 * Y / Real.log Y) = 2 * K3 * (Y / Real.log Y) := by ring
  have e5 : K2 * (Wz z : ℝ) * Real.log z ^ 2 = K2 * ((Wz z : ℝ) * Real.log z ^ 2) := by ring
  rw [e1, e2, e3, e4, e5]
  have b1 := mul_le_mul_of_nonneg_right (le_abs_self K4) hA2
  have b2 := mul_le_mul_of_nonneg_right (le_abs_self K1) hA1
  have b3 := mul_le_mul_of_nonneg_right (le_abs_self K5) hA4
  have b4 := mul_le_mul_of_nonneg_right (show 2 * K3 ≤ 2 * |K3| by linarith [le_abs_self K3]) hA3
  have b5 := mul_le_mul_of_nonneg_right (le_abs_self K2) hW
  have hK : 0 ≤ |K1| + |K2| + 2 * |K3| + |K4| + |K5| := by positivity
  nlinarith [abs_nonneg K1, abs_nonneg K2, abs_nonneg K3, abs_nonneg K4, abs_nonneg K5]

end

end E4
