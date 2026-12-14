import E3.TheoremS
import E3.Rudnev

/-!
# Theorem NC_K (paper v26, `thm:barriers-NC`, Thm 10.32): definitions and statements

* `MSnatBox`: the box-law clauses of the fixed-gap middle sieve MS♮ (paper v26 Thm 10.31,
  `thm:barriers-MSnat`), stated with the paper's quantifiers.
* `NCK`: modular non-covering with an absolute `K_*`.
* Bonferroni inequalities for products `∏ (1 - x_p)`, `x_p ∈ [0,1]` (pointwise and in mean).
-/

namespace E3

open Finset Real

/-- Indicator of the event `B_q = {∑ 2^{a_i} ≡ t_q (mod q)}`. -/
noncomputable def hitI {K : ℕ} (q : ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : ℝ := if hit q t a then 1 else 0

/-- `x_S = ∏_{q ∈ S} 1_{B_q}`. -/
noncomputable def xS {K : ℕ} (S : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : ℝ := ∏ q ∈ S, hitI q t a

/-- Indicator of avoiding every prime of `P`: `∏_{q∈P} (1 - 1_{B_q})`. -/
noncomputable def avoidI {K : ℕ} (P : Finset ℕ) (t : ℕ → ℕ) (a : Fin K → ℕ) : ℝ :=
  ∏ q ∈ P, (1 - hitI q t a)

/-- A divisor-polynomial weight `w = ∑_{S ∈ supp} λ_S x_S`. -/
structure SieveWeight where
  supp : Finset (Finset ℕ)
  coef : Finset ℕ → ℝ

/-- Evaluation of a weight at a tuple. -/
noncomputable def SieveWeight.eval {K : ℕ} (w : SieveWeight) (t : ℕ → ℕ) (a : Fin K → ℕ) : ℝ :=
  ∑ S ∈ w.supp, w.coef S * xS S t a

/-- The box law `L_H`: exponents independent and uniform on `[0,H)`. -/
noncomputable def boxMean (K H : ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ := (∑ a ∈ box K H, f a) / (H : ℝ) ^ K

/-- `V(S) = ∏_{p∈S} (1 - 1/p)`. -/
noncomputable def Vprod (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))

/-- **MS♮, box-law clauses** (paper v26, Theorem 10.31 `thm:barriers-MSnat`, "the fixed-gap
middle sieve"): "Fix `c' ∈ (0,1/3)`, `a ∈ (0,1/2)`, `b > 2` and `r ≥ 1`; let `η > 0` be small
enough and `K` a large enough fixed even integer. Let `c, C'` be the constants of Theorems 10.20
and 10.28 and `κ_* = cη²/(4(C'+1))`. For every head `P₀` (orders at most `Z₁`) with survivor event
`G`, every set `Q` of dense middle primes (`Z₁ < ord_q 2 < H^η`, `q < ord_q(2)^b`) with any targets,
and `Π = ∏_{p∈P₀∪Q}(1-1/p)`, there are weights `w^± = ∑_S λ_S x_S`, `|λ_S| ≤ 1`, supported on
squarefree `S ⊆ Q` with `∏_{q∈S} q ≤ H^a`, such that: (i) `w^- ≤ 1_{avoid Q} ≤ w^+` pointwise;
(ii) in the complete model and in the box law alike, `cΠ ≤ L(1_G w^-) ≤ C'Π` and
`L(1_G(w^+ - w^-)) ≤ κ_*Π`; (iii) for every set `J` of at most `r` tail primes `p ≤ A₁H` with
`ord_p 2 ≥ H^η` and any targets, `L(1_G w^± 1_{A_J}) = L(1_G w^±)/N_J + o(Π/N_J)`, uniformly, in both
laws." Here `Z₁ = exp((log H)^{c'})` and `L` is the box law on `[0,H)^K`.

Quantifier order (from the paper's dependency chain, Thm 10.32 proof): `c, C'` depend only on
`c', a, b` (uniform in `K` above a fixed threshold); `η₀` on `c', a, b`; `K₀` on `η, r`; the
threshold `H₀` on everything including the fixed `A₁` and the `o(·)` tolerance `ε`. Only the
box-law clauses are stated (the complete-model clauses are not used by Theorem 10.32). -/
def MSnatBox : Prop :=
  ∀ c' a b : ℝ, 0 < c' → c' < 1 / 3 → 0 < a → a < 1 / 2 → 2 < b →
  ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ r : ℕ, 1 ≤ r →
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → Even K → ∀ A₁ : ℝ, 1 ≤ A₁ → ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ,
  ∀ H : ℕ, H₀ ≤ H →
  ∀ (P₀ Q : Finset ℕ) (t : ℕ → ℕ),
    (∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Real.exp (Real.log H ^ c')) →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ Real.exp (Real.log H ^ c') < ord2 q ∧ (ord2 q : ℝ) < (H : ℝ) ^ η ∧
      (q : ℝ) < (ord2 q : ℝ) ^ b) →
    ∃ wm wp : SieveWeight,
      -- support and coefficients
      (∀ w ∈ [wm, wp], ∀ S ∈ w.supp, S ⊆ Q ∧ (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a ∧ |w.coef S| ≤ 1) ∧
      -- (i) pointwise sandwich
      (∀ x : Fin K → ℕ, wm.eval t x ≤ avoidI Q t x ∧ avoidI Q t x ≤ wp.eval t x) ∧
      -- (ii) box law
      c * Vprod (P₀ ∪ Q) ≤ boxMean K H (fun x => avoidI P₀ t x * wm.eval t x) ∧
      boxMean K H (fun x => avoidI P₀ t x * wm.eval t x) ≤ C' * Vprod (P₀ ∪ Q) ∧
      boxMean K H (fun x => avoidI P₀ t x * (wp.eval t x - wm.eval t x))
        ≤ c * η ^ 2 / (4 * (C' + 1)) * Vprod (P₀ ∪ Q) ∧
      -- (iii) tail independence, box law
      (∀ (J : Finset ℕ) (tJ : ℕ → ℕ), J.card ≤ r →
        (∀ p ∈ J, p.Prime ∧ (p : ℝ) ≤ A₁ * H ∧ (H : ℝ) ^ η ≤ ord2 p) →
        ∀ w ∈ [wm, wp],
          |boxMean K H (fun x => avoidI P₀ t x * w.eval t x * xS J tJ x)
            - boxMean K H (fun x => avoidI P₀ t x * w.eval t x) / (∏ p ∈ J, (p : ℝ))|
            ≤ ε * Vprod (P₀ ∪ Q) / (∏ p ∈ J, (p : ℝ)))

/-- **Theorem NC_K** (paper v26, Theorem 10.32 `thm:barriers-NC`, "modular non-covering"):
"There is an absolute even `K_*` such that for every `A ≥ 1` there is `H₀(A)` with the following
property. For `H ≥ H₀(A)`, every set `P` of odd primes with `∏_{q∈P} q ≤ 2^{AH}` and every choice of
residues `r_q` leave at least `≫ H^{K_*}/log H` tuples `(a_1,…,a_{K_*}) ∈ [0,H)^{K_*}` with
`∑_i 2^{a_i} ≢ r_q (mod q)` for every `q ∈ P`, with an absolute implied constant." -/
def NCK : Prop :=
  ∃ K : ℕ, Even K ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ A : ℝ, 1 ≤ A → ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H) →
      c₁ * (H : ℝ) ^ K / Real.log H ≤ boxSurvivors K H P r

/-! ## Bonferroni for `∏ (1 - x_p)` -/

/-- Truncated inclusion–exclusion `f_r(T) = ∑_{J ⊆ T, |J| ≤ r} (-1)^{|J|} ∏_{p∈J} x_p`. -/
noncomputable def bonf (r : ℕ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ J ∈ T.powerset, if J.card ≤ r then (-1) ^ J.card * ∏ p ∈ J, x p else 0

/-- Elementary symmetric sums `e_j(T) = ∑_{J ⊆ T, |J| = j} ∏_{p∈J} x_p`. -/
noncomputable def esym (j : ℕ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ J ∈ T.powerset, if J.card = j then ∏ p ∈ J, x p else 0

lemma bonf_empty (r : ℕ) (x : ℕ → ℝ) : bonf r ∅ x = 1 := by simp [bonf]

lemma bonf_zero (T : Finset ℕ) (x : ℕ → ℝ) : bonf 0 T x = 1 := by
  unfold bonf
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ
    have : ¬ J.card ≤ 0 := by
      intro h; apply hJ; exact Finset.card_eq_zero.1 (by omega)
    simp [this]
  · simp

lemma bonf_insert (r : ℕ) (T : Finset ℕ) (q : ℕ) (hq : q ∉ T) (x : ℕ → ℝ) :
    bonf (r + 1) (insert q T) x = bonf (r + 1) T x - x q * bonf r T x := by
  unfold bonf
  rw [Finset.sum_powerset_insert hq, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl (fun J hJ => ?_)
  have hqJ : q ∉ J := fun h => hq (Finset.mem_powerset.1 hJ h)
  rw [Finset.card_insert_of_notMem hqJ, Finset.prod_insert hqJ]
  by_cases h : J.card ≤ r
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h]; ring

/-- **Bonferroni inequalities**: for `x_p ∈ [0,1]`, `(-1)^r (f_r(T) - ∏_{p∈T}(1-x_p)) ≥ 0`;
i.e. odd truncations are lower bounds and even truncations are upper bounds. -/
lemma bonferroni (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    ∀ r : ℕ, 0 ≤ (-1) ^ r * (bonf r T x - ∏ p ∈ T, (1 - x p)) := by
  induction T using Finset.induction_on with
  | empty => intro r; simp [bonf_empty]
  | insert q T hq ih =>
    have hxT : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxq := hx q (Finset.mem_insert_self _ _)
    have ih' := ih hxT
    intro r
    cases r with
    | zero =>
      rw [bonf_zero, pow_zero, one_mul, sub_nonneg]
      exact Finset.prod_le_one₀ (fun p hp => by have := hx p hp; linarith)
        (fun p hp => by have := hx p hp; linarith)
    | succ r =>
      rw [bonf_insert r T q hq, Finset.prod_insert hq]
      have h1 := ih' (r + 1)
      have h2 := ih' r
      have e : (-1 : ℝ) ^ (r + 1) * (bonf (r + 1) T x - x q * bonf r T x - (1 - x q) * ∏ p ∈ T, (1 - x p))
          = (-1) ^ (r + 1) * (bonf (r + 1) T x - ∏ p ∈ T, (1 - x p))
            + x q * ((-1) ^ r * (bonf r T x - ∏ p ∈ T, (1 - x p))) := by ring
      rw [e]
      exact add_nonneg h1 (mul_nonneg hxq.1 h2)

/-- Odd truncations are lower bounds. -/
lemma bonf_le_prod (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) (r : ℕ)
    (hr : Odd r) : bonf r T x ≤ ∏ p ∈ T, (1 - x p) := by
  have := bonferroni T x hx r
  rw [hr.neg_one_pow] at this; linarith

/-- Even truncations are upper bounds. -/
lemma prod_le_bonf (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) (r : ℕ)
    (hr : Even r) : ∏ p ∈ T, (1 - x p) ≤ bonf r T x := by
  have := bonferroni T x hx r
  rw [hr.neg_one_pow] at this; linarith

lemma bonf_succ (r : ℕ) (T : Finset ℕ) (x : ℕ → ℝ) :
    bonf (r + 1) T x = bonf r T x + (-1) ^ (r + 1) * esym (r + 1) T x := by
  unfold bonf esym
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl (fun J _ => ?_)
  by_cases h : J.card ≤ r
  · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; ring
  · by_cases h' : J.card = r + 1
    · rw [if_pos (by omega), if_neg h, if_pos h', h']; ring
    · rw [if_neg (by omega), if_neg h, if_neg h']; ring

lemma esym_insert (j : ℕ) (T : Finset ℕ) (q : ℕ) (hq : q ∉ T) (x : ℕ → ℝ) :
    esym (j + 1) (insert q T) x = esym (j + 1) T x + x q * esym j T x := by
  unfold esym
  rw [Finset.sum_powerset_insert hq, Finset.mul_sum]
  congr 1
  refine sum_congr rfl (fun J hJ => ?_)
  have hqJ : q ∉ J := fun h => hq (Finset.mem_powerset.1 hJ h)
  rw [Finset.card_insert_of_notMem hqJ, Finset.prod_insert hqJ]
  by_cases h : J.card = j
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]; ring

lemma esym_zero (T : Finset ℕ) (x : ℕ → ℝ) : esym 0 T x = 1 := by
  unfold esym
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ hJ; rw [if_neg (fun h => hJ (Finset.card_eq_zero.1 h))]
  · simp

lemma esym_empty_succ (j : ℕ) (x : ℕ → ℝ) : esym (j + 1) ∅ x = 0 := by simp [esym]

/-- `e_j(T) ≤ (∑_{p∈T} x_p)^j / j!` for `x ≥ 0`. -/
lemma esym_le (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ T, 0 ≤ x p) :
    ∀ j : ℕ, esym j T x ≤ (∑ p ∈ T, x p) ^ j / j.factorial := by
  induction T using Finset.induction_on with
  | empty => intro j; cases j <;> simp [esym_zero, esym_empty_succ]
  | insert q T hq ih =>
    have hxT : ∀ p ∈ T, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxq := hx q (Finset.mem_insert_self _ _)
    have ih' := ih hxT
    have hs0 : 0 ≤ ∑ p ∈ T, x p := Finset.sum_nonneg hxT
    intro j
    cases j with
    | zero => simp [esym_zero]
    | succ j =>
      rw [esym_insert j T q hq, Finset.sum_insert hq]
      set s := ∑ p ∈ T, x p
      have h1 := ih' (j + 1)
      have h2 := ih' j
      -- (x + s)^{j+1} ≥ s^{j+1} + (j+1) x s^j
      have hbin : s ^ (j + 1) + (j + 1) * x q * s ^ j ≤ (x q + s) ^ (j + 1) := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0 by norm_num) (j + 1)
        rcases eq_or_lt_of_le hs0 with hs | hs
        · rw [← hs]; cases j <;> simp [pow_succ]; positivity
        · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x q / s by
            have : 0 ≤ x q / s := div_nonneg hxq hs.le
            linarith) (j + 1)
          have e : (x q + s) ^ (j + 1) = s ^ (j + 1) * (1 + x q / s) ^ (j + 1) := by
            rw [← mul_pow]; congr 1; field_simp; ring
          rw [e]
          have hsj : 0 < s ^ (j + 1) := by positivity
          calc s ^ (j + 1) + (j + 1) * x q * s ^ j = s ^ (j + 1) * (1 + (↑(j + 1) : ℝ) * (x q / s)) := by
                field_simp; push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb hsj.le
      have hf : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by push_cast [Nat.factorial_succ]; ring
      have hfpos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      calc esym (j + 1) T x + x q * esym j T x
          ≤ s ^ (j + 1) / (j + 1).factorial + x q * (s ^ j / j.factorial) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hxq)
        _ = (s ^ (j + 1) + (j + 1) * x q * s ^ j) / (j + 1).factorial := by
            rw [hf]; field_simp
        _ ≤ (x q + s) ^ (j + 1) / (j + 1).factorial :=
            div_le_div_of_nonneg_right hbin (by positivity)

end E3
