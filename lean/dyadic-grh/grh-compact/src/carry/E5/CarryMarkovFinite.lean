import Mathlib

/-!
# Finite-state chains with transition rewards: block moments and exponential tails

A labelled chain on a finite state type `S` with finite label type `L`: from `s`, label `ℓ` has
probability `p s ℓ` and leads to `next s ℓ`; a reward `g : S → L → ℝ` is collected on each transition.
Expectations of functions of the accumulated reward and the final state are given by the `n`-step
operator `iter`:
`iter 0 φ a s = φ a s`, `iter (n+1) φ a s = Σ_ℓ p s ℓ · iter n φ (a + g s ℓ) (next s ℓ)`.

* Operator algebra: `iter_add` (Markov composition), `iter_mono`, `iter_mono_on` (only reachable
  accumulators), `iter_shift`, `iter_const_mul`, `iter_add_fun`, `iter_complement`, `iter_scale`.
* `block_mgf_le` / `blocks_mgf_le`: if every start has `b`-step mean reward `≤ m b` (rewards in
  `[0,1]`), then `E_s exp(t S_{kb}/b) ≤ (1 − m + m e^t)^k`, uniformly in the start.
* `upper_tail`: for `m < θ`, `Pr_s(S_n ≥ θ n) ≤ A e^{−κ n}` for all `n` and `s`.
* `mean_osc_le`, `mean_le_stationary`: a `d`-step common atom of mass `γ` gives
  `|E_s S_n − n ν(ḡ)| ≤ d/γ` for a stationary law `ν`.
* `upper_tail_of_stationary`, `lower_tail_of_stationary`: exponential tails on both sides of the
  stationary mean reward.
-/

namespace E5.Carry.Markov

open Finset Real

noncomputable section

/-- A labelled stochastic chain. -/
structure LChain (S L : Type*) [Fintype S] [Fintype L] where
  p : S → L → ℝ
  next : S → L → S
  nonneg : ∀ s ℓ, 0 ≤ p s ℓ
  row_sum : ∀ s, ∑ ℓ, p s ℓ = 1

variable {S L : Type*} [Fintype S] [Fintype L]

namespace LChain

/-- The `n`-step operator. -/
def iter (C : LChain S L) (g : S → L → ℝ) : ℕ → (ℝ → S → ℝ) → ℝ → S → ℝ
  | 0, φ, a, s => φ a s
  | n + 1, φ, a, s => ∑ ℓ, C.p s ℓ * iter C g n φ (a + g s ℓ) (C.next s ℓ)

variable (C : LChain S L) (g : S → L → ℝ)

@[simp] lemma iter_zero (φ : ℝ → S → ℝ) (a : ℝ) (s : S) : C.iter g 0 φ a s = φ a s := rfl

lemma iter_succ (n : ℕ) (φ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter g (n + 1) φ a s = ∑ ℓ, C.p s ℓ * C.iter g n φ (a + g s ℓ) (C.next s ℓ) := rfl

/-- **Markov composition.** -/
lemma iter_add (n m : ℕ) (φ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter g (n + m) φ a s = C.iter g n (fun x s' => C.iter g m φ x s') a s := by
  induction n generalizing a s with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, iter_succ, iter_succ]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [ih]

lemma iter_const (n : ℕ) (c : ℝ) (a : ℝ) (s : S) : C.iter g n (fun _ _ => c) a s = c := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ]
    simp_rw [ih]
    rw [← Finset.sum_mul, C.row_sum, one_mul]

lemma iter_mono (n : ℕ) {φ ψ : ℝ → S → ℝ} (h : ∀ x s, φ x s ≤ ψ x s) (a : ℝ) (s : S) :
    C.iter g n φ a s ≤ C.iter g n ψ a s := by
  induction n generalizing a s with
  | zero => exact h a s
  | succ n ih =>
    rw [iter_succ, iter_succ]
    exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (ih _ _) (C.nonneg s ℓ)

lemma iter_const_mul (n : ℕ) (c : ℝ) (φ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter g n (fun x s => c * φ x s) a s = c * C.iter g n φ a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, iter_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [ih]; ring

lemma iter_add_fun (n : ℕ) (φ ψ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter g n (fun x s => φ x s + ψ x s) a s = C.iter g n φ a s + C.iter g n ψ a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, iter_succ, iter_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [ih]; ring

lemma iter_sub_fun (n : ℕ) (φ ψ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter g n (fun x s => φ x s - ψ x s) a s = C.iter g n φ a s - C.iter g n ψ a s := by
  have h := C.iter_add_fun g n (fun x s => φ x s - ψ x s) ψ a s
  simp only [sub_add_cancel] at h
  linarith

lemma iter_shift (n : ℕ) (φ : ℝ → S → ℝ) (a c : ℝ) (s : S) :
    C.iter g n φ (a + c) s = C.iter g n (fun x s => φ (a + x) s) c s := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, iter_succ]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [← ih, add_assoc]

lemma iter_nonneg (n : ℕ) {φ : ℝ → S → ℝ} (h : ∀ x s, 0 ≤ φ x s) (a : ℝ) (s : S) :
    0 ≤ C.iter g n φ a s := by
  have := C.iter_mono g n (φ := fun _ _ => 0) h a s
  rwa [iter_const] at this

/-- Rescaling the reward. -/
lemma iter_scale (c : ℝ) (hc : c ≠ 0) (n : ℕ) (φ : ℝ → S → ℝ) (a : ℝ) (s : S) :
    C.iter (fun s ℓ => c * g s ℓ) n φ a s = C.iter g n (fun x s => φ (c * x) s) (a / c) s := by
  induction n generalizing a s with
  | zero => simp only [iter_zero]; congr 1; field_simp
  | succ n ih =>
    rw [iter_succ, iter_succ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ih]; congr 2; field_simp

/-- The complementary reward `1 − g`. -/
lemma iter_complement (n : ℕ) (φ : ℝ → S → ℝ) (a a' : ℝ) (s : S) :
    C.iter g n φ a s = C.iter (fun s ℓ => 1 - g s ℓ) n (fun x s => φ (a + a' + n - x) s) a' s := by
  induction n generalizing a a' s with
  | zero => simp only [iter_zero, Nat.cast_zero]; congr 1; ring
  | succ n ih =>
    rw [iter_succ, iter_succ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ih (a + g s ℓ) (a' + (1 - g s ℓ))]
    congr 2
    funext x t
    congr 1; push_cast; ring

/-! ### Rewards in `[0, 1]` -/

/-- Rewards in `[0,1]`. -/
def UnitReward (g : S → L → ℝ) : Prop := ∀ s ℓ, 0 ≤ g s ℓ ∧ g s ℓ ≤ 1

variable {g}

lemma UnitReward.compl (hg : UnitReward g) : UnitReward (fun s ℓ => 1 - g s ℓ) := fun s ℓ =>
  ⟨by linarith [(hg s ℓ).2], by linarith [(hg s ℓ).1]⟩

/-- Monotonicity needing the inequality only on the reachable accumulators `[a, a + n]`. -/
lemma iter_mono_on (hg : UnitReward g) (n : ℕ) {φ ψ : ℝ → S → ℝ} (a : ℝ)
    (h : ∀ x s, a ≤ x → x ≤ a + n → φ x s ≤ ψ x s) (s : S) :
    C.iter g n φ a s ≤ C.iter g n ψ a s := by
  induction n generalizing a s with
  | zero => exact h a s le_rfl (by simp)
  | succ n ih =>
    rw [iter_succ, iter_succ]
    refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (ih _ (fun x t h1 h2 => ?_) _)
      (C.nonneg s ℓ)
    obtain ⟨g0, g1⟩ := hg s ℓ
    exact h x t (by linarith) (by push_cast; linarith)

/-- The accumulated reward stays in `[a, a + n]`: exponential form. -/
lemma iter_exp_le (hg : UnitReward g) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (a : ℝ) (s : S) :
    C.iter g n (fun x _ => Real.exp (t * x)) a s ≤ Real.exp (t * (a + n)) := by
  have := C.iter_mono_on hg n (ψ := fun _ _ => Real.exp (t * (a + n))) a
    (fun x _ _ h2 => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 ht)) s
  rwa [iter_const] at this

variable (g)

/-- The mean `n`-step reward from `s`. -/
def mean (n : ℕ) (s : S) : ℝ := C.iter g n (fun x _ => x) 0 s

lemma iter_id (n : ℕ) (a : ℝ) (s : S) : C.iter g n (fun x _ => x) a s = a + C.mean g n s := by
  unfold mean
  have := C.iter_shift g n (fun x _ => x) a 0 s
  rw [add_zero] at this
  rw [this, C.iter_add_fun g n (fun _ _ => a) (fun x _ => x), iter_const]

lemma mean_succ (n : ℕ) (s : S) :
    C.mean g (n + 1) s = ∑ ℓ, C.p s ℓ * (g s ℓ + C.mean g n (C.next s ℓ)) := by
  unfold mean
  rw [iter_succ]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [iter_id, zero_add]; rfl

variable {g}

lemma mean_nonneg (hg : UnitReward g) (n : ℕ) (s : S) : 0 ≤ C.mean g n s := by
  have := C.iter_mono_on hg n (φ := fun _ _ => 0) (ψ := fun x _ => x) 0 (fun x _ h1 _ => h1) s
  rwa [iter_const] at this

lemma mean_le (hg : UnitReward g) (n : ℕ) (s : S) : C.mean g n s ≤ n := by
  have := C.iter_mono_on hg n (φ := fun x _ => x) (ψ := fun _ _ => (n : ℝ)) 0
    (fun x _ _ h2 => by linarith) s
  rwa [iter_const] at this

lemma mean_complement (n : ℕ) (s : S) :
    C.mean g n s = n - C.mean (fun s ℓ => 1 - g s ℓ) n s := by
  unfold mean
  rw [C.iter_complement g n (fun x _ => x) 0 0 s]
  simp only [zero_add]
  rw [C.iter_sub_fun _ n (fun _ _ => (n : ℝ)) (fun x _ => x), iter_const]

/-! ### Convexity and block moments -/

lemma exp_le_convex (t x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 - x + x * Real.exp t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) (by linarith : 0 ≤ 1 - x) hx0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm t x]; linarith

/-- **Block moment.** -/
theorem block_mgf_le (hg : UnitReward g) (b : ℕ) (hb : 0 < b) (m : ℝ)
    (hm : ∀ s, C.mean g b s ≤ m * b) (t : ℝ) (ht : 0 ≤ t) (s : S) :
    C.iter g b (fun x _ => Real.exp (t * x / b)) 0 s ≤ 1 - m + m * Real.exp t := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := C.iter_mono_on hg b (ψ := fun x _ => 1 + (Real.exp t - 1) / b * x) 0
    (fun x _ h1 h2 => by
      have hx0 : 0 ≤ x / b := div_nonneg h1 hb'.le
      have hx1 : x / b ≤ 1 := by rw [div_le_one hb']; linarith
      have := exp_le_convex t (x / b) hx0 hx1
      calc Real.exp (t * x / b) = Real.exp (t * (x / b)) := by ring_nf
        _ ≤ 1 - x / b + x / b * Real.exp t := this
        _ = 1 + (Real.exp t - 1) / b * x := by field_simp; try ring) s
  refine h1.trans ?_
  rw [C.iter_add_fun g b (fun _ _ => 1) (fun x _ => (Real.exp t - 1) / b * x), iter_const,
    C.iter_const_mul g b ((Real.exp t - 1) / b) (fun x _ => x)]
  have hm' := hm s
  unfold mean at hm'
  have het : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have : (Real.exp t - 1) / b * C.iter g b (fun x _ => x) 0 s ≤ (Real.exp t - 1) / b * (m * b) :=
    mul_le_mul_of_nonneg_left hm' (div_nonneg het hb'.le)
  have e : (Real.exp t - 1) / b * (m * b) = m * Real.exp t - m := by field_simp; try ring
  linarith

/-- **Induction over blocks.** -/
theorem blocks_mgf_le (hg : UnitReward g) (b : ℕ) (hb : 0 < b) (m : ℝ)
    (hm : ∀ s, C.mean g b s ≤ m * b) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (s : S) :
    C.iter g (k * b) (fun x _ => Real.exp (t * x / b)) 0 s ≤ (1 - m + m * Real.exp t) ^ k := by
  set B := 1 - m + m * Real.exp t with hBdef
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hB : 0 ≤ B :=
      le_trans (C.iter_nonneg g b (fun _ _ => (Real.exp_pos _).le) 0 s)
        (C.block_mgf_le hg b hb m hm t ht s)
    rw [show (k + 1) * b = b + k * b by ring, iter_add]
    have hstep : ∀ x s', C.iter g (k * b) (fun x _ => Real.exp (t * x / b)) x s' ≤
        B ^ k * Real.exp (t * x / b) := by
      intro x s'
      have e := C.iter_shift g (k * b) (fun x _ => Real.exp (t * x / b)) x 0 s'
      rw [add_zero] at e
      rw [e]
      have e2 : (fun y (_ : S) => Real.exp (t * (x + y) / b)) =
          (fun y (_ : S) => Real.exp (t * x / b) * Real.exp (t * y / b)) := by
        funext y _; rw [← Real.exp_add]; ring_nf
      rw [e2, iter_const_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ih s') (Real.exp_pos _).le
    refine (C.iter_mono g b hstep 0 s).trans ?_
    rw [C.iter_const_mul g b (B ^ k) (fun x _ => Real.exp (t * x / b)), pow_succ]
    exact mul_le_mul_of_nonneg_left (C.block_mgf_le hg b hb m hm t ht s) (pow_nonneg hB k)

/-- `e^t ≤ 1 + t + t²` on `[0,1]`. -/
lemma exp_le_quad (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith

/-- **Upper tail.** -/
theorem upper_tail (hg : UnitReward g) (b : ℕ) (hb : 0 < b) (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hm : ∀ s, C.mean g b s ≤ m * b) (θ : ℝ) (hθ : m < θ) :
    ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n : ℕ) (s : S),
      C.iter g n (fun x _ => if θ * n ≤ x then 1 else 0) 0 s ≤ A * Real.exp (-κ * n) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set t := min 1 ((θ - m) / 2) with htdef
  have ht0 : 0 < t := lt_min one_pos (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (θ - m) / 2 := min_le_right _ _
  have hθ0 : 0 < θ := lt_of_le_of_lt hm0 hθ
  set B := 1 - m + m * Real.exp t with hBdef
  set ρ := Real.exp (-t * θ) * B with hρdef
  set ρ0 := 1 - t * (θ - m) / (2 * (1 + t * θ)) with hρ0def
  have hB0 : 0 ≤ B := by
    have : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
    nlinarith
  have hρ0pos : 0 < ρ0 := by
    rw [hρ0def]
    have : t * (θ - m) / (2 * (1 + t * θ)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hρ0lt : ρ0 < 1 := by
    rw [hρ0def]
    have : 0 < t * (θ - m) / (2 * (1 + t * θ)) := by
      apply div_pos (mul_pos ht0 (by linarith)) (by positivity)
    linarith
  have hρ0le : ρ ≤ ρ0 := by
    have hBq : B ≤ 1 + m * t + m * t ^ 2 := by
      have := exp_le_quad t ht0.le ht1
      rw [hBdef]; nlinarith
    have hE : Real.exp (-t * θ) ≤ 1 / (1 + t * θ) := by
      rw [le_div_iff₀ (by positivity)]
      have h := Real.add_one_le_exp (t * θ)
      calc Real.exp (-t * θ) * (1 + t * θ) ≤ Real.exp (-t * θ) * Real.exp (t * θ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show -t * θ + t * θ = 0 by ring, Real.exp_zero]
    have hρ' : ρ ≤ (1 + m * t + m * t ^ 2) / (1 + t * θ) := by
      rw [hρdef]
      calc Real.exp (-t * θ) * B ≤ 1 / (1 + t * θ) * (1 + m * t + m * t ^ 2) :=
            mul_le_mul hE hBq hB0 (by positivity)
        _ = _ := by ring
    refine hρ'.trans ?_
    rw [hρ0def, div_le_iff₀ (by positivity)]
    have : 1 + m * t + m * t ^ 2 ≤ 1 + t * θ - t * (θ - m) / 2 := by
      have : m * t ^ 2 ≤ t * (θ - m) / 2 := by
        have := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hm0 ht0.le)
        nlinarith
      linarith
    have e : (1 - t * (θ - m) / (2 * (1 + t * θ))) * (1 + t * θ) = 1 + t * θ - t * (θ - m) / 2 := by
      field_simp; try ring
    linarith
  have hρ0 : 0 ≤ ρ := mul_nonneg (Real.exp_pos _).le hB0
  set κ := -Real.log ρ0 / b with hκdef
  have hκ : 0 < κ := div_pos (by linarith [Real.log_neg hρ0pos hρ0lt]) hb'
  refine ⟨Real.exp t / ρ0, κ, by positivity, hκ, fun n s => ?_⟩
  -- Markov's inequality
  have hmk : C.iter g n (fun x _ => if θ * n ≤ x then 1 else 0) 0 s ≤
      Real.exp (-t * θ * n / b) * C.iter g n (fun x _ => Real.exp (t * x / b)) 0 s := by
    rw [← C.iter_const_mul]
    apply C.iter_mono
    intro x _
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      have : 0 ≤ t * (x - θ * n) / b := div_nonneg (mul_nonneg ht0.le (by linarith)) hb'.le
      calc (0 : ℝ) ≤ t * (x - θ * n) / b := this
        _ = -t * θ * n / b + t * x / b := by ring
    · exact (Real.exp_pos _).le
  -- split `n = k b + q`
  set k := n / b
  set q := n % b
  have hn : n = k * b + q := by rw [Nat.div_add_mod' n b]
  have hq : (q : ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt n hb).le
  have hsplit : C.iter g n (fun x _ => Real.exp (t * x / b)) 0 s ≤ Real.exp t * B ^ k := by
    rw [hn, iter_add]
    have hst : ∀ x s', C.iter g q (fun x _ => Real.exp (t * x / b)) x s' ≤
        Real.exp t * Real.exp (t * x / b) := by
      intro x s'
      have h := C.iter_exp_le hg q (t / b) (div_nonneg ht0.le hb'.le) x s'
      have e : (fun y (_ : S) => Real.exp (t * y / b)) = (fun y (_ : S) => Real.exp (t / b * y)) := by
        funext y _; ring_nf
      rw [e]
      refine h.trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : t / b * q ≤ t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb']; exact mul_le_mul_of_nonneg_left hq ht0.le
      have e2 : t / b * (x + q) = t / b * q + t * x / b := by ring
      linarith
    refine (C.iter_mono g (k * b) hst 0 s).trans ?_
    rw [C.iter_const_mul g (k * b) (Real.exp t) (fun x _ => Real.exp (t * x / b))]
    exact mul_le_mul_of_nonneg_left (C.blocks_mgf_le hg b hb m hm t ht0.le k s) (Real.exp_pos _).le
  have hkn : (n : ℝ) / b - 1 ≤ k := by
    have : (n : ℝ) = k * b + q := by exact_mod_cast hn
    rw [div_sub_one hb'.ne', div_le_iff₀ hb']; linarith
  have hkn' : (k : ℝ) * b ≤ n := by
    have : (n : ℝ) = k * b + q := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) q]
  refine hmk.trans ?_
  calc Real.exp (-t * θ * n / b) * C.iter g n (fun x _ => Real.exp (t * x / b)) 0 s
      ≤ Real.exp (-t * θ * k) * (Real.exp t * B ^ k) := by
        apply mul_le_mul _ hsplit (C.iter_nonneg g n (fun _ _ => (Real.exp_pos _).le) 0 s)
          (Real.exp_pos _).le
        apply Real.exp_le_exp.2
        rw [div_le_iff₀ hb']
        have := mul_le_mul_of_nonneg_left hkn' (mul_nonneg ht0.le hθ0.le)
        nlinarith
    _ = Real.exp t * ρ ^ k := by
        rw [hρdef, mul_pow, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp t * ρ0 ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ0le k) (Real.exp_pos _).le
    _ ≤ Real.exp t / ρ0 * Real.exp (-κ * n) := by
        have hlog : Real.log ρ0 < 0 := Real.log_neg hρ0pos hρ0lt
        have e1 : ρ0 ^ k = Real.exp (k * Real.log ρ0) := by
          rw [Real.exp_nat_mul, Real.exp_log hρ0pos]
        have e3 : -κ * (n : ℝ) = Real.log ρ0 * (n / b) := by rw [hκdef]; field_simp
        have e2 : Real.exp t / ρ0 * Real.exp (-κ * n) =
            Real.exp t * Real.exp (Real.log ρ0 * (n / b - 1)) := by
          rw [e3, mul_sub, mul_one, Real.exp_sub, Real.exp_log hρ0pos]
          field_simp
        rw [e1, e2]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.2
        nlinarith

/-! ### Common atom and stationary means -/

variable (g)

/-- The state operator `(P^n f)(s)`. -/
def T (n : ℕ) (f : S → ℝ) (s : S) : ℝ := C.iter g n (fun _ s => f s) 0 s

lemma iter_state (n : ℕ) (f : S → ℝ) (a : ℝ) (s : S) :
    C.iter g n (fun _ s => f s) a s = C.T g n f s := by
  unfold T
  have := C.iter_shift g n (fun _ s => f s) a 0 s
  rw [add_zero] at this
  exact this

lemma T_ge_path (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 ≤ γ₀) (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (n : ℕ) (f : S → ℝ)
    (hf : ∀ s, 0 ≤ f s) (s : S) :
    γ₀ ^ n * f ((fun s => C.next s ℓ₀)^[n] s) ≤ C.T g n f s := by
  induction n generalizing s with
  | zero => simp [T]
  | succ n ih =>
    unfold T
    rw [iter_succ]
    simp_rw [iter_state]
    have hnn : ∀ ℓ ∈ (Finset.univ : Finset L), 0 ≤ C.p s ℓ * C.T g n f (C.next s ℓ) := fun ℓ _ =>
      mul_nonneg (C.nonneg s ℓ) (C.iter_nonneg g n (fun _ s => hf s) 0 _)
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ ℓ₀))
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 := ih (C.next s ℓ₀)
    have h2 : 0 ≤ C.T g n f (C.next s ℓ₀) := C.iter_nonneg g n (fun _ s => hf s) 0 _
    calc γ₀ ^ n * γ₀ * f ((fun s => C.next s ℓ₀)^[n] (C.next s ℓ₀))
        = γ₀ * (γ₀ ^ n * f ((fun s => C.next s ℓ₀)^[n] (C.next s ℓ₀))) := by ring
      _ ≤ C.p s ℓ₀ * C.T g n f (C.next s ℓ₀) :=
          mul_le_mul (hγ s) h1 (mul_nonneg (pow_nonneg hγ0 n) (hf _)) (C.nonneg s ℓ₀)

lemma T_const (n : ℕ) (c : ℝ) (s : S) : C.T g n (fun _ => c) s = c := C.iter_const g n c 0 s

lemma T_add_const (n : ℕ) (f : S → ℝ) (c : ℝ) (s : S) :
    C.T g n (fun s => f s + c) s = C.T g n f s + c := by
  unfold T; rw [C.iter_add_fun g n (fun _ s => f s) (fun _ _ => c), iter_const]

lemma T_sub_const (n : ℕ) (f : S → ℝ) (c : ℝ) (s : S) :
    C.T g n (fun s => f s - c) s = C.T g n f s - c := by
  unfold T; rw [C.iter_sub_fun g n (fun _ s => f s) (fun _ _ => c), iter_const]

lemma T_const_sub (n : ℕ) (f : S → ℝ) (c : ℝ) (s : S) :
    C.T g n (fun s => c - f s) s = c - C.T g n f s := by
  unfold T; rw [C.iter_sub_fun g n (fun _ _ => c) (fun _ s => f s), iter_const]

/-- **Contraction** from a common atom. -/
lemma T_osc (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 ≤ γ₀) (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (d : ℕ) (z : S)
    (hz : ∀ s, (fun s => C.next s ℓ₀)^[d] s = z) (f : S → ℝ) (D : ℝ) (m : ℝ)
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ m + D) (s s' : S) :
    C.T g d f s - C.T g d f s' ≤ (1 - γ₀ ^ d) * D := by
  have h1 := C.T_ge_path g ℓ₀ γ₀ hγ0 hγ d (fun s => f s - m) (fun s => by linarith [hm s]) s'
  have h2 := C.T_ge_path g ℓ₀ γ₀ hγ0 hγ d (fun s => m + D - f s) (fun s => by linarith [hM s]) s
  rw [hz, T_sub_const] at h1
  rw [hz] at h2
  have e2 : C.T g d (fun s => m + D - f s) s = m + D - C.T g d f s := C.T_const_sub g d f (m + D) s
  rw [e2] at h2
  nlinarith

lemma mean_add (d n : ℕ) (s : S) : C.mean g (d + n) s = C.mean g d s + C.T g d (C.mean g n) s := by
  unfold mean
  rw [iter_add]
  have : (fun x s' => C.iter g n (fun x _ => x) x s') = (fun x s' => x + C.mean g n s') :=
    funext fun x => funext fun s' => C.iter_id g n x s'
  rw [this, C.iter_add_fun g d (fun x _ => x) (fun _ s' => C.mean g n s')]
  rfl

variable {g}

/-- **Oscillation of the mean.** -/
theorem mean_osc_le [Nonempty S] (hg : UnitReward g) (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 < γ₀)
    (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (d : ℕ) (z : S) (hz : ∀ s, (fun s => C.next s ℓ₀)^[d] s = z)
    (n : ℕ) (s s' : S) : C.mean g n s - C.mean g n s' ≤ d / γ₀ ^ d := by
  have hγd : 0 < γ₀ ^ d := pow_pos hγ0 d
  have hγ1 : γ₀ ≤ 1 := by
    have h := C.row_sum s
    have : C.p s ℓ₀ ≤ ∑ ℓ, C.p s ℓ :=
      Finset.single_le_sum (fun ℓ _ => C.nonneg s ℓ) (Finset.mem_univ ℓ₀)
    linarith [hγ s]
  have hγd1 : γ₀ ^ d ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hD : (d : ℝ) ≤ d / γ₀ ^ d := by
    rw [le_div_iff₀ hγd]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hγd1
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    have h1 := hz s
    have h2 := hz s'
    simp only [Function.iterate_zero, id] at h1 h2
    rw [h1, h2, sub_self]; simp
  induction n using Nat.strong_induction_on generalizing s s' with
  | _ n ih =>
    rcases Nat.lt_or_ge n d with hn | hn
    · have h1 := C.mean_le hg n s
      have h2 := C.mean_nonneg hg n s'
      have : (n : ℝ) ≤ d := by exact_mod_cast hn.le
      linarith
    · obtain ⟨n', rfl⟩ : ∃ n', n = d + n' := ⟨n - d, by omega⟩
      rw [C.mean_add g d n' s, C.mean_add g d n' s']
      have ih' := ih n' (by omega)
      obtain ⟨smin, -, hsmin⟩ := Finset.exists_min_image Finset.univ (C.mean g n')
        Finset.univ_nonempty
      have hosc := C.T_osc g ℓ₀ γ₀ hγ0.le hγ d z hz (C.mean g n') (d / γ₀ ^ d) (C.mean g n' smin)
        (fun t => hsmin t (Finset.mem_univ t)) (fun t => by linarith [ih' t smin]) s s'
      have h1 := C.mean_le hg d s
      have h2 := C.mean_nonneg hg d s'
      have e : (d : ℝ) + (1 - γ₀ ^ d) * (d / γ₀ ^ d) = d / γ₀ ^ d := by field_simp; ring
      linarith

/-- The stationary mean reward. -/
def statMean (g : S → L → ℝ) (ν : S → ℝ) : ℝ := ∑ s, ν s * ∑ ℓ, C.p s ℓ * g s ℓ

/-- Stationarity of `ν`. -/
def Stationary (ν : S → ℝ) : Prop :=
  (∀ s, 0 ≤ ν s) ∧ ∑ s, ν s = 1 ∧ ∀ f : S → ℝ, ∑ s, ν s * ∑ ℓ, C.p s ℓ * f (C.next s ℓ) = ∑ s, ν s * f s

lemma stat_mean_n (ν : S → ℝ) (hν : C.Stationary ν) (n : ℕ) :
    ∑ s, ν s * C.mean g n s = n * C.statMean g ν := by
  induction n with
  | zero => simp [mean]
  | succ n ih =>
    have h1 : ∀ s, C.mean g (n + 1) s =
        (∑ ℓ, C.p s ℓ * g s ℓ) + ∑ ℓ, C.p s ℓ * C.mean g n (C.next s ℓ) := by
      intro s; rw [mean_succ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    simp_rw [h1, mul_add, Finset.sum_add_distrib]
    rw [hν.2.2 (C.mean g n), ih, statMean]; push_cast; ring

/-- **Mean from a stationary law.** -/
theorem mean_le_stationary [Nonempty S] (hg : UnitReward g) (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 < γ₀)
    (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (d : ℕ) (z : S) (hz : ∀ s, (fun s => C.next s ℓ₀)^[d] s = z)
    (ν : S → ℝ) (hν : C.Stationary ν) (n : ℕ) (s : S) :
    C.mean g n s ≤ n * C.statMean g ν + d / γ₀ ^ d := by
  rw [← C.stat_mean_n ν hν n]
  have h := fun s' => C.mean_osc_le hg ℓ₀ γ₀ hγ0 hγ d z hz n s s'
  have : ∑ s', ν s' * (C.mean g n s - C.mean g n s') ≤ ∑ s', ν s' * (d / γ₀ ^ d) :=
    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hν.1 s')
  rw [← Finset.sum_mul, hν.2.1, one_mul] at this
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2.1, one_mul] at this
  linarith

lemma statMean_nonneg (hg : UnitReward g) (ν : S → ℝ) (hν : C.Stationary ν) :
    0 ≤ C.statMean g ν :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hν.1 s)
    (Finset.sum_nonneg fun ℓ _ => mul_nonneg (C.nonneg s ℓ) (hg s ℓ).1)

lemma statMean_le (hg : UnitReward g) (ν : S → ℝ) (hν : C.Stationary ν) : C.statMean g ν ≤ 1 := by
  unfold statMean
  calc ∑ s, ν s * ∑ ℓ, C.p s ℓ * g s ℓ ≤ ∑ s, ν s * 1 := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hν.1 s)
        calc ∑ ℓ, C.p s ℓ * g s ℓ ≤ ∑ ℓ, C.p s ℓ * 1 :=
              Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hg s ℓ).2 (C.nonneg s ℓ)
          _ = 1 := by simp only [mul_one]; exact C.row_sum s
    _ = 1 := by simp [hν.2.1]

lemma statMean_compl (ν : S → ℝ) (hν : C.Stationary ν) :
    C.statMean (fun s ℓ => 1 - g s ℓ) ν = 1 - C.statMean g ν := by
  unfold statMean
  have h : ∀ s, ∑ ℓ, C.p s ℓ * (1 - g s ℓ) = 1 - ∑ ℓ, C.p s ℓ * g s ℓ := by
    intro s; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, C.row_sum]
  simp_rw [h, mul_sub, mul_one, Finset.sum_sub_distrib, hν.2.1]

/-- **Upper tail above the stationary mean.** -/
theorem upper_tail_of_stationary [Nonempty S] (hg : UnitReward g) (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 < γ₀)
    (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (d : ℕ) (z : S) (hz : ∀ s, (fun s => C.next s ℓ₀)^[d] s = z)
    (ν : S → ℝ) (hν : C.Stationary ν) (θ : ℝ) (hθ : C.statMean g ν < θ) :
    ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n : ℕ) (s : S),
      C.iter g n (fun x _ => if θ * n ≤ x then 1 else 0) 0 s ≤ A * Real.exp (-κ * n) := by
  set μ := C.statMean g ν
  set D : ℝ := d / γ₀ ^ d
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) (pow_pos hγ0 d).le
  have hμ0 := C.statMean_nonneg hg ν hν
  have hμ1 := C.statMean_le hg ν hν
  set b : ℕ := ⌈2 * D / (θ - μ)⌉₊ + 1
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbD : 2 * D / (θ - μ) ≤ b := by
    have := Nat.le_ceil (2 * D / (θ - μ)); push_cast [b]; linarith
  have hbD' : D ≤ b * ((θ - μ) / 2) := by
    rw [div_le_iff₀ (by linarith)] at hbD; linarith
  set m := min 1 ((μ + θ) / 2)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm0 : 0 ≤ m := le_min zero_le_one (by linarith)
  have hmθ : m < θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hm : ∀ s, C.mean g b s ≤ m * b := by
    intro s
    rcases le_total 1 ((μ + θ) / 2) with h | h
    · have hme : m = 1 := min_eq_left h
      rw [hme, one_mul]; exact C.mean_le hg b s
    · have hme : m = (μ + θ) / 2 := min_eq_right h
      rw [hme]
      have := C.mean_le_stationary hg ℓ₀ γ₀ hγ0 hγ d z hz ν hν b s
      nlinarith
  exact C.upper_tail hg b hb m hm0 hm1 hm θ hmθ

/-- **Lower tail below the stationary mean.** -/
theorem lower_tail_of_stationary [Nonempty S] (hg : UnitReward g) (ℓ₀ : L) (γ₀ : ℝ) (hγ0 : 0 < γ₀)
    (hγ : ∀ s, γ₀ ≤ C.p s ℓ₀) (d : ℕ) (z : S) (hz : ∀ s, (fun s => C.next s ℓ₀)^[d] s = z)
    (ν : S → ℝ) (hν : C.Stationary ν) (θ : ℝ) (hθ : θ < C.statMean g ν) :
    ∃ A κ : ℝ, 0 ≤ A ∧ 0 < κ ∧ ∀ (n : ℕ) (s : S),
      C.iter g n (fun x _ => if x ≤ θ * n then 1 else 0) 0 s ≤ A * Real.exp (-κ * n) := by
  have hθ' : C.statMean (fun s ℓ => 1 - g s ℓ) ν < 1 - θ := by
    rw [C.statMean_compl ν hν]; linarith
  obtain ⟨A, κ, hA, hκ, h⟩ := C.upper_tail_of_stationary hg.compl ℓ₀ γ₀ hγ0 hγ d z hz ν hν (1 - θ) hθ'
  refine ⟨A, κ, hA, hκ, fun n s => ?_⟩
  rw [C.iter_complement g n _ 0 0 s]
  refine le_trans (le_of_eq ?_) (h n s)
  congr 1
  funext x _
  simp only [zero_add]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

end LChain

end

end E5.Carry.Markov
