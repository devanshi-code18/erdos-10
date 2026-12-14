import ErdosE0.Distort

/-!
# Relative entropy of the distorted law: chain rule and the two-outcome inequality

`ent n = ∑_ω ν(ω) log(ν(ω)|Ω n|) = D(ν‖U)`.

* `ent_succ`: `ent (n+1) = ent n + E_ν[∑_v κ/|S| log κ]` (chain rule).
* `blockEnt_le`: `∑_v κ/|S| log κ ≤ log c` when `0 ≤ κ ≤ c`.
* `two_outcome`: `U(G) ≥ ν(G) exp(−(D(ν‖U) + 1)/ν(G))`.
-/

namespace Erdos10.E0.Distort

open Finset

variable {V : Type*} [DecidableEq V] {S : ℕ → Finset V} {κ : (j : ℕ) → (Fin j → V) → V → ℝ}

variable (S κ) in
/-- `D(ν ‖ U)`. -/
noncomputable def ent (n : ℕ) : ℝ := ∑ ω ∈ Ω S n, nu S κ n ω * Real.log (nu S κ n ω * (Ω S n).card)

theorem Ω_zero : Ω S 0 = {(Fin.elim0 : Fin 0 → V)} := by
  ext ω; simp only [Finset.mem_singleton]; constructor
  · intro _; exact Subsingleton.elim _ _
  · intro _; rw [mem_Ω]; exact fun i => Fin.elim0 i

theorem ent_zero : ent S κ 0 = 0 := by
  unfold ent
  rw [Ω_zero]
  simp [nu]

variable (S κ) in
/-- Per-history entropy of block `j`. -/
noncomputable def blockEnt (j : ℕ) (h : Fin j → V) : ℝ :=
  ∑ v ∈ S j, κ j h v / (S j).card * Real.log (κ j h v)

/-- **Chain rule**. -/
theorem ent_succ (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (n : ℕ) :
    ent S κ (n + 1) = ent S κ n + Enu S κ n (blockEnt S κ n) := by
  unfold ent Enu blockEnt
  rw [sum_Ω_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hSpos : (0 : ℝ) < (S n).card := Nat.cast_pos.2 (hS n).card_pos
  have hΩpos : (0 : ℝ) < (Ω S n).card := Nat.cast_pos.2 (card_Ω_pos S hS n)
  have hν := nu_nonneg hκ n ω hω
  have hcard : ((Ω S (n + 1)).card : ℝ) = (Ω S n).card * (S n).card := by
    rw [card_Ω_succ]; push_cast; ring
  have e1 : ∀ v ∈ S n, nu S κ (n + 1) (Fin.snoc ω v) *
      Real.log (nu S κ (n + 1) (Fin.snoc ω v) * (Ω S (n + 1)).card) =
      nu S κ n ω * (κ n ω v / (S n).card) * Real.log (nu S κ n ω * (Ω S n).card) +
        nu S κ n ω * (κ n ω v / (S n).card * Real.log (κ n ω v)) := by
    intro v hv
    have hk := hκ.nonneg n ω hω v hv
    rw [nu_snoc, hcard]
    have e2 : nu S κ n ω * (κ n ω v / (S n).card) * ((Ω S n).card * (S n).card) =
        nu S κ n ω * (Ω S n).card * κ n ω v := by field_simp
    rw [e2]
    rcases hν.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rcases hk.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    rw [Real.log_mul (by positivity) h1.ne']
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hsum : ∑ v ∈ S n, κ n ω v / (S n).card = 1 := by
    rw [← Finset.sum_div, hκ.avg n ω hω, div_self hSpos.ne']
  rw [hsum, mul_one]

theorem ent_eq_sum (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (n : ℕ) :
    ent S κ n = ∑ j ∈ Finset.range n, Enu S κ j (blockEnt S κ j) := by
  induction n with
  | zero => simp [ent_zero]
  | succ n ih => rw [ent_succ hκ hS, ih, Finset.sum_range_succ]

/-- Block entropy is at most `log` of the kernel's maximum. -/
theorem blockEnt_le (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (j : ℕ) (h : Fin j → V)
    (hh : h ∈ Ω S j) (c : ℝ) (hc : ∀ v ∈ S j, κ j h v ≤ c) : blockEnt S κ j h ≤ Real.log c := by
  unfold blockEnt
  have hSpos : (0 : ℝ) < (S j).card := Nat.cast_pos.2 (hS j).card_pos
  calc ∑ v ∈ S j, κ j h v / (S j).card * Real.log (κ j h v)
      ≤ ∑ v ∈ S j, κ j h v / (S j).card * Real.log c := by
        apply Finset.sum_le_sum
        intro v hv
        have hk := hκ.nonneg j h hh v hv
        rcases hk.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (hc v hv)) (by positivity)
    _ = Real.log c := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hκ.avg j h hh, div_self hSpos.ne', one_mul]

/-- Weighted Jensen for `log`, elementary form: `∑ w_i log x_i ≤ (∑ w_i) log(∑ w_i x_i / ∑ w_i)`. -/
theorem sum_mul_log_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hx : ∀ i ∈ s, 0 < x i) (hs : s.Nonempty) :
    ∑ i ∈ s, w i * Real.log (x i) ≤ (∑ i ∈ s, w i) * Real.log ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) := by
  set W := ∑ i ∈ s, w i
  set A := (∑ i ∈ s, w i * x i) / W
  have hW : 0 < W := Finset.sum_pos hw hs
  have hA : 0 < A := div_pos (Finset.sum_pos (fun i hi => mul_pos (hw i hi) (hx i hi)) hs) hW
  have key : ∀ i ∈ s, w i * (Real.log (x i) - Real.log A) ≤ w i * (x i / A - 1) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi).le
    rw [← Real.log_div (hx i hi).ne' hA.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hx i hi) hA)
  have h1 := Finset.sum_le_sum key
  have h2 : ∑ i ∈ s, w i * (x i / A - 1) = 0 := by
    have hsx : 0 < ∑ i ∈ s, w i * x i := Finset.sum_pos (fun i hi => mul_pos (hw i hi) (hx i hi)) hs
    rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ s, w i * (x i / A - 1) = (w i * x i) / A - w i),
      Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [show (∑ i ∈ s, w i * x i) / A = W by simp only [A]; field_simp]
    ring
  rw [h2] at h1
  have h3 : ∑ i ∈ s, w i * (Real.log (x i) - Real.log A) = ∑ i ∈ s, w i * Real.log (x i) - W * Real.log A := by
    rw [Finset.sum_congr rfl (fun i _ => mul_sub (w i) _ _), Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

/-- **Two-outcome inequality**: `U(G) ≥ ν(G) exp(−(D + 1)/ν(G))`. -/
theorem two_outcome (hκ : IsKernel S κ) (hS : ∀ j, (S j).Nonempty) (n : ℕ)
    (G : (Fin n → V) → Prop) [DecidablePred G]
    (hνG : 0 < Enu S κ n (fun ω => if G ω then 1 else 0)) :
    Enu S κ n (fun ω => if G ω then 1 else 0) *
        Real.exp (-(ent S κ n + 1) / Enu S κ n (fun ω => if G ω then 1 else 0)) ≤
      ((Ω S n).filter G).card / (Ω S n).card := by
  classical
  set νG := Enu S κ n (fun ω => if G ω then 1 else 0)
  set N : ℝ := ((Ω S n).card : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (card_Ω_pos S hS n)
  set ν := nu S κ n
  have hν0 : ∀ ω ∈ Ω S n, 0 ≤ ν ω := nu_nonneg hκ n
  -- the positive part of G
  set Gp := (Ω S n).filter (fun ω => G ω ∧ 0 < ν ω)
  have hνG_eq : νG = ∑ ω ∈ Gp, ν ω := by
    simp only [νG, Enu, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not ((Ω S n).filter G) (fun ω => 0 < ν ω)]
    rw [Finset.sum_eq_zero (s := ((Ω S n).filter G).filter (fun ω => ¬ 0 < ν ω)) (fun ω hω => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
      exact le_antisymm (not_lt.1 h2) (hν0 ω (Finset.mem_filter.1 h1).1)), add_zero]
    rw [Finset.filter_filter]
  have hGpne : Gp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hνG_eq, h, Finset.sum_empty] at hνG
    exact lt_irrefl _ hνG
  -- Jensen on Gp with weights ν and points (1/N)/ν
  have hJ := sum_mul_log_le Gp ν (fun ω => 1 / N / ν ω) (fun ω hω => (Finset.mem_filter.1 hω).2.2)
    (fun ω hω => div_pos (by positivity) (Finset.mem_filter.1 hω).2.2) hGpne
  rw [← hνG_eq] at hJ
  have hsumGp : ∑ ω ∈ Gp, ν ω * (1 / N / ν ω) = Gp.card / N := by
    rw [Finset.sum_congr rfl (fun ω hω => by
      have := (Finset.mem_filter.1 hω).2.2; field_simp : ∀ ω ∈ Gp, ν ω * (1 / N / ν ω) = 1 / N)]
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsumGp] at hJ
  -- entropy split: ∑_{Gp} ν log(ν N) ≤ ent + 1
  have hsplit : ∑ ω ∈ Gp, ν ω * Real.log (ν ω * N) ≤ ent S κ n + 1 := by
    unfold ent
    rw [← Finset.sum_filter_add_sum_filter_not (Ω S n) (fun ω => G ω ∧ 0 < ν ω)]
    have hrest : ∀ ω ∈ (Ω S n).filter (fun ω => ¬ (G ω ∧ 0 < ν ω)),
        -(ν ω * Real.log (ν ω * N)) ≤ 1 / N - ν ω := by
      intro ω hω
      have h0 := hν0 ω (Finset.mem_filter.1 hω).1
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp; positivity
      · have := Real.log_le_sub_one_of_pos (show 0 < 1 / (ν ω * N) by positivity)
        rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub] at this
        have h2 := mul_le_mul_of_nonneg_left this h.le
        have e : ν ω * (1 / (ν ω * N) - 1) = 1 / N - ν ω := by field_simp
        linarith
    have hsum1 : ∑ ω ∈ (Ω S n).filter (fun ω => ¬ (G ω ∧ 0 < ν ω)), (1 / N - ν ω) ≤ 1 := by
      have : ∑ ω ∈ (Ω S n).filter (fun ω => ¬ (G ω ∧ 0 < ν ω)), (1 / N - ν ω) ≤
          ∑ ω ∈ (Ω S n).filter (fun ω => ¬ (G ω ∧ 0 < ν ω)), (1 / N) :=
        Finset.sum_le_sum fun ω hω => by linarith [hν0 ω (Finset.mem_filter.1 hω).1]
      refine this.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hN, show N = ((Ω S n).card : ℝ) from rfl]
      exact_mod_cast Finset.card_filter_le _ _
    have := Finset.sum_le_sum hrest
    rw [Finset.sum_neg_distrib] at this
    change ∑ ω ∈ Gp, ν ω * Real.log (ν ω * N) ≤ ∑ ω ∈ Gp, ν ω * Real.log (ν ω * N) +
      ∑ ω ∈ (Ω S n).filter (fun ω => ¬ (G ω ∧ 0 < ν ω)), ν ω * Real.log (ν ω * N) + 1
    linarith
  have hlog : ∀ ω ∈ Gp, ν ω * Real.log (1 / N / ν ω) = -(ν ω * Real.log (ν ω * N)) := by
    intro ω hω
    have h : 0 < ν ω := (Finset.mem_filter.1 (show ω ∈ (Ω S n).filter (fun ω => G ω ∧ 0 < ν ω) from hω)).2.2
    rw [show 1 / N / ν ω = (ν ω * N)⁻¹ by field_simp, Real.log_inv]; ring
  rw [Finset.sum_congr rfl hlog, Finset.sum_neg_distrib] at hJ
  -- conclude
  have hGpc : (Gp.card : ℝ) ≤ ((Ω S n).filter G).card := by
    have hsub : Gp ⊆ (Ω S n).filter G := by
      intro ω hω
      have h := Finset.mem_filter.1 (show ω ∈ (Ω S n).filter (fun ω => G ω ∧ 0 < ν ω) from hω)
      exact Finset.mem_filter.2 ⟨h.1, h.2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  have hGcpos : (0 : ℝ) < Gp.card := by exact_mod_cast hGpne.card_pos
  have hstep : -(ent S κ n + 1) / νG ≤ Real.log (Gp.card / N / νG) := by
    rw [div_le_iff₀ hνG]
    linarith
  have hexp := Real.exp_le_exp.2 hstep
  rw [Real.exp_log (by positivity)] at hexp
  calc νG * Real.exp (-(ent S κ n + 1) / νG) ≤ νG * (Gp.card / N / νG) :=
        mul_le_mul_of_nonneg_left hexp hνG.le
    _ = Gp.card / N := by field_simp
    _ ≤ ((Ω S n).filter G).card / N := div_le_div_of_nonneg_right hGpc hN.le

end Erdos10.E0.Distort
