import E3.Inputs
import ErdosE0.Discharge

/-!
# Bound (5) from cluster E0

`bound5_of_E0`: E3's `Bound5 K C₀` holds for an even `K` and some `C₀ > 0`, modulo the named inputs
of cluster E0: `BGK` (Bourgain–Glibichuk–Konyagin), `BourgainChangTwoPrime` (Bourgain–Chang,
two-prime balanced case), `PolyBSG` (polynomial Balog–Szemerédi–Gowers) and `BrunTitchmarsh`
(Montgomery–Vaughan). Mertens' theorem is proved inside E0 and is not a hypothesis.

The bridge: E0 proves the bound for integer `Z`, with `d(p) = orderOf (2 : ZMod p)` (E3's `ord2`
is the same definition) and the event written with `Nat.ModEq`; for real `Z ≥ 3` apply it at
`⌊Z⌋₊` and use `(log 3Z)^{-(C₀+1)} ≤ (log 3⌊Z⌋)^{-C₀}`.
-/

namespace E3

theorem ord2_eq_ordTwo : ord2 = Erdos10.E0.ordTwo := rfl

theorem lcmOrd_eq (P : Finset ℕ) : lcmOrd P = P.lcm Erdos10.E0.ordTwo := rfl

theorem completeAvoid_eq_E0 (K : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :
    completeAvoid K (lcmOrd P) P r =
      (Finset.univ.filter (fun a : Fin K → Fin (P.lcm Erdos10.E0.ordTwo) =>
        ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p]))).card := by
  unfold completeAvoid
  rw [lcmOrd_eq]
  congr 1

/-- **Bound (5)** (paper v22 `eq:cong-survival`) in E3's form, from cluster E0. -/
theorem bound5_of_E0 (hBGK : Erdos10.E0.BGK) (hBC : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) :
    ∃ K : ℕ, ∃ C₀ : ℝ, Even K ∧ 0 < C₀ ∧ Bound5 K C₀ := by
  obtain ⟨K, hKe, -, C0, hC0, h5⟩ := Erdos10.E0.uniform_avoidance_survival' hBGK hBC hBSG hBT
  refine ⟨K, C0 + 1, hKe, by linarith, ?_⟩
  intro Z hZ P r hP
  set Zn := ⌊Z⌋₊
  have hZn : 3 ≤ Zn := Nat.le_floor (by exact_mod_cast hZ)
  have hP' : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ Erdos10.E0.ordTwo p ≤ Zn :=
    fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, Nat.le_floor (hP p hp).2.2⟩
  have h := h5 Zn hZn P r hP'
  have hLpos : 0 < P.lcm Erdos10.E0.ordTwo := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨p, hp, h0⟩
    exact (Erdos10.E0.Avoid.ordTwo_pos (hP p hp).1 (hP p hp).2.1).ne' h0
  have hLK : (0 : ℝ) < ((P.lcm Erdos10.E0.ordTwo : ℕ) : ℝ) ^ K := by positivity
  rw [completeAvoid_eq_E0, lcmOrd_eq]
  rw [le_div_iff₀ hLK] at h
  -- compare the two powers of the logarithm
  have hZnR : (3 : ℝ) ≤ Zn := by exact_mod_cast hZn
  have hZnZ : (Zn : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hl9 : 1 < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  have hlZn : Real.log 9 ≤ Real.log (3 * Zn) := Real.log_le_log (by norm_num) (by linarith)
  have hlZ : Real.log (3 * Zn) ≤ Real.log (3 * Z) := Real.log_le_log (by linarith) (by linarith)
  have hpow : Real.log (3 * Z) ^ (-(C0 + 1)) ≤ Real.log (3 * (Zn : ℝ)) ^ (-C0) := by
    calc Real.log (3 * Z) ^ (-(C0 + 1)) ≤ Real.log (3 * Z) ^ (-C0) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ Real.log (3 * (Zn : ℝ)) ^ (-C0) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hlZ (by linarith)
  calc Real.log (3 * Z) ^ (-(C0 + 1)) * ((P.lcm Erdos10.E0.ordTwo : ℕ) : ℝ) ^ K
      ≤ Real.log (3 * (Zn : ℝ)) ^ (-C0) * ((P.lcm Erdos10.E0.ordTwo : ℕ) : ℝ) ^ K :=
        mul_le_mul_of_nonneg_right hpow hLK.le
    _ ≤ _ := h

end E3
