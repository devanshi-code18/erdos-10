import E7.LS85
import E7.CollisionCons
import E7.FL2Local

/-!
# E7 / Lemma 8.5 (iii), part 1: models over arbitrary sets of moduli

`LamSet T m = 2·1_{m odd} Σ_{q∈T} μ(q)c_q(m)/φ(q)`; `RS T n = Σ_a LamSet T (n − s(a))`.
`RS_sq_le`: for `T` a set of odd `q ≤ Q`,
`Σ_{M<n≤M+N} RS(n)² ≤ (N + 2Q²) · 2 Σ_{q∈T} (μ(q)/φ(q))² · q · coll(q)` (dual large sieve + Parseval).
-/

open Finset BigOperators E7.Char

namespace E7.LS

noncomputable def LamSet (T : Finset ℕ) (m : ℕ) : ℝ :=
  if Odd m then 2 * ∑ q ∈ T, (ArithmeticFunction.moebius q : ℝ) * cq q m / Nat.totient q else 0

lemma LamSet_sdiff (T T' : Finset ℕ) (h : T' ⊆ T) (m : ℕ) :
    LamSet T m - LamSet T' m = LamSet (T \ T') m := by
  unfold LamSet
  split_ifs
  · rw [← mul_sub, ← sum_sdiff h]; ring
  · ring

/-- the frequency set over `T` -/
def RsetT (T : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  T.sigma (fun q => ((range q).filter (fun b => Nat.Coprime b q)) ×ˢ range 2) |>.map
    ⟨fun x => (x.1, x.2.1, x.2.2), fun x y h => by
      obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl⟩

lemma sum_RsetT (T : Finset ℕ) (f : ℕ × ℕ × ℕ → ℂ) :
    ∑ r ∈ RsetT T, f r = ∑ q ∈ T, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), ∑ s ∈ range 2, f (q, b, s) := by
  unfold RsetT
  rw [sum_map, sum_sigma]
  apply sum_congr rfl; intro q _; rw [sum_product]; rfl

lemma RsetT_sub (Q : ℕ) (T : Finset ℕ) (hT : T ⊆ (Icc 1 Q).filter Odd) : RsetT T ⊆ Rset Q := by
  intro r hr
  unfold RsetT at hr
  rw [mem_map] at hr
  obtain ⟨⟨q, b, s⟩, hx, rfl⟩ := hr
  rw [mem_sigma, mem_product, mem_filter, mem_range, mem_range] at hx
  have hq := hT hx.1
  obtain ⟨hqT, ⟨hbq, hcop⟩, hs⟩ := hx
  simp only [Rset, mem_filter, mem_product, mem_Icc, mem_range, Function.Embedding.coeFn_mk] at hq ⊢
  exact ⟨⟨⟨hq.1, hq.2⟩, lt_of_lt_of_le hbq hq.1.2, hs⟩, hbq, hcop⟩

/-- `LamSet T m = Re Σ_r y_r e(mα_r)` for `T` a set of odd numbers -/
lemma LamSet_eq_re (T : Finset ℕ) (m : ℕ) :
    LamSet T m = (∑ r ∈ RsetT T, yv r * ee (m * alpha r)).re := by
  rw [sum_RsetT, Complex.re_sum]
  unfold LamSet
  have hinner : ∀ q b : ℕ, (∑ s ∈ range 2, yv (q, b, s) * ee (m * alpha (q, b, s))).re =
      (ArithmeticFunction.moebius q : ℝ) / Nat.totient q * Real.cos (2 * Real.pi * b * m / q) * (1 - (-1) ^ m) := by
    intro q b
    simp only [sum_range_succ, sum_range_zero, zero_add, yv, alpha]
    simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, if_neg one_ne_zero, ↓reduceIte]
    have e1 : ee (m * ((b : ℝ) / q + 1 / 2)) = ee (m * ((b : ℝ) / q)) * (-1) ^ m := by
      rw [mul_add, ee_add, ee_half]
    rw [e1]
    have hre : (ee (m * ((b : ℝ) / q))).re = Real.cos (2 * Real.pi * b * m / q) := by
      rw [re_ee]; congr 1; ring
    have hpow : ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_neg,
      zero_mul, sub_zero, hre]
    ring
  simp only [Complex.re_sum, hinner]
  split_ifs with hm
  · rw [hm.neg_one_pow, mul_sum]
    apply sum_congr rfl; intro q _
    unfold cq
    rw [mul_sum, sum_div, mul_sum]
    apply sum_congr rfl; intro b _
    ring
  · rw [(Nat.not_odd_iff_even.mp hm).neg_one_pow, sub_self]; simp only [mul_zero, sum_const_zero]

/-- the shift sum `G(q,b) = Σ_a e(−b s(a)/q)` -/
noncomputable def Gs (k L q b : ℕ) : ℂ :=
  ∑ a : Fin k → Fin L, ee (-((Erdos10.E1.fixedShift k L a : ℕ) * ((b : ℝ) / q)))

/-- `RS T n = Σ_a LamSet T (n − s(a))` -/
noncomputable def RS (k L : ℕ) (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ a : Fin k → Fin L, LamSet T (n - Erdos10.E1.fixedShift k L a)

lemma ee_shift_half (k L : ℕ) (a : Fin k → Fin L) (s : ℕ) (hs : s < 2) :
    ee (-((Erdos10.E1.fixedShift k L a : ℕ) * ((s : ℝ) / 2))) = 1 := by
  obtain ⟨c, hc⟩ := E7.FL2.fixedShift_even k L a
  interval_cases s
  · simp [ee_zero]
  · rw [hc]; push_cast
    have : -(((c : ℝ) + c) * (1 / 2)) = ((-(c : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [this, ee_int]

/-- `RS T n = Re Σ_r y_r G_r e(nα_r)` when every shift is `≤ n` -/
lemma RS_eq_re (k L : ℕ) (T : Finset ℕ) (n : ℕ) (hn : ∀ a, Erdos10.E1.fixedShift k L a ≤ n) :
    RS k L T n = (∑ r ∈ RsetT T, (yv r * Gs k L r.1 r.2.1) * ee (n * alpha r)).re := by
  unfold RS
  simp_rw [LamSet_eq_re]
  rw [← Complex.re_sum, sum_comm]
  congr 1
  apply sum_congr rfl; intro r hr
  unfold Gs
  rw [mul_sum, sum_mul]
  apply sum_congr rfl; intro a _
  have hcast : ((n - Erdos10.E1.fixedShift k L a : ℕ) : ℝ) = n - Erdos10.E1.fixedShift k L a := by
    rw [Nat.cast_sub (hn a)]
  rw [hcast]
  have hs : r.2.2 < 2 := by
    unfold RsetT at hr; rw [mem_map] at hr; obtain ⟨⟨q, b, s⟩, hx, rfl⟩ := hr
    rw [mem_sigma, mem_product, mem_range] at hx; exact hx.2.2
  have e : ee (((n : ℝ) - (Erdos10.E1.fixedShift k L a : ℕ)) * alpha r) =
      ee (-((Erdos10.E1.fixedShift k L a : ℕ) * ((r.2.1 : ℝ) / r.1))) * ee (n * alpha r) := by
    rw [← ee_add]
    have h2 := ee_shift_half k L a r.2.2 hs
    rw [show ((n : ℝ) - (Erdos10.E1.fixedShift k L a : ℕ)) * alpha r =
        (-((Erdos10.E1.fixedShift k L a : ℕ) * ((r.2.1 : ℝ) / r.1)) + n * alpha r) +
          (-((Erdos10.E1.fixedShift k L a : ℕ) * ((r.2.2 : ℝ) / 2))) by unfold alpha; ring, ee_add, h2, mul_one]
  rw [e]; ring

end E7.LS
