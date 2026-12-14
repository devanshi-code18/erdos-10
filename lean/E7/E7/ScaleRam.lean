import E7.ScaleInterface

/-!
# E7 / Theorem 8.6, piece P3: the Ramanujan identity `Λ_z = (2/V)·1[odd, unit mod P_z]`

`lamSet_divisors_eq_Lz`: for `P = P_z = ∏_{3≤p≤z} p`, the model sum over the divisors of `P`,
`2·1_{m odd} Σ_{q ∣ P} μ(q)c_q(m)/φ(q)` (`E7.LS.LamSet`), equals `E7.FL2.Lz z m = (2/V)·1_{m odd, (m,P)=1}`;
hence `RS k L P.divisors = Rz k z L` (`RS_divisors_eq_Rz`). Route: `Σ_{b<n} cos(2πbm/n) = n·[n ∣ m]`, the
fibres `n/(b,n) = d` give `Σ_{d∣n} c_d(m)`, Möbius inversion gives `c_q(m) = Σ_{d∣q} μ(q/d)·d·[d∣m]`, so
`q ↦ μ(q)c_q(m)/φ(q)` is multiplicative and the sum over `q ∣ P` is `∏_{p∣P}(1 + μ(p)c_p(m)/φ(p))`.
-/

open Finset BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace E7.Scale

open E7.Char

/-- `Σ_{b<n} cos(2πbm/n) = n·[n ∣ m]` -/
lemma sum_cos_range (n m : ℕ) (hn : 0 < n) :
    ∑ b ∈ range n, Real.cos (2 * Real.pi * b * m / n) = if n ∣ m then (n : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_ee_int n hn (m : ℤ))
  rw [Complex.re_sum] at h
  have e : ∀ b ∈ range n, (ee ((b : ℝ) * ((m : ℤ) : ℝ) / n)).re = Real.cos (2 * Real.pi * b * m / n) := by
    intro b _; rw [E7.LS.re_ee]; congr 1; push_cast; ring
  rw [sum_congr rfl e] at h
  rw [h]
  by_cases hd : n ∣ m
  · have : (n : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hd
    simp [hd, this]
  · have : ¬ (n : ℤ) ∣ (m : ℤ) := fun h' => hd (Int.natCast_dvd_natCast.mp h')
    simp [hd, this]

lemma gcd_of_div_eq {b d g : ℕ} (hd0 : 0 < d) (h : d * g / Nat.gcd b (d * g) = d) :
    Nat.gcd b (d * g) = g := by
  have h2 : Nat.gcd b (d * g) ∣ d * g := Nat.gcd_dvd_right b (d * g)
  have h3 : d * g / Nat.gcd b (d * g) * Nat.gcd b (d * g) = d * g := Nat.div_mul_cancel h2
  rw [h] at h3
  exact Nat.eq_of_mul_eq_mul_left hd0 h3

/-- fibres of `b ↦ n/(b,n)`: `Σ_{b<n} cos(2πbm/n) = Σ_{d ∣ n} c_d(m)` -/
lemma sum_cq_divisors (n m : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, E7.LS.cq d m = ∑ b ∈ range n, Real.cos (2 * Real.pi * b * m / n) := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => n / Nat.gcd b n) (t := n.divisors)
    (fun b _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b n), hn.ne'⟩)]
  refine sum_congr rfl (fun d hd => ?_)
  obtain ⟨hdn, -⟩ := Nat.mem_divisors.mp hd
  obtain ⟨g, hg⟩ := hdn
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h; simp at hg; omega
    · exact h
  subst hg
  unfold E7.LS.cq
  refine Finset.sum_nbij' (fun b => b / g) (fun b' => b' * g) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    obtain ⟨hbn, hbd⟩ := hb
    have hgcd := gcd_of_div_eq hd0 hbd
    have hgb : g ∣ b := hgcd ▸ Nat.gcd_dvd_left b (d * g)
    obtain ⟨b', rfl⟩ := hgb
    rw [show g * b' / g = b' from Nat.mul_div_cancel_left b' hg0]
    refine ⟨?_, ?_⟩
    · nlinarith
    · rw [show d * g = g * d by ring, Nat.gcd_mul_left] at hgcd
      have h1 : Nat.gcd b' d = 1 := by
        have hpos := Nat.gcd_pos_of_pos_right b' hd0
        nlinarith
      exact h1
  · intro b' hb'
    simp only [mem_filter, mem_range] at hb' ⊢
    obtain ⟨hb'd, hcop⟩ := hb'
    refine ⟨by nlinarith, ?_⟩
    rw [show b' * g = g * b' by ring, show d * g = g * d by ring, Nat.gcd_mul_left, hcop, mul_one]
    exact Nat.mul_div_cancel_left d hg0
  · intro b hb
    simp only [mem_coe, mem_filter, mem_range] at hb
    obtain ⟨hbn, hbd⟩ := hb
    have hgcd := gcd_of_div_eq hd0 hbd
    have hgb : g ∣ b := hgcd ▸ Nat.gcd_dvd_left b (d * g)
    exact Nat.div_mul_cancel hgb
  · intro b' _
    exact Nat.mul_div_cancel b' hg0
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    obtain ⟨hbn, hbd⟩ := hb
    have hgcd := gcd_of_div_eq hd0 hbd
    have hgb : g ∣ b := hgcd ▸ Nat.gcd_dvd_left b (d * g)
    obtain ⟨b', rfl⟩ := hgb
    rw [show g * b' / g = b' from Nat.mul_div_cancel_left b' hg0]
    congr 1
    push_cast
    field_simp

/-! ## Möbius inversion and multiplicativity -/

/-- `E_m(n) = n·[n ∣ m]` as an arithmetic function -/
noncomputable def Em (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∣ m then (n : ℝ) else 0, by simp⟩

lemma Em_apply (m n : ℕ) : Em m n = if n ∣ m then (n : ℝ) else 0 := rfl

lemma Em_mult (m : ℕ) : (Em m).IsMultiplicative := by
  refine ⟨by simp [Em_apply], fun {a b} hab => ?_⟩
  simp only [Em_apply]
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m
  · rw [if_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb), if_pos ha, if_pos hb]; push_cast; ring
  · rw [if_neg (fun h => hb (dvd_trans (dvd_mul_left b a) h)), if_neg hb]; ring
  · rw [if_neg (fun h => ha (dvd_trans (dvd_mul_right a b) h)), if_neg ha]; ring
  · rw [if_neg (fun h => ha (dvd_trans (dvd_mul_right a b) h)), if_neg ha]; ring

/-- `c_q(m) = Σ_{d∣q} μ(q/d)·d·[d∣m]` (Möbius inversion) -/
lemma cq_eq (m q : ℕ) (hq : 0 < q) : E7.LS.cq q m = ((μ : ArithmeticFunction ℝ) * Em m) q := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun d => E7.LS.cq d m)
    (g := fun n => if n ∣ m then (n : ℝ) else 0)).1
    (fun n hn => by rw [sum_cq_divisors n m hn, sum_cos_range n m hn]) q hq
  rw [← h, ArithmeticFunction.mul_apply]
  refine sum_congr rfl (fun x _ => ?_)
  simp [Em_apply, intCoe_apply]

/-- `n ↦ φ(n)⁻¹` -/
noncomputable def invPhi : ArithmeticFunction ℝ := ⟨fun n => ((Nat.totient n : ℝ))⁻¹, by simp⟩

lemma invPhi_mult : invPhi.IsMultiplicative := by
  refine ⟨by simp [invPhi], fun {a b} hab => ?_⟩
  show ((Nat.totient (a * b) : ℝ))⁻¹ = ((Nat.totient a : ℝ))⁻¹ * ((Nat.totient b : ℝ))⁻¹
  rw [Nat.totient_mul hab]; push_cast; rw [mul_inv]

/-- `q ↦ μ(q)c_q(m)/φ(q)` -/
noncomputable def Fm (m : ℕ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pmul (((μ : ArithmeticFunction ℝ) * Em m).pmul invPhi)

lemma Fm_mult (m : ℕ) : (Fm m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul ((isMultiplicative_moebius.intCast.mul (Em_mult m)).pmul invPhi_mult)

lemma Fm_apply (m q : ℕ) (hq : 0 < q) :
    Fm m q = (μ q : ℝ) * E7.LS.cq q m / Nat.totient q := by
  simp only [Fm, pmul_apply, intCoe_apply, cq_eq m q hq, invPhi]
  show (μ q : ℝ) * (((μ : ArithmeticFunction ℝ) * Em m) q * ((Nat.totient q : ℝ))⁻¹) = _
  ring

lemma Fm_prime (m p : ℕ) (hp : p.Prime) :
    1 + Fm m p = if p ∣ m then 0 else (p : ℝ) / (p - 1) := by
  rw [Fm_apply m p hp.pos, cq_eq m p hp.pos, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => ((μ : ArithmeticFunction ℝ) i) * Em m j), hp.divisors,
    sum_pair (Ne.symm hp.one_lt.ne'), Nat.div_one, Nat.div_self hp.pos, moebius_apply_prime hp,
    Nat.totient_prime hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  simp only [intCoe_apply, moebius_apply_one, moebius_apply_prime hp, Em_apply, one_dvd]
  push_cast [Nat.cast_sub hp.one_lt.le]
  split_ifs with h
  · field_simp; ring
  · field_simp; ring

/-! ## The identity -/

open Erdos10.Variance in
lemma squarefree_PPz (z : ℕ) : Squarefree (PP (E7.FL2.Qz z)) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (E7.FL2.Qz_spec z q hq).1.squarefree)
  intro q hq q' hq' hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (E7.FL2.Qz_spec z q hq).1 (E7.FL2.Qz_spec z q' hq').1).2 hne)

open Erdos10.Variance in
lemma isUnit_PPz_iff (z m : ℕ) :
    IsUnit ((m : ZMod (PP (E7.FL2.Qz z)))) ↔ ∀ p ∈ E7.FL2.Qz z, ¬ p ∣ m := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_prod_right_iff]
  refine forall₂_congr (fun p hp => ?_)
  rw [Nat.coprime_comm, (E7.FL2.Qz_spec z p hp).1.coprime_iff_not_dvd]

open Erdos10.Variance in
/-- **Ramanujan identity**: `Σ_{q ∣ P_z} μ(q)c_q(m)/φ(q) = V⁻¹·1[(m, P_z) = 1]` -/
theorem sum_divisors_PPz (z m : ℕ) :
    ∑ q ∈ (PP (E7.FL2.Qz z)).divisors, (μ q : ℝ) * E7.LS.cq q m / Nat.totient q =
      if IsUnit ((m : ZMod (PP (E7.FL2.Qz z)))) then 1 / VV (E7.FL2.Qz z) else 0 := by
  have e1 : ∑ q ∈ (PP (E7.FL2.Qz z)).divisors, (μ q : ℝ) * E7.LS.cq q m / Nat.totient q =
      ∑ q ∈ (PP (E7.FL2.Qz z)).divisors, Fm m q :=
    sum_congr rfl (fun q hq => (Fm_apply m q (Nat.pos_of_mem_divisors hq)).symm)
  rw [e1, ← (Fm_mult m).prodPrimeFactors_one_add_of_squarefree (squarefree_PPz z),
    Nat.primeFactors_prod (fun p hp => (E7.FL2.Qz_spec z p hp).1)]
  rw [prod_congr rfl (fun p hp => Fm_prime m p (E7.FL2.Qz_spec z p hp).1)]
  by_cases hu : IsUnit ((m : ZMod (PP (E7.FL2.Qz z))))
  · rw [if_pos hu]
    have hnd := (isUnit_PPz_iff z m).1 hu
    rw [prod_congr rfl (fun p hp => if_neg (hnd p hp)), VV, one_div, ← prod_inv_distrib]
    refine prod_congr rfl (fun p hp => ?_)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (E7.FL2.Qz_spec z p hp).1.one_lt
    field_simp
  · rw [if_neg hu]
    have : ¬ ∀ p ∈ E7.FL2.Qz z, ¬ p ∣ m := fun h => hu ((isUnit_PPz_iff z m).2 h)
    push_neg at this
    obtain ⟨p, hp, hpm⟩ := this
    exact prod_eq_zero hp (if_pos hpm)

/-- `Λ_z` in Ramanujan form equals `E7.FL2.Lz` -/
theorem lamSet_divisors_eq_Lz (z m : ℕ) :
    E7.LS.LamSet (Erdos10.Variance.PP (E7.FL2.Qz z)).divisors m = E7.FL2.Lz z m := by
  unfold E7.LS.LamSet E7.FL2.Lz
  rw [sum_divisors_PPz]
  by_cases ho : Odd m <;> by_cases hu : IsUnit ((m : ZMod (Erdos10.Variance.PP (E7.FL2.Qz z)))) <;> simp [ho, hu]
  ring

/-- `R_z` in Ramanujan form equals `E7.FL2.Rz` -/
theorem RS_divisors_eq_Rz (k z L n : ℕ) :
    E7.LS.RS k L (Erdos10.Variance.PP (E7.FL2.Qz z)).divisors n = E7.FL2.Rz k z L n := by
  unfold E7.LS.RS E7.FL2.Rz
  exact sum_congr rfl (fun a _ => lamSet_divisors_eq_Lz z _)

end E7.Scale
