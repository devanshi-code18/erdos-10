import E6.SignedWitnessCoefficients
import E6.SignedRamanujanTail
import E6.Delta10.HeadCore
import E6.Cantelli

/-!
# Exact head Gram energy for signed witnesses (`q ≤ 129`)

For a real polynomial `P(z) = Σ_{j ≤ K} a_j z^j` the signed local energy is
`Δ(P) = Σ_{q > 1 odd squarefree} φ(q)^{-2} Σ_{(m,q)=1} |P(φ_q(m))|²` (`DeltaPoly`), the
monomial case being `Erdos10.Variance.DeltaK`.

* `sum_units_normSq_eq` (exact cyclic-order expansion): for odd `e`, with `T = ord_e(2)`,
  `Σ_{(m,e)=1} |P(φ_e(m))|² = Σ_{d ∣ e} μ(e/d) d Σ_{ρ < d} (Σ_j a_j N_j^{(d)}(ρ) / T^j)²`, where
  `N_j^{(d)}(ρ) = #{t ∈ [0,T)^j : Σ 2^{t_i} ≡ ρ (mod d)}`. Equivalently (expanding the square)
  the Gram entry is `φ(e)^{-2} T^{-j-l} Σ_{d∣e} d μ(e/d) Σ_ρ N_j^{(d)}(ρ) N_l^{(d)}(ρ)`.
* The counts are computed by a Kronecker power modulo `2^{wd} - 1` (`kpow`, `digit_kpow`).
-/

namespace Erdos10.Explicit.Signed

open Finset Erdos10.Variance Erdos10.Delta10

noncomputable section

local notation "μ" => ArithmeticFunction.moebius

/-- The signed local `e`-term of `P(z) = Σ_{j ≤ K} a_j z^j` (zero unless `e > 1` is odd and
squarefree). For a monomial it is `deltaTerm`. -/
def localTerm (K : ℕ) (a : ℕ → ℝ) (e : ℕ) : ℝ :=
  if Odd e ∧ Squarefree e ∧ 1 < e then
    cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
      ‖∑ j ∈ range (K + 1), (a j : ℂ) * phi e (m : ZMod e) ^ j‖ ^ 2
  else 0

/-- `Δ(P) = Σ_{e > 1 odd squarefree} c_e Σ_{(m,e)=1} |P(φ_e(m))|²`. -/
def DeltaPoly (K : ℕ) (a : ℕ → ℝ) : ℝ := ∑' e, localTerm K a e

namespace WG

/-! ### Kluyver's formula for `ee` -/

lemma kluyver_exp (q m : ℕ) (hq : 0 < q) :
    ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      Complex.exp (2 * Real.pi * Complex.I * b * m / q) =
      ∑ e ∈ q.divisors, (if e ∣ m then (e : ℂ) else 0) * (μ (q / e) : ℂ) := by
  rw [sum_filter]
  have h1 : ∀ b ∈ range q, (if Nat.Coprime b q then
      Complex.exp (2 * Real.pi * Complex.I * b * m / q) else 0) =
      ∑ d ∈ q.divisors, (if d ∣ b then (μ d : ℂ) else 0) *
        Complex.exp (2 * Real.pi * Complex.I * b * m / q) := by
    intro b _
    have hg : (Nat.gcd b q).divisors = q.divisors.filter (fun d => d ∣ b) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right b hq).ne'⟩
    have hcop := RamTail.sum_divisors_moebius (Nat.gcd b q)
    rw [hg, sum_filter] at hcop
    rw [← sum_mul, hcop]
    by_cases hc : Nat.Coprime b q
    · rw [if_pos hc, if_pos (Nat.Coprime.gcd_eq_one hc), one_mul]
    · rw [if_neg hc, if_neg (fun h => hc h), zero_mul]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ q.divisors, ∑ b ∈ range q, (if d ∣ b then (μ d : ℂ) else 0) *
      Complex.exp (2 * Real.pi * Complex.I * b * m / q) =
      (μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter, RamTail.sum_filter_dvd_range q d hdq hd0, ← mul_sum]
    congr 1
    rw [← RamTail.sum_exp_range (q / d) m hqd]
    apply sum_congr rfl
    intro j _
    congr 1
    have hd0' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [Nat.cast_div hdq hd0']
    push_cast
    field_simp
  rw [sum_congr rfl h2]
  rw [← Nat.sum_div_divisors q (fun e => (if e ∣ m then (e : ℂ) else 0) * (μ (q / e) : ℂ))]
  apply sum_congr rfl
  intro d hd
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  rw [Nat.div_div_self hdq hq.ne']
  ring

lemma ee_natCast_mul (e : ℕ) [NeZero e] (m k : ℕ) :
    ee e ((m : ZMod e) * (k : ZMod e)) = Complex.exp (2 * Real.pi * Complex.I * m * k / e) := by
  rw [← Nat.cast_mul, ee_natCast]
  unfold ex
  congr 1
  push_cast
  ring

/-- **Ramanujan sums in `ZMod e`.** -/
lemma kluyver_ee (e : ℕ) [NeZero e] (y : ZMod e) :
    ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ee e ((m : ZMod e) * y) =
      ∑ d ∈ e.divisors, (if d ∣ y.val then (d : ℂ) else 0) * (μ (e / d) : ℂ) := by
  rw [← kluyver_exp e y.val (Nat.pos_of_ne_zero (NeZero.ne e))]
  apply sum_congr rfl
  intro m _
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  exact ee_natCast_mul e m y.val

lemma dvd_val_sub_iff {e d : ℕ} [NeZero e] (hd : d ∣ e) (n n' : ℕ) :
    d ∣ ((n : ZMod e) - (n' : ZMod e)).val ↔ n % d = n' % d := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hd),
    map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff']

/-- `Σ_{(m,e)=1} e((n − n')m/e) = Σ_{d ∣ e} [n ≡ n' (d)] d μ(e/d)`. -/
lemma kluyver_sub (e : ℕ) [NeZero e] (n n' : ℕ) :
    ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
      ee e ((m : ZMod e) * ((n : ZMod e) - (n' : ZMod e))) =
      ∑ d ∈ e.divisors, (if n % d = n' % d then (d : ℂ) else 0) * (μ (e / d) : ℂ) := by
  rw [kluyver_ee]
  apply sum_congr rfl
  intro d hd
  rw [if_congr (dvd_val_sub_iff (Nat.dvd_of_mem_divisors hd) n n') rfl rfl]

/-! ### `φ_e(m)^j` as a residue sum -/

lemma sum_tuples_ee (e : ℕ) [NeZero e] (T j : ℕ) (ξ : ZMod e) :
    ∑ t : Fin j → Fin T, ee e (ξ * ((∑ i, 2 ^ (t i : ℕ) : ℕ) : ZMod e)) =
      ∑ n ∈ range e, (Nres j T e n : ℂ) * ee e (ξ * (n : ZMod e)) := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin j → Fin T => (∑ i, 2 ^ (t i : ℕ)) % e)
    (t := range e) (fun t _ => mem_range.2 (Nat.mod_lt _ he))]
  apply sum_congr rfl
  intro n _
  unfold Nres
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [mem_filter] at ht
  rw [Nat.cast_one, one_mul, ← ht.2, ZMod.natCast_mod]

lemma phi_pow_eq (e : ℕ) [NeZero e] (ξ : ZMod e) (j : ℕ) :
    phi e ξ ^ j = ((ordTwo e : ℂ) ^ j)⁻¹ *
      ∑ n ∈ range e, (Nres j (ordTwo e) e n : ℂ) * ee e (ξ * (n : ZMod e)) := by
  rw [← sum_tuples_ee]
  unfold phi
  rw [mul_pow, inv_pow, ← sum_ee_shift]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [shift_eq_cast]

/-- The residue weight `W(n) = Σ_j a_j N_j^{(e)}(n) / T^j`. -/
def Wt (K : ℕ) (a : ℕ → ℝ) (e T n : ℕ) : ℝ :=
  ∑ j ∈ range (K + 1), a j * (Nres j T e n : ℝ) / (T : ℝ) ^ j

lemma poly_phi_eq (K : ℕ) (a : ℕ → ℝ) (e : ℕ) [NeZero e] (ξ : ZMod e) :
    ∑ j ∈ range (K + 1), (a j : ℂ) * phi e ξ ^ j =
      ∑ n ∈ range e, (Wt K a e (ordTwo e) n : ℂ) * ee e (ξ * (n : ZMod e)) := by
  simp_rw [phi_pow_eq, mul_sum, Wt]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

/-! ### Grouping by residues modulo `d` -/

lemma sum_sum_mod_eq (e d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ n ∈ range e, ∑ n' ∈ range e, (if n % d = n' % d then f n * f n' else 0) =
      ∑ ρ ∈ range d, (∑ n ∈ (range e).filter (fun n => n % d = ρ), f n) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % d) (t := range d)
    (fun n _ => mem_range.2 (Nat.mod_lt _ hd))]
  apply sum_congr rfl
  intro ρ _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro n hn
  rw [mem_filter] at hn
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro n' _
  rw [hn.2]
  by_cases h : ρ = n' % d
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma sum_Nres_fiber {e d : ℕ} (he : 0 < e) (hd : d ∣ e) (j T ρ : ℕ) :
    ∑ n ∈ (range e).filter (fun n => n % d = ρ), (Nres j T e n : ℝ) = Nres j T d ρ := by
  unfold Nres
  rw [card_eq_sum_card_fiberwise (f := fun t : Fin j → Fin T => (∑ i, 2 ^ (t i : ℕ)) % e)
    (t := (range e).filter (fun n => n % d = ρ))]
  · push_cast
    apply sum_congr rfl
    intro n hn
    rw [mem_filter] at hn
    have hB : ∀ t : Fin j → Fin T, (∑ i, 2 ^ (t i : ℕ)) % e = n → (∑ i, 2 ^ (t i : ℕ)) % d = ρ :=
      fun t h => by rw [← hn.2, ← h, Nat.mod_mod_of_dvd _ hd]
    congr 2
    ext t
    simp only [mem_filter, mem_univ, true_and]
    have := hB t
    tauto
  · intro t ht
    rw [mem_coe, mem_filter] at ht
    rw [mem_coe, mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ he, by rw [Nat.mod_mod_of_dvd _ hd]; exact ht.2⟩

/-- The divisor-level weight `V_d(ρ) = Σ_j a_j N_j^{(d)}(ρ) / T^j`. -/
def Vt (K : ℕ) (a : ℕ → ℝ) (T d ρ : ℕ) : ℝ :=
  ∑ j ∈ range (K + 1), a j * (Nres j T d ρ : ℝ) / (T : ℝ) ^ j

lemma sum_Wt_fiber {e d : ℕ} (he : 0 < e) (hd : d ∣ e) (K : ℕ) (a : ℕ → ℝ) (T ρ : ℕ) :
    ∑ n ∈ (range e).filter (fun n => n % d = ρ), Wt K a e T n = Vt K a T d ρ := by
  unfold Wt Vt
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_div, ← mul_sum, sum_Nres_fiber he hd]

/-- **Exact cyclic-order expansion** of the primitive signed sum. -/
theorem sum_units_normSq_eq (K : ℕ) (a : ℕ → ℝ) (e : ℕ) [NeZero e] :
    ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
      ‖∑ j ∈ range (K + 1), (a j : ℂ) * phi e (m : ZMod e) ^ j‖ ^ 2 =
      ∑ d ∈ e.divisors, (μ (e / d) : ℝ) * d *
        ∑ ρ ∈ range d, (Vt K a (ordTwo e) d ρ) ^ 2 := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  set W := Wt K a e (ordTwo e) with hW
  set U := (range e).filter (fun m => Nat.Coprime m e) with hU
  set E : ℕ → ℕ → ℕ → ℂ := fun m n n' => ee e ((m : ZMod e) * ((n : ZMod e) - (n' : ZMod e)))
    with hE
  apply Complex.ofReal_injective
  -- `‖A‖² = A conj A`
  have hnorm : ∀ m : ℕ, ((‖∑ j ∈ range (K + 1), (a j : ℂ) * phi e (m : ZMod e) ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ range e, ∑ n' ∈ range e, ((W n * W n' : ℝ) : ℂ) * E m n n' := by
    intro m
    rw [poly_phi_eq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    apply sum_congr rfl; intro n _
    apply sum_congr rfl; intro n' _
    rw [map_mul, Complex.conj_ofReal, hE]
    simp only []
    rw [ee_mul_sub]
    push_cast; ring
  have step1 : ((∑ m ∈ U, ‖∑ j ∈ range (K + 1), (a j : ℂ) * phi e (m : ZMod e) ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ range e, ∑ n' ∈ range e, ((W n * W n' : ℝ) : ℂ) * ∑ m ∈ U, E m n n' := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    rw [sum_comm]
    apply sum_congr rfl; intro n _
    rw [sum_comm]
    apply sum_congr rfl; intro n' _
    rw [mul_sum]
  have step2 : ∀ n n' : ℕ, ((W n * W n' : ℝ) : ℂ) * ∑ m ∈ U, E m n n' =
      ∑ d ∈ e.divisors, ((((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) : ℝ) : ℂ) := by
    intro n n'
    rw [hU, hE]
    simp only []
    rw [kluyver_sub, mul_sum]
    apply sum_congr rfl; intro d _
    split_ifs <;> push_cast <;> ring
  rw [step1]
  simp_rw [step2]
  have step3 : ∑ n ∈ range e, ∑ n' ∈ range e, ∑ d ∈ e.divisors,
      ((((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) : ℝ) : ℂ) =
      ∑ d ∈ e.divisors, ∑ n ∈ range e, ∑ n' ∈ range e,
        ((((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) : ℝ) : ℂ) := by
    calc _ = ∑ n ∈ range e, ∑ d ∈ e.divisors, ∑ n' ∈ range e,
          ((((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) : ℝ) : ℂ) :=
          sum_congr rfl (fun n _ => sum_comm)
      _ = _ := sum_comm
  rw [step3, Complex.ofReal_sum]
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdd : d ∣ e := Nat.dvd_of_mem_divisors hd
  have key : ∑ n ∈ range e, ∑ n' ∈ range e,
      ((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) =
      (μ (e / d) : ℝ) * d * ∑ ρ ∈ range d, (Vt K a (ordTwo e) d ρ) ^ 2 := by
    have hfac : ∑ n ∈ range e, ∑ n' ∈ range e,
        ((μ (e / d) : ℝ) * d) * (if n % d = n' % d then W n * W n' else 0) =
        ((μ (e / d) : ℝ) * d) * ∑ n ∈ range e, ∑ n' ∈ range e,
          (if n % d = n' % d then W n * W n' else 0) := by
      rw [mul_sum]; apply sum_congr rfl; intro n _; rw [mul_sum]
    rw [hfac, sum_sum_mod_eq e d hd0 W]
    simp_rw [hW, sum_Wt_fiber he hdd]
  rw [← key]
  push_cast
  rfl

/-! ### Computable counts: Kronecker power modulo `2^{wd} - 1` -/

/-- `Σ_{i < T} 2^{w (2^i mod d)}` -/
def kpoly (w d T : ℕ) : ℕ := sumRange T (fun i => 2 ^ (w * (2 ^ i % d)))

/-- `kpoly^j` reduced modulo `2^{wd} - 1` -/
def kpow (w d T : ℕ) : ℕ → ℕ
  | 0 => 1 % (2 ^ (w * d) - 1)
  | j + 1 => kpow w d T j * kpoly w d T % (2 ^ (w * d) - 1)

/-- the `r`-th base-`2^w` digit -/
def digit (w Y r : ℕ) : ℕ := Y / 2 ^ (w * r) % 2 ^ w

lemma sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih, sum_range_succ]

lemma kpow_eq (w d T j : ℕ) : kpow w d T j = kpoly w d T ^ j % (2 ^ (w * d) - 1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [kpow, ih, Nat.mod_mul_mod, pow_succ]

lemma Nres_le (j T d ρ : ℕ) : Nres j T d ρ ≤ T ^ j := by
  unfold Nres
  calc _ ≤ (univ : Finset (Fin j → Fin T)).card := card_le_card (filter_subset _ _)
    _ = T ^ j := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Kronecker digits**: the digits of `kpow` are the residue counts. -/
theorem digit_kpow {w d T j ρ : ℕ} (hd : 0 < d) (hw : T ^ j + 1 < 2 ^ w) (hρ : ρ < d) :
    digit w (kpow w d T j) ρ = Nres j T d ρ := by
  set B := 2 ^ w with hB
  have hB2 : 2 ≤ B := by
    have : 2 ≤ T ^ j + 1 + 1 := by omega
    omega
  have hBd : 2 ^ (w * d) = B ^ d := by rw [hB, ← pow_mul]
  set M := B ^ d - 1 with hM
  have hBd1 : 1 ≤ B ^ d := Nat.one_le_pow _ _ (by omega)
  have hBM : B ^ d = M + 1 := by omega
  -- the polynomial and its power
  have hpoly : kpoly w d T = ∑ i : Fin T, B ^ (2 ^ (i : ℕ) % d) := by
    rw [kpoly, sumRange_eq, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl; intro i _; rw [hB, ← pow_mul]
  have hpow : kpoly w d T ^ j = ∑ t : Fin j → Fin T, B ^ (∑ i, 2 ^ (t i : ℕ) % d) := by
    rw [hpoly, ← Fin.prod_const, Finset.prod_univ_sum]
    apply sum_congr rfl; intro t _
    rw [Finset.prod_pow_eq_pow_sum]
  -- reduction of exponents
  have hred : ∀ n, B ^ n % M = B ^ (n % d) % M := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hBM, Nat.add_mod_left, ← Nat.pow_mod, one_pow, ← Nat.mul_mod,
      one_mul]
  have hcong : kpoly w d T ^ j % M = (∑ ρ ∈ range d, Nres j T d ρ * B ^ ρ) % M := by
    rw [hpow, Finset.sum_nat_mod]
    have h1 : ∀ t : Fin j → Fin T, B ^ (∑ i, 2 ^ (t i : ℕ) % d) % M =
        B ^ ((∑ i, 2 ^ (t i : ℕ)) % d) % M := by
      intro t
      rw [hred, ← Finset.sum_nat_mod]
    rw [sum_congr rfl (fun t _ => h1 t), ← Finset.sum_nat_mod]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin j → Fin T => (∑ i, 2 ^ (t i : ℕ)) % d)
      (t := range d) (fun t _ => mem_range.2 (Nat.mod_lt _ hd))]
    apply sum_congr rfl
    intro ρ' _
    unfold Nres
    rw [card_eq_sum_ones, sum_mul]
    apply sum_congr rfl
    intro t ht
    rw [mem_filter] at ht
    rw [one_mul, ht.2]
  -- the digit sum is a reduced representative
  have hlt : ∑ ρ ∈ range d, Nres j T d ρ * B ^ ρ < M := by
    have hN : ∀ ρ, Nres j T d ρ ≤ B - 2 := fun ρ => by have := Nres_le j T d ρ; omega
    have hgeom : ∀ n, ∑ ρ ∈ range n, (B - 1) * B ^ ρ = B ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, pow_succ]
        have : 1 ≤ B ^ n := Nat.one_le_pow _ _ (by omega)
        have h3 : (B - 1) * B ^ n + B ^ n = B ^ n * B := by
          rw [show (B - 1) * B ^ n + B ^ n = (B - 1 + 1) * B ^ n by ring,
            Nat.sub_add_cancel (by omega : 1 ≤ B), mul_comm]
        omega
    calc ∑ ρ ∈ range d, Nres j T d ρ * B ^ ρ ≤ ∑ ρ ∈ range d, (B - 2) * B ^ ρ :=
          sum_le_sum fun ρ _ => Nat.mul_le_mul_right _ (hN ρ)
      _ < ∑ ρ ∈ range d, (B - 1) * B ^ ρ := by
          apply sum_lt_sum
          · intro ρ _; exact Nat.mul_le_mul_right _ (by omega)
          · exact ⟨0, mem_range.2 hd, by simp; omega⟩
      _ = M := hgeom d
  have hk : kpow w d T j = ∑ ρ ∈ range d, Nres j T d ρ * B ^ ρ := by
    rw [kpow_eq, hBd, hcong, Nat.mod_eq_of_lt hlt]
  rw [digit, hk, ← hB]
  have h2r : 2 ^ (w * ρ) = B ^ ρ := by rw [hB, ← pow_mul]
  rw [h2r]
  exact digit_eq (Nres j T d) (fun i => by have := Nres_le j T d i; omega) d ρ hρ

/-! ### Kernel-friendly arithmetic predicates -/

/-- primality by trial division -/
def isPrimeP (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0

instance : DecidablePred isPrimeP := fun p => by unfold isPrimeP; infer_instance

lemma isPrimeP_iff (p : ℕ) : isPrimeP p ↔ p.Prime := by
  rw [Nat.prime_def_lt', isPrimeP]
  apply and_congr_right; intro _
  constructor
  · intro h m hm hmp hdvd; exact h m hmp hm (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h m hmp hm hmod; exact h m hm hmp (Nat.dvd_of_mod_eq_zero hmod)

/-- `μ(n)` for squarefree `n`, by trial division -/
def mobC (n : ℕ) : ℤ := (-1) ^ ((range (n + 1)).filter (fun p => isPrimeP p ∧ n % p = 0)).card

lemma mobC_eq {n : ℕ} (hn : Squarefree n) : mobC n = μ n := by
  have hn0 : n ≠ 0 := Squarefree.ne_zero hn
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn, ArithmeticFunction.cardFactors_apply, mobC]
  congr 1
  rw [← List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hn0).1 hn)]
  congr 1
  ext p
  simp only [mem_filter, mem_range, List.mem_toFinset, isPrimeP_iff]
  rw [Nat.mem_primeFactorsList hn0]
  constructor
  · rintro ⟨_, hp, hd⟩; exact ⟨hp, Nat.dvd_of_mod_eq_zero hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd), hp,
      Nat.mod_eq_zero_of_dvd hd⟩

/-- odd, squarefree and `> 1`, by trial division -/
def headP (e : ℕ) : Prop := e % 2 = 1 ∧ 1 < e ∧ ∀ m < e + 1, 2 ≤ m → e % (m * m) ≠ 0

instance : DecidablePred headP := fun e => by unfold headP; infer_instance

lemma headP_iff (e : ℕ) : headP e ↔ Odd e ∧ Squarefree e ∧ 1 < e := by
  unfold headP
  rw [Nat.odd_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h2⟩
    intro x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · rw [zero_mul, zero_dvd_iff] at hx; omega
      · exact hne rfl
    · have hxe : x ≤ e := by
        have := Nat.le_of_dvd (by omega) hx
        nlinarith
      exact h3 x (by omega) hge (Nat.mod_eq_zero_of_dvd hx)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h3, fun m _ hm hmod => ?_⟩
    have := h2 m (Nat.dvd_of_mod_eq_zero hmod)
    rw [Nat.isUnit_iff] at this; omega

/-- the digit width `K(⌊log₂ T⌋ + 1) + 2` -/
def wC (K T : ℕ) : ℕ := K * (Nat.log2 T + 1) + 2

lemma wC_spec {K T j : ℕ} (hT : 1 ≤ T) (hj : j ≤ K) : T ^ j + 1 < 2 ^ wC K T := by
  have h1 : T ^ j ≤ T ^ K := Nat.pow_le_pow_right hT hj
  have h2 : T ^ K ≤ (2 ^ (Nat.log2 T + 1)) ^ K := Nat.pow_le_pow_left Nat.lt_log2_self.le K
  have h3 : (2 ^ (Nat.log2 T + 1)) ^ K = 2 ^ (K * (Nat.log2 T + 1)) := by
    rw [← pow_mul, mul_comm]
  have h4 : 2 ^ (K * (Nat.log2 T + 1)) + 1 < 2 ^ (K * (Nat.log2 T + 1) + 2) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := K * (Nat.log2 T + 1))
    omega
  unfold wC
  omega

/-! ### The computable local term -/

/-- `V_d(ρ) = Σ_j a_j N_j^{(d)}(ρ) / T^j`, computed by Kronecker digits -/
def Vq (a : ℕ → ℚ) (K e d ρ : ℕ) : ℚ :=
  ∑ j ∈ range (K + 1), a j * (digit (wC K (ordC e)) (kpow (wC K (ordC e)) d (ordC e) j) ρ : ℚ) /
    (ordC e : ℚ) ^ j

/-- `φ(e)^{-2} Σ_{d∣e} μ(e/d) d Σ_{ρ<d} V_d(ρ)²` -/
def localQ (a : ℕ → ℚ) (K e : ℕ) : ℚ :=
  ((Nat.totient e : ℚ) ^ 2)⁻¹ * ∑ d ∈ e.divisors, (mobC (e / d) : ℚ) * d *
    ∑ ρ ∈ range d, (Vq a K e d ρ) ^ 2

/-- the head `Σ_{e ≤ N}` -/
def headQ (a : ℕ → ℚ) (K N : ℕ) : ℚ := ∑ e ∈ (range (N + 1)).filter headP, localQ a K e

theorem localTerm_eq_localQ (a : ℕ → ℚ) (K e : ℕ) (he : Odd e) (hsq : Squarefree e) (he1 : 1 < e) :
    localTerm K (fun j => (a j : ℝ)) e = (localQ a K e : ℝ) := by
  have : NeZero e := ⟨by omega⟩
  have hT := ordC_eq he he1
  have hT1 : 1 ≤ ordTwo e := ordTwo_pos he
  rw [localTerm, if_pos ⟨he, hsq, he1⟩, sum_units_normSq_eq, cc_eq_totient hsq, localQ]
  push_cast
  congr 1
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hsqd : Squarefree (e / d) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [mobC_eq hsqd]
  congr 1
  apply sum_congr rfl
  intro ρ hρ
  rw [mem_range] at hρ
  congr 1
  unfold Vt Vq
  push_cast
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [hT, digit_kpow hd0 (wC_spec hT1 (by omega)) hρ]

theorem sum_localTerm_eq_headQ (a : ℕ → ℚ) (K N : ℕ) :
    ∑ e ∈ range (N + 1), localTerm K (fun j => (a j : ℝ)) e = (headQ a K N : ℝ) := by
  rw [headQ, Rat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : headP e
  · rw [if_pos h]
    obtain ⟨h1, h2, h3⟩ := (headP_iff e).1 h
    exact localTerm_eq_localQ a K e h1 h2 h3
  · rw [if_neg h, localTerm, if_neg (fun h' => h ((headP_iff e).2 h'))]

/-! ### Monomials, positivity, summability -/

/-- the weight `c_e·[e > 1 odd squarefree]` -/
def wt (e : ℕ) : ℝ := if Odd e ∧ Squarefree e ∧ 1 < e then cc e else 0

lemma wt_nonneg (e : ℕ) : 0 ≤ wt e := by
  unfold wt; split_ifs
  · exact cc_nonneg e
  · exact le_rfl

lemma localTerm_eq_wt (K : ℕ) (a : ℕ → ℝ) (e : ℕ) :
    localTerm K a e = ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
      wt e * ‖∑ j ∈ range (K + 1), (a j : ℂ) * phi e (m : ZMod e) ^ j‖ ^ 2 := by
  rw [← mul_sum, localTerm, wt]
  split_ifs <;> simp

lemma deltaTerm_eq_wt (j e : ℕ) :
    deltaTerm j e = ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
      wt e * ‖phi e (m : ZMod e) ^ j‖ ^ 2 := by
  rw [← mul_sum, deltaTerm, wt]
  split_ifs
  · congr 1; apply sum_congr rfl; intro m _; rw [norm_pow, ← pow_mul, mul_comm]
  · simp

lemma localTerm_nonneg (K : ℕ) (a : ℕ → ℝ) (e : ℕ) : 0 ≤ localTerm K a e := by
  rw [localTerm_eq_wt]
  exact sum_nonneg fun m _ => mul_nonneg (wt_nonneg e) (by positivity)

end WG

open WG in
/-- A monomial gives the `Δ_j` term. -/
theorem localTerm_monomial {K j : ℕ} (hj : j ≤ K) (e : ℕ) :
    localTerm K (Pi.single j 1) e = deltaTerm j e := by
  rw [localTerm_eq_wt, deltaTerm_eq_wt]
  apply sum_congr rfl; intro m _
  congr 2
  rw [sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_apply, hij]
  · intro h; exact absurd (mem_range.2 (by omega)) h

namespace WG

/-- **Minkowski** (weighted `ℓ²` triangle inequality). -/
lemma minkowski {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (J : Finset ℕ)
    (c : ℕ → ℝ) (g : ℕ → ι → ℂ) :
    ∑ i ∈ s, w i * ‖∑ j ∈ J, (c j : ℂ) * g j i‖ ^ 2 ≤
      (∑ j ∈ J, |c j| * Real.sqrt (∑ i ∈ s, w i * ‖g j i‖ ^ 2)) ^ 2 := by
  set u : ℕ → ι → ℝ := fun j i => Real.sqrt (w i) * ‖g j i‖ with hu
  have hpt : ∀ i, w i * ‖∑ j ∈ J, (c j : ℂ) * g j i‖ ^ 2 ≤ (∑ j ∈ J, |c j| * u j i) ^ 2 := by
    intro i
    have h1 : ‖∑ j ∈ J, (c j : ℂ) * g j i‖ ≤ ∑ j ∈ J, |c j| * ‖g j i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i)
    have e1 : (∑ j ∈ J, |c j| * u j i) = Real.sqrt (w i) * ∑ j ∈ J, |c j| * ‖g j i‖ := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; simp only [hu]; ring
    rw [e1, mul_pow, hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (hw i)
  have hnorm : ∀ j, Real.sqrt (∑ i ∈ s, u j i ^ 2) = Real.sqrt (∑ i ∈ s, w i * ‖g j i‖ ^ 2) := by
    intro j; congr 1; apply sum_congr rfl; intro i _
    simp only [hu]; rw [mul_pow, Real.sq_sqrt (hw i)]
  calc ∑ i ∈ s, w i * ‖∑ j ∈ J, (c j : ℂ) * g j i‖ ^ 2
      ≤ ∑ i ∈ s, (∑ j ∈ J, |c j| * u j i) ^ 2 := sum_le_sum fun i _ => hpt i
    _ = ∑ j ∈ J, ∑ l ∈ J, |c j| * |c l| * ∑ i ∈ s, u j i * u l i := by
        simp_rw [sq, sum_mul_sum, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        rw [sum_comm]
        apply sum_congr rfl; intro l _
        apply sum_congr rfl; intro i _
        ring
    _ ≤ ∑ j ∈ J, ∑ l ∈ J, |c j| * |c l| *
          (Real.sqrt (∑ i ∈ s, u j i ^ 2) * Real.sqrt (∑ i ∈ s, u l i ^ 2)) := by
        apply sum_le_sum; intro j _; apply sum_le_sum; intro l _
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s (u j) (u l)) (by positivity)
    _ = (∑ j ∈ J, |c j| * Real.sqrt (∑ i ∈ s, w i * ‖g j i‖ ^ 2)) ^ 2 := by
        simp_rw [hnorm]
        rw [sq, sum_mul_sum]
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _; ring

/-- Minkowski for a finite set of moduli. -/
lemma sum_localTerm_le (K : ℕ) (a : ℕ → ℝ) (S : Finset ℕ) :
    ∑ e ∈ S, localTerm K a e ≤
      (∑ j ∈ range (K + 1), |a j| * Real.sqrt (∑ e ∈ S, deltaTerm j e)) ^ 2 := by
  set s := S.sigma (fun e => (range e).filter (fun m => Nat.Coprime m e))
  have h := minkowski s (fun x => wt x.1) (fun x => wt_nonneg x.1) (range (K + 1)) a
    (fun j x => phi x.1 (x.2 : ZMod x.1) ^ j)
  have e1 : ∑ e ∈ S, localTerm K a e = ∑ x ∈ s, wt x.1 *
      ‖∑ j ∈ range (K + 1), (a j : ℂ) * phi x.1 (x.2 : ZMod x.1) ^ j‖ ^ 2 := by
    rw [sum_sigma]; simp_rw [localTerm_eq_wt]
  have e2 : ∀ j, ∑ e ∈ S, deltaTerm j e = ∑ x ∈ s, wt x.1 * ‖phi x.1 (x.2 : ZMod x.1) ^ j‖ ^ 2 := by
    intro j; rw [sum_sigma]; simp_rw [deltaTerm_eq_wt]
  rw [e1]; simp_rw [e2]; exact h

/-- `(Σ_j |a_j| √x_j)² ≤ (Σ_j |a_j|)(Σ_j |a_j| x_j)`. -/
lemma sq_sum_sqrt_le (J : Finset ℕ) (a x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (∑ j ∈ J, |a j| * Real.sqrt (x j)) ^ 2 ≤ (∑ j ∈ J, |a j|) * ∑ j ∈ J, |a j| * x j := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt J (fun j => Real.sqrt |a j|) (fun j => Real.sqrt |a j| * Real.sqrt (x j))
  have e1 : ∑ j ∈ J, Real.sqrt |a j| * (Real.sqrt |a j| * Real.sqrt (x j)) =
      ∑ j ∈ J, |a j| * Real.sqrt (x j) := by
    apply sum_congr rfl; intro j _
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have e2 : ∑ j ∈ J, Real.sqrt |a j| ^ 2 = ∑ j ∈ J, |a j| :=
    sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
  have e3 : ∑ j ∈ J, (Real.sqrt |a j| * Real.sqrt (x j)) ^ 2 = ∑ j ∈ J, |a j| * x j :=
    sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (hx j)]
  rw [e1, e2, e3] at h
  have h0 : 0 ≤ ∑ j ∈ J, |a j| * Real.sqrt (x j) := sum_nonneg fun j _ => by positivity
  calc (∑ j ∈ J, |a j| * Real.sqrt (x j)) ^ 2
      ≤ (Real.sqrt (∑ j ∈ J, |a j|) * Real.sqrt (∑ j ∈ J, |a j| * x j)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = (∑ j ∈ J, |a j|) * ∑ j ∈ J, |a j| * x j := by
        rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ => abs_nonneg _),
          Real.sq_sqrt (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hx j))]

lemma summable_localTerm (K : ℕ) (a : ℕ → ℝ) (ha0 : a 0 = 0) : Summable (localTerm K a) := by
  have hs : Summable (fun e => (∑ j ∈ range (K + 1), |a j|) *
      ∑ j ∈ range (K + 1), |a j| * deltaTerm j e) := by
    apply Summable.mul_left
    apply summable_sum
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [ha0]
    · exact (summable_deltaTerm j hj).mul_left _
  refine Summable.of_nonneg_of_le (localTerm_nonneg K a) (fun e => ?_) hs
  have h := sum_localTerm_le K a {e}
  simp only [sum_singleton] at h
  exact h.trans (sq_sum_sqrt_le _ a _ (fun j => deltaTerm_nonneg j e))

end WG

open WG in
lemma summable_localTerm' (K : ℕ) (a : ℕ → ℝ) (ha0 : a 0 = 0) : Summable (localTerm K a) :=
  WG.summable_localTerm K a ha0

open WG in
/-- **Head plus residual triangle.** For `a 0 = 0` and caps `Δ_j ≤ B_j` on the support,
`Δ(P) ≤ Σ_{e ≤ N} (local terms) + (Σ_j |a_j| √(B_j − Σ_{e ≤ N} Δ_j-terms))²`. -/
theorem deltaPoly_le_head_tail (K : ℕ) (a : ℕ → ℝ) (ha0 : a 0 = 0) (N : ℕ) (B : ℕ → ℝ)
    (hB : ∀ j ∈ range (K + 1), a j ≠ 0 → DeltaK j ≤ B j) :
    DeltaPoly K a ≤ ∑ e ∈ range (N + 1), localTerm K a e +
      (∑ j ∈ range (K + 1), |a j| * Real.sqrt (B j - ∑ e ∈ range (N + 1), deltaTerm j e)) ^ 2 := by
  have hsum := summable_localTerm K a ha0
  rw [DeltaPoly, ← hsum.sum_add_tsum_nat_add (N + 1)]
  refine add_le_add le_rfl ?_
  -- the tail
  have htail : ∀ j ∈ range (K + 1), a j ≠ 0 →
      ∑' n, deltaTerm j (n + (N + 1)) ≤ B j - ∑ e ∈ range (N + 1), deltaTerm j e := by
    intro j hj hne
    have hj0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact absurd ha0 hne
      · exact h
    have hs := summable_deltaTerm j hj0
    have := hs.sum_add_tsum_nat_add (N + 1)
    have hD := hB j hj hne
    unfold DeltaK at hD
    linarith
  set R := (∑ j ∈ range (K + 1), |a j| * Real.sqrt (B j - ∑ e ∈ range (N + 1), deltaTerm j e)) ^ 2
  refine Real.tsum_le_of_sum_le (fun n => localTerm_nonneg K a _) (fun u => ?_)
  have hmap : ∑ n ∈ u, localTerm K a (n + (N + 1)) =
      ∑ e ∈ u.map ⟨fun n => n + (N + 1), add_left_injective _⟩, localTerm K a e := by
    rw [sum_map]; rfl
  rw [hmap]
  refine (sum_localTerm_le K a _).trans ?_
  apply pow_le_pow_left₀ (sum_nonneg fun j _ => by positivity)
  apply sum_le_sum
  intro j hj
  by_cases hne : a j = 0
  · rw [hne, abs_zero, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.sqrt_le_sqrt
  have hj0 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd ha0 hne
    · exact h
  refine le_trans ?_ (htail j hj hne)
  rw [sum_map]
  exact ((summable_nat_add_iff (N + 1)).2 (summable_deltaTerm j hj0)).sum_le_tsum u
    (fun n _ => deltaTerm_nonneg j _)

/-! ### The three budget-ten rows -/

/-- Moment caps `B_j ≥ Δ_j` (the paper's upward caps; `j = 9, 10` are the certified sharp caps). -/
def momentCapQ : ℕ → ℚ := fun j => match j with
  | 2 => 5549 / 100000
  | 3 => 6799 / 500000
  | 4 => 499 / 125000
  | 5 => 3942574139 / 2000000000000
  | 6 => 74821487 / 156250000000
  | 7 => 1350735213 / 10000000000000
  | 8 => 451381 / 10000000000
  | 9 => 33380147 / 2500000000000
  | 10 => 27338491 / 5000000000000
  | 11 => 33588049 / 10000000000000
  | 12 => 17704397 / 10000000000000
  | 13 => 2083 / 2000000000
  | 14 => 6711043 / 10000000000000
  | 15 => 1165899 / 2500000000000
  | 16 => 3451547 / 10000000000000
  | 17 => 543323 / 2000000000000
  | 18 => 110657 / 500000000000
  | 19 => 1871299 / 10000000000000
  | 20 => 1632297 / 10000000000000
  | 21 => 182673 / 1250000000000
  | 22 => 1337157 / 10000000000000
  | 23 => 124597 / 1000000000000
  | 24 => 147357 / 1250000000000
  | 25 => 564637 / 5000000000000
  | 26 => 109193 / 1000000000000
  | 27 => 1063921 / 10000000000000
  | 28 => 1043119 / 10000000000000
  | 29 => 1027927 / 10000000000000
  | 30 => 203429 / 2000000000000
  | _ => 0

/-- `momentCap j = B_j` as a real number. -/
def momentCap (j : ℕ) : ℝ := (momentCapQ j : ℝ)

/-- The exact budget-ten witnesses (shared lists). -/
def aU : ℕ → ℝ := coeffsOf uncondWitness
def aGP : ℕ → ℝ := coeffsOf grhPrefixWitness
def aGW : ℕ → ℝ := coeffsOf grhWindowWitness

namespace WG

/-- the indicator of `j` -/
def monoQ (j : ℕ) : ℕ → ℚ := fun i => if i = j then 1 else 0

lemma monoQ_cast (j : ℕ) : (fun i => ((monoQ j i : ℚ) : ℝ)) = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [monoQ]
  · simp [monoQ, h, Pi.single_apply]

/-- the pure head `Σ_{e ≤ N} Δ_j`-terms -/
lemma sum_deltaTerm_eq_headQ (j N : ℕ) :
    ∑ e ∈ range (N + 1), deltaTerm j e = (headQ (monoQ j) j N : ℝ) := by
  rw [← sum_localTerm_eq_headQ, monoQ_cast]
  exact sum_congr rfl fun e _ => (localTerm_monomial le_rfl e).symm

/-- rational upper square roots `r_j ≥ √(B_j − H_j)` (resolution `10^{-14}`) -/
def rQ : ℕ → ℚ := fun j => match j with
  | 2 => 2361936273087 / 50000000000000
  | 3 => 1680395089333 / 50000000000000
  | 4 => 1553457156239 / 50000000000000
  | 7 => 235662741207 / 25000000000000
  | 9 => 322435184511 / 100000000000000
  | 10 => 54245177411 / 25000000000000
  | _ => 0

lemma rQ_nonneg (j : ℕ) : 0 ≤ rQ j := by
  unfold rQ; split <;> norm_num

def suppQ : Finset ℕ := {2, 3, 4, 7, 9, 10}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **Kernel check**: `B_j − H_j ≤ r_j²` on the support (`H_j` the exact `q ≤ 129` head). -/
theorem rest_le : ∀ j ∈ suppQ, momentCapQ j - headQ (monoQ j) j 129 ≤ rQ j ^ 2 := by
  decide +kernel

/-- A row with exact data reduces to one rational inequality. -/
theorem deltaPoly_row (c : List ℚ) (cap : ℚ) (h0 : c.getD 0 0 = 0)
    (hsupp : ∀ j ∈ range 11, c.getD j 0 ≠ 0 → j ∈ suppQ)
    (hfin : headQ (fun j => c.getD j 0) 10 129 +
      (∑ j ∈ range 11, |c.getD j 0| * rQ j) ^ 2 ≤ cap)
    (hB : ∀ j ∈ range 11, coeffsOf c j ≠ 0 → DeltaK j ≤ momentCap j) :
    DeltaPoly 10 (coeffsOf c) ≤ cap := by
  have hc : coeffsOf c = fun j => ((c.getD j 0 : ℚ) : ℝ) := rfl
  have ha0 : coeffsOf c 0 = 0 := by
    rw [hc]; show ((c.getD 0 0 : ℚ) : ℝ) = 0; rw [h0]; simp
  have h1 := deltaPoly_le_head_tail 10 (coeffsOf c) ha0 129 momentCap hB
  rw [hc] at h1
  rw [sum_localTerm_eq_headQ] at h1
  have h2 : (∑ j ∈ range 11, |((c.getD j 0 : ℚ) : ℝ)| *
      Real.sqrt (momentCap j - ∑ e ∈ range (129 + 1), deltaTerm j e)) ≤
      ((∑ j ∈ range 11, |c.getD j 0| * rQ j : ℚ) : ℝ) := by
    push_cast
    apply sum_le_sum
    intro j hj
    by_cases hne : c.getD j 0 = 0
    · rw [hne]; simp
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hjs := hsupp j hj hne
    have hr := rest_le j hjs
    rw [sum_deltaTerm_eq_headQ, momentCap]
    have hrc : ((momentCapQ j - headQ (monoQ j) j 129 : ℚ) : ℝ) ≤ ((rQ j ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hr
    push_cast at hrc
    calc Real.sqrt ((momentCapQ j : ℝ) - (headQ (monoQ j) j 129 : ℝ))
        ≤ Real.sqrt ((rQ j : ℝ) ^ 2) := Real.sqrt_le_sqrt hrc
      _ = (rQ j : ℝ) := Real.sqrt_sq (by exact_mod_cast rQ_nonneg j)
  have h3 : 0 ≤ (∑ j ∈ range 11, |((c.getD j 0 : ℚ) : ℝ)| *
      Real.sqrt (momentCap j - ∑ e ∈ range (129 + 1), deltaTerm j e)) :=
    sum_nonneg fun j _ => by positivity
  have hfin' : ((headQ (fun j => c.getD j 0) 10 129 +
      (∑ j ∈ range 11, |c.getD j 0| * rQ j) ^ 2 : ℚ) : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hfin
  push_cast at hfin'
  calc DeltaPoly 10 (fun j => ((c.getD j 0 : ℚ) : ℝ))
      ≤ (headQ (fun j => c.getD j 0) 10 129 : ℝ) + (∑ j ∈ range 11, |((c.getD j 0 : ℚ) : ℝ)| *
          Real.sqrt (momentCap j - ∑ e ∈ range (129 + 1), deltaTerm j e)) ^ 2 := h1
    _ ≤ (headQ (fun j => c.getD j 0) 10 129 : ℝ) +
          ((∑ j ∈ range 11, |c.getD j 0| * rQ j : ℚ) : ℝ) ^ 2 := by
        gcongr
    _ ≤ cap := by push_cast; exact hfin'

end WG

open WG in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **Unconditional prefix, budget ten**: `Δ(P) ≤ 0.0010672513246`. -/
theorem deltaPoly_uncond10 (hB : ∀ j ∈ range 11, aU j ≠ 0 → DeltaK j ≤ momentCap j) :
    DeltaPoly 10 aU ≤ ((10672513246 / 10 ^ 13 : ℚ) : ℝ) :=
  deltaPoly_row uncondWitness _ (by decide +kernel) (by decide +kernel) (by decide +kernel) hB

open WG in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **GRH prefix, budget ten**: `Δ(P) ≤ 0.0003747807448`. -/
theorem deltaPoly_grhPrefix10 (hB : ∀ j ∈ range 11, aGP j ≠ 0 → DeltaK j ≤ momentCap j) :
    DeltaPoly 10 aGP ≤ ((3747807448 / 10 ^ 13 : ℚ) : ℝ) :=
  deltaPoly_row grhPrefixWitness _ (by decide +kernel) (by decide +kernel) (by decide +kernel) hB

open WG in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- **GRH dyadic window, budget ten**: `Δ(P) ≤ 0.0004215412609`. -/
theorem deltaPoly_grhWindow10 (hB : ∀ j ∈ range 11, aGW j ≠ 0 → DeltaK j ≤ momentCap j) :
    DeltaPoly 10 aGW ≤ ((4215412609 / 10 ^ 13 : ℚ) : ℝ) :=
  deltaPoly_row grhWindowWitness _ (by decide +kernel) (by decide +kernel) (by decide +kernel) hB

end

end Erdos10.Explicit.Signed
