import E5.GInput

/-!
# Theorem 6.14 (A‴): the error `E(a/q₀ + β) = Σ_{(n,q₀)=1} Λ(n) e(n(a/q₀+β)) − μ(q₀)/φ(q₀)·V(β)`

As a function of `β` it is the trigonometric polynomial `fA a = trig S (αc a)`. Its mean square over
the reduced `a ∈ [0, q₀]`, and that of its derivative, follow from Lemma 6.13:
`Σ_a |fA a β|² ≤ 8 q₀ M̃²`, `Σ_a |fA' a β|² ≤ 8 q₀ (4πx M̃)²`.
-/

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

section F

variable (q : ℕ) [NeZero q] (x : ℕ)

/-- the coefficients of `E` -/
noncomputable def αc (a : ℤ) (n : ℕ) : ℂ :=
  (if Nat.Coprime n q then ((vonMangoldt n : ℝ) : ℂ) * ee (a * n / q) else 0) -
    (moebius q : ℂ) / Nat.totient q

/-- `c_β(n) = Λ(n) e(nβ)` -/
noncomputable def cB (β : ℝ) (n : ℕ) : ℂ := ((vonMangoldt n : ℝ) : ℂ) * ee (n * β)

/-- `c'_β(n) = Λ(n) (2πin) e(nβ)` -/
noncomputable def cD (β : ℝ) (n : ℕ) : ℂ := ((vonMangoldt n : ℝ) : ℂ) * (2 * π * Complex.I * n) * ee (n * β)

/-- reduced `a ∈ [0, q]` -/
def Aq : Finset ℕ := (range (q + 1)).filter (fun a => Nat.Coprime a q)

lemma fA_eq (a : ℤ) (ha : Int.gcd a q = 1) (β : ℝ) :
    trig (Icc 1 x) (αc q a) β = Ea q (Icc 1 x) (cB β) a +
      (moebius q : ℂ) / Nat.totient q * (psiC (Icc 1 x) (cB β) (1 : DirichletCharacter ℂ q) -
        ∑ n ∈ Icc 1 x, ee (n * β)) := by
  have hd := decomp q (Icc 1 x) (cB β) a ha
  unfold trig αc
  simp_rw [sub_mul, sum_sub_distrib]
  have e1 : ∑ n ∈ Icc 1 x, (if Nat.Coprime n q then ((vonMangoldt n : ℝ) : ℂ) * ee (a * n / q) else 0) * ee (n * β) =
      ∑ n ∈ (Icc 1 x).filter (fun n => Nat.Coprime n q), cB β n * ee (a * n / q) := by
    rw [sum_filter]; apply sum_congr rfl; intro n _
    split_ifs <;> simp [cB]; ring
  rw [e1, hd, ← mul_sum]; ring

lemma fD_eq (a : ℤ) (ha : Int.gcd a q = 1) (β : ℝ) :
    trigD (Icc 1 x) (αc q a) β = Ea q (Icc 1 x) (cD β) a +
      (moebius q : ℂ) / Nat.totient q * (psiC (Icc 1 x) (cD β) (1 : DirichletCharacter ℂ q) -
        ∑ n ∈ Icc 1 x, (2 * π * Complex.I * n) * ee (n * β)) := by
  have hd := decomp q (Icc 1 x) (cD β) a ha
  unfold trigD αc
  simp_rw [sub_mul, sum_sub_distrib]
  have e1 : ∑ n ∈ Icc 1 x, (if Nat.Coprime n q then ((vonMangoldt n : ℝ) : ℂ) * ee (a * n / q) else 0) *
      (2 * π * Complex.I * n) * ee (n * β) =
      ∑ n ∈ (Icc 1 x).filter (fun n => Nat.Coprime n q), cD β n * ee (a * n / q) := by
    rw [sum_filter]; apply sum_congr rfl; intro n _
    split_ifs <;> simp [cD]; ring
  rw [e1, hd]
  have e2 : ∑ n ∈ Icc 1 x, (moebius q : ℂ) / Nat.totient q * (2 * π * Complex.I * n) * ee (n * β) =
      (moebius q : ℂ) / Nat.totient q * ∑ n ∈ Icc 1 x, (2 * π * Complex.I * n) * ee (n * β) := by
    rw [mul_sum]; apply sum_congr rfl; intro n _; ring
  rw [e2]; ring

lemma cst_norm_le : ‖(moebius q : ℂ) / Nat.totient q‖ ≤ 1 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := cst_le q hq
  simpa using this

lemma Ea_mod (S : Finset ℕ) (c : ℕ → ℂ) : Ea q S c (q : ℤ) = Ea q S c 0 := by
  unfold Ea
  apply sum_congr rfl; intro b _
  have hq : (q : ℝ) ≠ 0 := by have := NeZero.ne q; positivity
  rw [show ((q : ℤ) : ℝ) * b / q = ((b : ℤ) : ℝ) by push_cast; field_simp, ee_int]
  simp [ee_zero]

lemma meansq_E_all (S : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiC S c χ‖ ≤ M) :
    ∑ a ∈ range q, ‖Ea q S c a‖ ^ 2 ≤ q * M ^ 2 := by
  have h2 := parseval_mod q (Dev q S c) (Rq q) (fun b hb => (mem_range.1 (mem_filter.1 hb).1))
  have h3 : ∑ b ∈ Rq q, ‖Dev q S c b‖ ^ 2 ≤ M ^ 2 := by
    have := res_variance S c M hM0 hM
    rw [sum_units_eq q (fun z => ‖Cres S c z - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q‖ ^ 2)] at this
    exact this
  unfold Ea
  rw [h2]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- mean square over `a ∈ Aq` of a function `Ea + κ` with `|κ| ≤ M` -/
lemma meansq_sum (S : Finset ℕ) (c : ℕ → ℂ) (κ : ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiC S c χ‖ ≤ M) (hκ : ‖κ‖ ≤ M) :
    ∑ a ∈ Aq q, ‖Ea q S c a + κ‖ ^ 2 ≤ 8 * q * M ^ 2 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hall := meansq_E_all q S c M hM0 hM
  have hsq : ∀ a : ℕ, ‖Ea q S c a + κ‖ ^ 2 ≤ 2 * ‖Ea q S c a‖ ^ 2 + 2 * M ^ 2 := by
    intro a
    have h1 := norm_add_le (Ea q S c a) κ
    have h2 : ‖κ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ 2
    nlinarith [norm_nonneg (Ea q S c a + κ), norm_nonneg (Ea q S c a), norm_nonneg κ,
      sq_nonneg (‖Ea q S c a‖ - ‖κ‖)]
  have hA : Aq q ⊆ range (q + 1) := filter_subset _ _
  have hcard : ((Aq q).card : ℝ) ≤ q + 1 := by
    have := card_le_card hA; rw [card_range] at this; exact_mod_cast this
  have hE : ∑ a ∈ Aq q, ‖Ea q S c a‖ ^ 2 ≤ 2 * (q * M ^ 2) := by
    calc ∑ a ∈ Aq q, ‖Ea q S c a‖ ^ 2 ≤ ∑ a ∈ range (q + 1), ‖Ea q S c a‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
      _ = ∑ a ∈ range q, ‖Ea q S c a‖ ^ 2 + ‖Ea q S c (q : ℤ)‖ ^ 2 := by rw [sum_range_succ]
      _ ≤ q * M ^ 2 + q * M ^ 2 := by
          apply add_le_add hall
          rw [Ea_mod]
          have h0 : (0 : ℕ) ∈ range q := mem_range.2 (by omega)
          have := single_le_sum (f := fun a : ℕ => ‖Ea q S c (a : ℤ)‖ ^ 2) (fun _ _ => sq_nonneg _) h0
          simp only [Nat.cast_zero] at this
          exact this.trans hall
      _ = 2 * (q * M ^ 2) := by ring
  calc ∑ a ∈ Aq q, ‖Ea q S c a + κ‖ ^ 2 ≤ ∑ a ∈ Aq q, (2 * ‖Ea q S c a‖ ^ 2 + 2 * M ^ 2) := sum_le_sum fun a _ => hsq a
    _ = 2 * ∑ a ∈ Aq q, ‖Ea q S c a‖ ^ 2 + (Aq q).card * (2 * M ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * (q * M ^ 2)) + (q + 1) * (2 * M ^ 2) := by
        apply add_le_add (by linarith) (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ ≤ 8 * q * M ^ 2 := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        nlinarith [sq_nonneg M]

end F

end E5

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

open Classical in
/-- the twisted summand `(Λ(n)χ(n) − δ_χ) e(nβ)` -/
noncomputable def tw (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) (n : ℕ) : ℂ :=
  (((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0)) * ee (n * β)

open Classical in
/-- the hypothesis shape of `LemmaGchar` for a fixed constant -/
def GBound (C : ℝ) : Prop := ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x → ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ,
  ‖∑ n ∈ Icc 1 x, ((vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * ee (n * β) -
    (if χ = 1 then ∑ n ∈ Icc 1 x, ee (n * β) else 0)‖ ≤ C * √x * √(1 + |β| * x) * Real.log (q * x) ^ 2

/-- the unrestricted bound for a fixed constant gives the restricted one -/
theorem GBound.restricted {C : ℝ} (hC : GBound C) : TiltGBoundRestricted C :=
  fun x hx q hq hqx χ β _ => hC x hx q hq hqx χ β

lemma psi_cB_ne (q : ℕ) [NeZero q] (x : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (β : ℝ) :
    psiC (Icc 1 x) (cB β) χ = ∑ n ∈ Icc 1 x, tw q χ β n := by
  unfold psiC cB tw; apply sum_congr rfl; intro n _; rw [if_neg hχ]; ring

lemma psi_cB_one (q : ℕ) [NeZero q] (x : ℕ) (β : ℝ) :
    psiC (Icc 1 x) (cB β) (1 : DirichletCharacter ℂ q) - ∑ n ∈ Icc 1 x, ee (n * β) =
      ∑ n ∈ Icc 1 x, tw q 1 β n := by
  unfold psiC cB tw; rw [← sum_sub_distrib]; apply sum_congr rfl; intro n _; rw [if_pos rfl]; ring

lemma psi_cD_ne (q : ℕ) [NeZero q] (x : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (β : ℝ) :
    psiC (Icc 1 x) (cD β) χ = (2 * π * Complex.I) * ∑ n ∈ Icc 1 x, (n : ℂ) * tw q χ β n := by
  unfold psiC cD tw; rw [mul_sum]; apply sum_congr rfl; intro n _; rw [if_neg hχ]; ring

lemma psi_cD_one (q : ℕ) [NeZero q] (x : ℕ) (β : ℝ) :
    psiC (Icc 1 x) (cD β) (1 : DirichletCharacter ℂ q) - ∑ n ∈ Icc 1 x, (2 * π * Complex.I * n) * ee (n * β) =
      (2 * π * Complex.I) * ∑ n ∈ Icc 1 x, (n : ℂ) * tw q 1 β n := by
  unfold psiC cD tw; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro n _; rw [if_pos rfl]; ring

lemma norm_two_pi_I : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]; norm_num

/-- **Mean square of `E` over `a`** (Lemma 6.13 ⇒). -/
theorem meansq_fA (C : ℝ) (hC : TiltGBoundRestricted C) (x q : ℕ) [NeZero q] (hx : 2 ≤ x) (hqx : (q : ℝ) ≤ √x) (β : ℝ)
    (hβ : |β| * √(x : ℝ) ≤ 16) :
    ∑ a ∈ Aq q, ‖trig (Icc 1 x) (αc q a) β‖ ^ 2 ≤ 8 * q * Mt C x q β ^ 2 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hpt := fun χ m hm => partial_twisted C hC x q hx hq hqx χ β hβ m hm
  set κ := (moebius q : ℂ) / Nat.totient q * (psiC (Icc 1 x) (cB β) (1 : DirichletCharacter ℂ q) -
        ∑ n ∈ Icc 1 x, ee (n * β))
  have e : ∀ a ∈ Aq q, ‖trig (Icc 1 x) (αc q a) β‖ ^ 2 = ‖Ea q (Icc 1 x) (cB β) a + κ‖ ^ 2 := by
    intro a ha
    simp only [Aq, mem_filter] at ha
    rw [fA_eq q x a (by rw [Int.gcd_natCast_natCast]; exact ha.2) β]
  rw [sum_congr rfl e]
  apply meansq_sum q (Icc 1 x) (cB β) κ _ (Mt_nonneg C x q β)
  · intro χ hχ
    rw [psi_cB_ne q x χ hχ β]
    have := hpt χ x le_rfl
    simpa [tw] using this
  · simp only [κ]
    rw [norm_mul, psi_cB_one]
    calc _ ≤ 1 * ‖∑ n ∈ Icc 1 x, tw q 1 β n‖ :=
          mul_le_mul_of_nonneg_right (cst_norm_le q) (norm_nonneg _)
      _ ≤ Mt C x q β := by rw [one_mul]; simpa [tw] using hpt 1 x le_rfl

/-- **Mean square of `E'` over `a`** (Lemma 6.13 and partial summation ⇒). -/
theorem meansq_fD (C : ℝ) (hC : TiltGBoundRestricted C) (x q : ℕ) [NeZero q] (hx : 2 ≤ x) (hqx : (q : ℝ) ≤ √x) (β : ℝ)
    (hβ : |β| * √(x : ℝ) ≤ 16) :
    ∑ a ∈ Aq q, ‖trigD (Icc 1 x) (αc q a) β‖ ^ 2 ≤ 8 * q * (4 * π * x * Mt C x q β) ^ 2 := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hpt := fun χ m hm => partial_twisted C hC x q hx hq hqx χ β hβ m hm
  have hps : ∀ χ : DirichletCharacter ℂ q, ‖(2 * π * Complex.I) * ∑ n ∈ Icc 1 x, (n : ℂ) * tw q χ β n‖ ≤
      4 * π * x * Mt C x q β := by
    intro χ
    rw [norm_mul, norm_two_pi_I]
    have := partial_sum_bound (tw q χ β) x (Mt C x q β) (fun m hm => by simpa [tw] using hpt χ m hm)
    calc 2 * π * ‖∑ n ∈ Icc 1 x, (n : ℂ) * tw q χ β n‖ ≤ 2 * π * (2 * x * Mt C x q β) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * π * x * Mt C x q β := by ring
  set κ := (moebius q : ℂ) / Nat.totient q * (psiC (Icc 1 x) (cD β) (1 : DirichletCharacter ℂ q) -
        ∑ n ∈ Icc 1 x, (2 * π * Complex.I * n) * ee (n * β))
  have e : ∀ a ∈ Aq q, ‖trigD (Icc 1 x) (αc q a) β‖ ^ 2 = ‖Ea q (Icc 1 x) (cD β) a + κ‖ ^ 2 := by
    intro a ha
    simp only [Aq, mem_filter] at ha
    rw [fD_eq q x a (by rw [Int.gcd_natCast_natCast]; exact ha.2) β]
  rw [sum_congr rfl e]
  have hM0 : 0 ≤ 4 * π * x * Mt C x q β := by have := Mt_nonneg C x q β; positivity
  apply meansq_sum q (Icc 1 x) (cD β) κ _ hM0
  · intro χ hχ
    rw [psi_cD_ne q x χ hχ β]; exact hps χ
  · simp only [κ]
    rw [norm_mul, psi_cD_one]
    calc _ ≤ 1 * ‖(2 * π * Complex.I) * ∑ n ∈ Icc 1 x, (n : ℂ) * tw q 1 β n‖ :=
          mul_le_mul_of_nonneg_right (cst_norm_le q) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hps 1

end E5
