import E8.LowBlock

/-!
# Major-arc conductor energies (growing.tex, lines 111–121)

The arcs are parametrized by a reduced centre `a/q` and its Lebesgue coordinate `β`.
The high-set cutoff is inside each arc integral. The estimates only use the high-grid
fraction and the `L²` inputs for the smooth kernels and the Gauss coefficients.
-/

namespace E8.ConductorEnergy

open Finset MeasureTheory
open scoped BigOperators
open E8.LowBlock

set_option autoImplicit false

/-- The paper's average of the first `L` positive powers of two. -/
noncomputable def powerAverage (L : ℕ) (α : ℝ) : ℂ :=
  (∑ j ∈ range L, E5.ee ((2 : ℝ) ^ (j + 1) * α)) / (L : ℂ)

theorem continuous_powerAverage (L : ℕ) : Continuous (powerAverage L) := by
  unfold powerAverage E5.ee
  fun_prop

theorem continuous_Q₀ (H : ℕ) : Continuous (Q₀ H) := by
  unfold Q₀ E5.VN E5.ee
  fun_prop

/-- The parameters and the one high-grid input used by the low-block argument. -/
structure Major where
  Y : ℝ
  P : ℝ
  τ : ℝ
  C : ℝ
  H : ℕ
  L : ℕ
  Y_pos : 0 < Y
  P_small : 8 * P ≤ Y
  tau_le : τ ≤ 1 / 4
  C_ge : 1 ≤ C
  H_pos : 0 < H
  grid_fraction : ∀ (q : ℕ), 2 < q → (q : ℝ) ≤ P → ∀ (β : ℝ),
    |β| ≤ 2 * P / ((q : ℝ) * Y) → 1 < oddPart q →
    ((Finset.filter (fun a : ℕ => 1 - 1 / 350 ≤ ‖powerAverage L ((a : ℝ) / q + β)‖)
      (range q)).card : ℝ) / (q : ℝ) ≤ C * (oddPart q : ℝ) ^ (-(1 - τ))

namespace Major

variable (A : Major)

noncomputable def denoms : Finset ℕ := Icc 3 ⌊A.P⌋₊

def reduced (q : ℕ) : Finset ℕ := (range q).filter (fun a => Nat.Coprime a q)

noncomputable def radius (q : ℕ) : ℝ := 2 * A.P / ((q : ℝ) * A.Y)

noncomputable def window (q : ℕ) : Set ℝ := Set.Icc (-A.radius q) (A.radius q)

/-- The high-set cutoff of one numerator, in `β` coordinates. -/
def gate (q a : ℕ) : Set ℝ := {β | 1 - 1 / 350 ≤ ‖powerAverage A.L ((a : ℝ) / q + β)‖}

theorem measurableSet_gate (q a : ℕ) : MeasurableSet (A.gate q a) := by
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const ((continuous_powerAverage A.L).comp (continuous_const.add continuous_id)).norm

noncomputable def good (q : ℕ) (β : ℝ) : Finset ℕ := by
  classical
  exact (reduced q).filter (fun a => β ∈ A.gate q a)

noncomputable def scale : ℝ := Real.sqrt (3 * A.C) * (A.H : ℝ) ^ (-(1 / 4 : ℝ))

noncomputable def s : ℝ := (1 - A.τ) / 2

theorem s_ge : 3 / 8 ≤ A.s := by unfold s; linarith [A.tau_le]

theorem scale_nonneg : 0 ≤ A.scale := by unfold scale; positivity

theorem q_bounds {q : ℕ} (hq : q ∈ A.denoms) : 2 < q ∧ (q : ℝ) ≤ A.P := by
  obtain ⟨hq1, hq2⟩ := mem_Icc.mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hP : 0 ≤ A.P := by
    by_contra! hp
    rw [Nat.floor_of_nonpos hp.le] at hq2
    omega
  exact ⟨by omega, (show (q : ℝ) ≤ ⌊A.P⌋₊ by exact_mod_cast hq2).trans (Nat.floor_le hP)⟩

/-- A beta-slice of the Lebesgue energy, summed over reduced numerators. -/
noncomputable def slice (q : ℕ) (T : ℕ → ℝ → ℂ) : ℝ :=
  ∫ β in A.window q, ∑ a ∈ reduced q, (A.gate q a).indicator (fun x => ‖T a x‖ ^ 2) β

/-- The major-arc energy away from the parity centres. Each summand is a translated
arc integral; a disjoint-arc union may be represented by this finite sum. -/
noncomputable def energy (T : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ A.denoms, A.slice q (T q)

theorem good_sum_bound {q : ℕ} (hq : q ∈ A.denoms) {β : ℝ} (hβ : β ∈ A.window q) :
    ∑ a ∈ A.good q β, ‖Q₀ A.H ((a : ℝ) / q + β)‖ ^ 2 ≤
      (q : ℝ) * A.scale * (oddPart q : ℝ) ^ (-A.s) := by
  classical
  obtain ⟨hq2, hqP⟩ := A.q_bounds hq
  have hqR : (0 : ℝ) < q := by positivity
  have hβ' : |β| ≤ 2 * A.P / ((q : ℝ) * A.Y) := abs_le.mpr hβ
  have hsub : A.good q β ⊆ range q := (filter_subset _ _).trans (filter_subset _ _)
  have hred : ∀ a ∈ A.good q β, Nat.Coprime a q := by
    intro a ha
    exact (mem_filter.mp (mem_filter.mp ha).1).2
  have hf : 1 < oddPart q → (↑(A.good q β).card : ℝ) / q ≤ A.C * (oddPart q : ℝ) ^ (-(1 - A.τ)) := by
    intro hd
    refine le_trans (div_le_div_of_nonneg_right ?_ hqR.le) (A.grid_fraction q hq2 hqP β hβ' hd)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨hr, hg⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1, hg⟩
  have h := lowBlock_majorArc A.H_pos hq2 A.Y_pos A.P_small hβ' A.C_ge _ hsub hred hf
  have he : -(1 - A.τ) / 2 = -A.s := by unfold s; ring
  have h' := (div_le_iff₀ hqR).mp h
  unfold scale
  rw [he] at h'
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h'

end Major

/-- Plancherel input for an individual smooth kernel, with its quantitative bound. -/
structure KernelL2 (F : ℝ → ℂ) (K : ℝ) : Prop where
  measurable : AEStronglyMeasurable F volume
  integrable_sq : Integrable (fun β => ‖F β‖ ^ 2) volume
  integral_le : (∫ β : ℝ, ‖F β‖ ^ 2) ≤ K

/-- The integrand of the major-arc formula after inserting the low block. -/
noncomputable def packet (H : ℕ) (g : ℕ → ℕ → ℂ) (F : ℝ → ℂ)
    (q a : ℕ) (β : ℝ) : ℂ := g q a * Q₀ H ((a : ℝ) / q + β) * F β

theorem packet_measurable {F : ℝ → ℂ} {K : ℝ} (hF : KernelL2 F K)
    (H : ℕ) (g : ℕ → ℕ → ℂ) (q a : ℕ) :
    AEStronglyMeasurable (packet H g F q a) volume := by
  exact (continuous_const.mul ((continuous_Q₀ H).comp (continuous_const.add continuous_id))).aestronglyMeasurable.mul hF.measurable

theorem packet_sq_integrable {F : ℝ → ℂ} {K : ℝ} (hF : KernelL2 F K)
    (H : ℕ) (g : ℕ → ℕ → ℂ) (q a : ℕ) :
    Integrable (fun β => ‖packet H g F q a β‖ ^ 2) volume := by
  apply (hF.integrable_sq.const_mul (‖g q a‖ ^ 2)).mono'
  · exact (packet_measurable hF H g q a).norm.pow 2
  · filter_upwards with β
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold packet
    simp only [norm_mul, mul_pow]
    have h : ‖Q₀ H ((a : ℝ) / q + β)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_Q₀_le_one H ((a : ℝ) / q + β)) 2
    calc
      _ ≤ ‖g q a‖ ^ 2 * 1 * ‖F β‖ ^ 2 := by gcongr
      _ = _ := by ring

/-- Quantitative integral for one denominator, from the pointwise low-block estimate. -/
theorem packet_slice_le (A : Major) {q : ℕ} (hq : q ∈ A.denoms) {F : ℝ → ℂ} {K : ℝ}
    (hF : KernelL2 F K) (g : ℕ → ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ a ∈ Major.reduced q, ‖g q a‖ ^ 2 ≤ D) :
    A.slice q (packet A.H g F q) ≤ A.scale * ((q : ℝ) * D * (oddPart q : ℝ) ^ (-A.s)) * K := by
  classical
  let M : ℝ := A.scale * ((q : ℝ) * D * (oddPart q : ℝ) ^ (-A.s))
  have hM : 0 ≤ M := by dsimp [M]; exact mul_nonneg A.scale_nonneg (by positivity)
  have hpt (β : ℝ) (hβ : β ∈ A.window q) :
      (∑ a ∈ Major.reduced q, (A.gate q a).indicator (fun x => ‖packet A.H g F q a x‖ ^ 2) β) ≤
      M * ‖F β‖ ^ 2 := by
    have hselect : (∑ a ∈ Major.reduced q, (A.gate q a).indicator (fun x => ‖packet A.H g F q a x‖ ^ 2) β) =
        ∑ a ∈ A.good q β, ‖packet A.H g F q a β‖ ^ 2 := by
      simp [Major.good, sum_filter, Set.indicator_apply]
    rw [hselect]
    calc
      _ ≤ ∑ a ∈ A.good q β, (D * ‖Q₀ A.H ((a : ℝ) / q + β)‖ ^ 2) * ‖F β‖ ^ 2 := by
        apply sum_le_sum
        intro a ha
        unfold packet
        simp only [norm_mul, mul_pow]
        gcongr
        exact hg a (mem_filter.mp ha).1
      _ = D * (∑ a ∈ A.good q β, ‖Q₀ A.H ((a : ℝ) / q + β)‖ ^ 2) * ‖F β‖ ^ 2 := by
        rw [← sum_mul, ← mul_sum]
      _ ≤ D * ((q : ℝ) * A.scale * (oddPart q : ℝ) ^ (-A.s)) * ‖F β‖ ^ 2 := by
        gcongr
        exact A.good_sum_bound hq hβ
      _ = _ := by unfold M; ring
  unfold Major.slice
  calc
    _ ≤ ∫ β in A.window q, M * ‖F β‖ ^ 2 := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun β => sum_nonneg (fun a _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
      · exact (hF.integrable_sq.const_mul M).restrict
      · filter_upwards [ae_restrict_mem (μ := volume) (s := A.window q) measurableSet_Icc] with β hβ
        exact hpt β hβ
    _ = M * ∫ β in A.window q, ‖F β‖ ^ 2 := integral_const_mul _ _
    _ ≤ M * ∫ β : ℝ, ‖F β‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hF.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))) hM
    _ ≤ _ := mul_le_mul_of_nonneg_left hF.integral_le hM

/-- If the coefficient vanishes on all reduced numerators, this arc energy is zero. -/
theorem packet_slice_zero (A : Major) (q : ℕ) {F : ℝ → ℂ} (g : ℕ → ℕ → ℂ)
    (hg : ∀ a ∈ Major.reduced q, g q a = 0) : A.slice q (packet A.H g F q) = 0 := by
  unfold Major.slice
  calc
    _ = ∫ _β in A.window q, (0 : ℝ) := by
      apply integral_congr_ae
      apply ae_of_all
      intro β
      apply sum_eq_zero
      intro a ha
      simp [packet, hg a ha]
    _ = 0 := by simp

/-- The actual principal coefficient of the explicit formula. -/
noncomputable def principalCoeff (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)

/-- Principal terms on the non-parity arcs (lines 111–115), with `K` the
Plancherel bound for `I`. -/
theorem principal_energy_le (A : Major) {I : ℝ → ℂ} {K : ℝ} (hI : KernelL2 I K) :
    A.energy (packet A.H (fun q _ => principalCoeff q) I) ≤
      A.scale * (∑' q, principalWeight A.s q) * K := by
  unfold Major.energy
  have hpoint : ∀ q ∈ A.denoms, A.slice q (packet A.H (fun q _ => principalCoeff q) I q) ≤
      A.scale * principalWeight A.s q * K := by
    intro q hq
    have hqpos : 0 < q := by have := (A.q_bounds hq).1; omega
    by_cases hsf : Squarefree q
    · rw [principalWeight, ite_eq_left ⟨hqpos, hsf⟩]
      have hD : 0 ≤ (Nat.totient q : ℝ)⁻¹ ^ 2 := sq_nonneg _
      have h := packet_slice_le A hq hI (fun q _ => principalCoeff q) hD (fun _ _ => ?_)
      · simpa only [div_eq_mul_inv, inv_pow] using h
      · rw [principalCoeff, norm_div, Complex.norm_natCast, div_eq_mul_inv]
        have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
        apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by positivity)) _ 2
        simpa using mul_le_mul_of_nonneg_right hmu (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ Nat.totient q))
    · rw [principalWeight, ite_eq_right (fun h => hsf h.2), mul_zero, zero_mul]
      exact le_of_eq (packet_slice_zero A q _ (fun _ _ => by
        simp [principalCoeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]))
  have hK : 0 ≤ K := (integral_nonneg (fun _ => sq_nonneg _)).trans hI.integral_le
  calc
    _ ≤ ∑ q ∈ A.denoms, A.scale * principalWeight A.s q * K := sum_le_sum hpoint
    _ = A.scale * (∑ q ∈ A.denoms, principalWeight A.s q) * K := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((principalWeight_summable A.s_ge).sum_le_tsum A.denoms (fun q _ => principalWeight_nonneg A.s q))
      A.scale_nonneg) hK

/-- Arithmetic support of the nonvanishing induced Gauss coefficient. -/
def gaussSupport (r q : ℕ) : Prop :=
  ∃ m : ℕ, q = r * m ∧ Squarefree m ∧ r.Coprime m

/-- Exact-formula input for a single zero of conductor `r`. The coefficient
includes the character at the numerator and the factor `1/φ(q)`. -/
structure GaussBound (r : ℕ) (g : ℕ → ℕ → ℂ) : Prop where
  vanishes : ∀ q a, a ∈ Major.reduced q → ¬ gaussSupport r q → g q a = 0
  norm_sq_le : ∀ q a, a ∈ Major.reduced q → gaussSupport r q →
    ‖g q a‖ ^ 2 ≤ (r : ℝ) / (Nat.totient q : ℝ) ^ 2

/-- One zero on all non-parity arcs (lines 117–121). The constant `B` depends
only on the exponent from the high-grid bound, not the conductor or kernel. -/
theorem zero_energy_le_of_arithmetic (A : Major) (B : ℝ) (hBsum :
    ∀ (r : ℕ), 0 < r → ∀ (G : Finset ℕ), (∀ m∈G, Squarefree m ∧ r.Coprime m) →
      (∑ m ∈ G, (r : ℝ) * (r * m : ℕ) / (Nat.totient (r * m) : ℝ)^2 *
        (oddPart (r*m):ℝ)^(-A.s)) ≤ B)
    (r : ℕ) (hr : 0<r) (g : ℕ→ℕ→ℂ) (hg : GaussBound r g)
    (F : ℝ→ℂ) (K : ℝ) (hF : KernelL2 F K) :
    A.energy (packet A.H g F) ≤ A.scale * B * K := by
  classical
  let G := A.denoms.filter (gaussSupport r)
  let M := G.image (fun q => q / r)
  have hG (q : ℕ) (hq : q ∈ G) : r * (q / r) = q ∧ Squarefree (q / r) ∧ r.Coprime (q / r) := by
    obtain ⟨m, rfl, hm, hcop⟩ := (mem_filter.mp hq).2
    rw [Nat.mul_div_cancel_left _ hr]
    exact ⟨rfl, hm, hcop⟩
  have hM (m : ℕ) (hm : m ∈ M) : Squarefree m ∧ r.Coprime m := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    exact (hG q hq).2
  have hsupport : A.energy (packet A.H g F) = ∑ q ∈ G, A.slice q (packet A.H g F q) := by
    dsimp only [G]
    rw [Major.energy, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : gaussSupport r q
    · simp [hq]
    · simp only [hq, ite_false]
      exact packet_slice_zero A q g (fun a ha => hg.vanishes q a ha hq)
  have hbnd (q : ℕ) (hq : q ∈ G) :
      A.slice q (packet A.H g F q) ≤
        A.scale * ((r : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-A.s)) * K := by
    obtain ⟨hqD, hqG⟩ := mem_filter.mp hq
    refine (packet_slice_le A hqD hF g (by positivity) (fun a ha => hg.norm_sq_le q a ha hqG)).trans_eq ?_
    ring
  have hweights : (∑ q ∈ G, (r : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-A.s)) =
      ∑ m ∈ M, (r : ℝ) * (r * m : ℕ) / (Nat.totient (r * m) : ℝ) ^ 2 * (oddPart (r * m) : ℝ) ^ (-A.s) := by
    symm
    dsimp only [M]
    rw [sum_image]
    · exact sum_congr rfl (fun q hq => by rw [(hG q hq).1])
    · intro q hq q' hq' he
      change q / r = q' / r at he
      exact (hG q hq).1.symm.trans ((congrArg (fun x : ℕ => r * x) he).trans (hG q' hq').1)
  have hK : 0 ≤ K := (integral_nonneg (fun _ => sq_nonneg _)).trans hF.integral_le
  calc
    _ = ∑ q ∈ G, A.slice q (packet A.H g F q) := hsupport
    _ ≤ ∑ q ∈ G, A.scale * ((r : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-A.s)) * K := sum_le_sum hbnd
    _ = A.scale * (∑ q ∈ G, (r : ℝ) * (q : ℝ) / (Nat.totient q : ℝ) ^ 2 * (oddPart q : ℝ) ^ (-A.s)) * K := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hweights.trans_le (hBsum r hr M hM)) A.scale_nonneg) hK

theorem zero_energy_le_uniform (A : Major) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℕ), 0 < r → ∀ (g : ℕ → ℕ → ℂ), GaussBound r g →
      ∀ (F : ℝ → ℂ) (K : ℝ), KernelL2 F K →
      A.energy (packet A.H g F) ≤ A.scale * B * K := by
  obtain ⟨B,hB,hBsum⟩ := zero_conductor_sum_le_uniform A.s_ge
  exact ⟨B,hB,zero_energy_le_of_arithmetic A B hBsum⟩

private theorem norm_sum_sq_le_weighted {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i‖ ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, ‖z i‖ ^ 2 / w i := by
  by_cases hS : S.Nonempty
  · have hwSum : 0 < ∑ i ∈ S, w i := sum_pos hw hS
    have h := (div_le_iff₀ hwSum).mp (sq_sum_div_le_sum_sq_div S (fun i => ‖z i‖) hw)
    calc
      _ ≤ (∑ i ∈ S, ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ _ := by simpa only [mul_comm] using h
  · simp [not_nonempty_iff_eq_empty.mp hS]

private theorem weighted_norm_sq_sum_integrable {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (f : ι → ℝ → ℂ)
    (hm : ∀ i ∈ S, AEStronglyMeasurable (f i) volume)
    (hI : ∀ i ∈ S, Integrable (fun β => ‖f i β‖ ^ 2) volume) :
    Integrable (fun β => ‖∑ i ∈ S, f i β‖ ^ 2) volume := by
  have hmaj : Integrable (fun β : ℝ => (∑ i ∈ S, w i) * ∑ i ∈ S, ‖f i β‖ ^ 2 / w i) volume :=
    (integrable_finsetSum S (fun i hi => (hI i hi).div_const (w i))).const_mul _
  refine hmaj.mono' ((S.aestronglyMeasurable_fun_sum hm).norm.pow 2) ?_
  filter_upwards with β
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sum_sq_le_weighted S w hw (fun i => f i β)

private theorem slice_sum_le_weighted (A : Major) (q : ℕ) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (T : ι → ℕ → ℝ → ℂ)
    (hTm : ∀ i ∈ S, ∀ a ∈ Major.reduced q, AEStronglyMeasurable (T i a) volume)
    (hT : ∀ i ∈ S, ∀ a ∈ Major.reduced q, Integrable (fun β => ‖T i a β‖ ^ 2) volume) :
    A.slice q (fun a β => ∑ i ∈ S, T i a β) ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, A.slice q (T i) / w i := by
  classical
  let W := ∑ i ∈ S, w i
  let j (i : ι) (a : ℕ) (β : ℝ) := (A.gate q a).indicator (fun x => ‖T i a x‖ ^ 2) β / w i
  have hj (i : ι) (hi : i ∈ S) (a : ℕ) (ha : a ∈ Major.reduced q) :
      Integrable (j i a) (volume.restrict (A.window q)) :=
    (((hT i hi a ha).indicator (A.measurableSet_gate q a)).div_const (w i)).restrict
  have hjSum (i : ι) (hi : i ∈ S) :
      Integrable (fun β => ∑ a ∈ Major.reduced q, j i a β) (volume.restrict (A.window q)) :=
    integrable_finsetSum _ (fun a ha => hj i hi a ha)
  have hpt (β : ℝ) :
      (∑ a ∈ Major.reduced q, (A.gate q a).indicator (fun x => ‖∑ i ∈ S, T i a x‖ ^ 2) β) ≤
        W * ∑ i ∈ S, ∑ a ∈ Major.reduced q, j i a β := by
    calc
      _ ≤ ∑ a ∈ Major.reduced q, W * ∑ i ∈ S, j i a β := by
        apply sum_le_sum
        intro a _
        by_cases hβ : β ∈ A.gate q a
        · simpa [j, hβ, W] using norm_sum_sq_le_weighted S w hw (fun i => T i a β)
        · simp [j, hβ]
      _ = _ := by rw [← mul_sum, sum_comm]
  have hlhs : Integrable (fun β => ∑ a ∈ Major.reduced q,
      (A.gate q a).indicator (fun x => ‖∑ i ∈ S, T i a x‖ ^ 2) β) (volume.restrict (A.window q)) := by
    apply integrable_finsetSum
    intro a ha
    exact ((weighted_norm_sq_sum_integrable S w hw (fun i => T i a)
      (fun i hi => hTm i hi a ha) (fun i hi => hT i hi a ha)).indicator (A.measurableSet_gate q a)).restrict
  unfold Major.slice
  calc
    _ ≤ ∫ β in A.window q, W * ∑ i ∈ S, ∑ a ∈ Major.reduced q, j i a β := by
      exact integral_mono_ae hlhs ((integrable_finsetSum S (fun i hi => hjSum i hi)).const_mul W)
        (ae_of_all _ hpt)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum S (fun i hi => hjSum i hi)]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold j
      simp_rw [← sum_div]
      rw [integral_div]

/-- Weighted Cauchy–Schwarz is the finite-sum `L²` step; it needs no assumptions
about disjoint supports of different zeros on the same arc. -/
theorem energy_sum_le_weighted (A : Major) {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (T : ι → ℕ → ℕ → ℝ → ℂ)
    (hTm : ∀ i ∈ S, ∀ q ∈ A.denoms, ∀ a ∈ Major.reduced q,
      AEStronglyMeasurable (T i q a) volume)
    (hT : ∀ i ∈ S, ∀ q ∈ A.denoms, ∀ a ∈ Major.reduced q,
      Integrable (fun β => ‖T i q a β‖ ^ 2) volume) :
    A.energy (fun q a β => ∑ i ∈ S, T i q a β) ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, A.energy (T i) / w i := by
  unfold Major.energy
  calc
    _ ≤ ∑ q ∈ A.denoms, (∑ i ∈ S, w i) * ∑ i ∈ S, A.slice q (T i q) / w i := by
      apply sum_le_sum
      intro q hq
      exact slice_sum_le_weighted A q S w hw (fun i => T i q) (fun i hi => hTm i hi q hq)
        (fun i hi => hT i hi q hq)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl (fun i _ => (sum_div _ _ _).symm)

/-- Combined zero bound with any positive weights certifying the kernel energies.
For densities `w ρ = Y^(σρ-1)` and kernel constant `K₀ * Y`, this gives the
`O(Y H₀^(-1/4))` estimate once the density sum is bounded. -/
theorem zero_family_energy_of_single (A : Major) (B : ℝ)
    (hBpacket : ∀ (r : ℕ), 0 < r → ∀ (g : ℕ → ℕ → ℂ), GaussBound r g →
      ∀ (F : ℝ→ℂ) (K : ℝ), KernelL2 F K →
      A.energy (packet A.H g F) ≤ A.scale*B*K)
    {ι : Type} (S : Finset ι) (w : ι → ℝ) (K : ℝ) (hK : 0≤K)
    (hw : ∀ i∈S, 0<w i) (r : ι→ℕ) (g : ι→ℕ→ℕ→ℂ) (F : ι→ℝ→ℂ)
    (h : ∀ i ∈ S, 0 < r i ∧ GaussBound (r i) (g i) ∧ KernelL2 (F i) (K * (w i) ^ 2)) :
    A.energy (fun q a β => ∑ i ∈ S, packet A.H (g i) (F i) q a β) ≤
        A.scale * B * K * (∑ i ∈ S, w i) ^ 2 := by
  have hsum : 0 ≤ ∑ i ∈ S, w i := sum_nonneg (fun i hi => (hw i hi).le)
  have hterm (i : _) (hi : i ∈ S) : A.energy (packet A.H (g i) (F i)) / w i ≤ A.scale * B * K * w i := by
    obtain ⟨hr, hg, hF⟩ := h i hi
    apply (div_le_iff₀ (hw i hi)).mpr
    refine (hBpacket (r i) hr (g i) hg (F i) _ hF).trans_eq ?_
    ring
  calc
    _ ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, A.energy (packet A.H (g i) (F i)) / w i :=
      energy_sum_le_weighted A S w hw _
        (fun i hi q _ a _ => packet_measurable (h i hi).2.2 A.H (g i) q a)
        (fun i hi q _ a _ => packet_sq_integrable (h i hi).2.2 A.H (g i) q a)
    _ ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, A.scale * B * K * w i :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) hsum
    _ = _ := by rw [← mul_sum]; ring

theorem zero_family_energy_le (A : Major) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type} (S : Finset ι) (w : ι → ℝ) (K : ℝ), 0 ≤ K →
      (∀ i ∈ S, 0 < w i) → ∀ (r : ι → ℕ) (g : ι → ℕ → ℕ → ℂ) (F : ι → ℝ → ℂ),
      (∀ i ∈ S, 0 < r i ∧ GaussBound (r i) (g i) ∧ KernelL2 (F i) (K * (w i) ^ 2)) →
      A.energy (fun q a β => ∑ i ∈ S, packet A.H (g i) (F i) q a β) ≤
        A.scale * B * K * (∑ i ∈ S, w i) ^ 2 := by
  obtain ⟨B,hB,hBpacket⟩ := zero_energy_le_uniform A
  exact ⟨B,hB,zero_family_energy_of_single A B hBpacket⟩

/-- Lines 117–121 with their actual exponents and log-free density input. The
kernel energies are bounded by `K₀ Y^(2σρ-1)` and the density sum by `D`. -/
theorem zero_family_density_energy_of_single (A : Major) (B : ℝ) (hB : 0≤B)
    (hBpacket : ∀ r : ℕ, 0<r → ∀ g : ℕ→ℕ→ℂ, GaussBound r g →
      ∀ (F : ℝ→ℂ) (K : ℝ), KernelL2 F K → A.energy (packet A.H g F) ≤ A.scale*B*K)
    {ι : Type} (S : Finset ι) (σ : ι→ℝ) (K₀ D : ℝ) (hK₀ : 0≤K₀)
    (hD : (∑ i ∈ S, A.Y ^ (σ i - 1)) ≤ D)
    (r : ι→ℕ) (g : ι→ℕ→ℕ→ℂ) (F : ι→ℝ→ℂ)
    (h : ∀ i ∈ S, 0 < r i ∧ GaussBound (r i) (g i) ∧ KernelL2 (F i) (K₀ * A.Y ^ (2 * σ i - 1))) :
    A.energy (fun q a β => ∑ i ∈ S, packet A.H (g i) (F i) q a β) ≤
      A.scale * B * K₀ * A.Y * D ^ 2 := by
  have hbnd := zero_family_energy_of_single A B hBpacket (ι := ι)
  let w := fun i => A.Y ^ (σ i - 1)
  have hw (i : _) (_ : i ∈ S) : 0 < w i := Real.rpow_pos_of_pos A.Y_pos _
  have hK : 0 ≤ K₀ * A.Y := mul_nonneg hK₀ A.Y_pos.le
  have hinput (i : _) (hi : i ∈ S) : 0 < r i ∧ GaussBound (r i) (g i) ∧
      KernelL2 (F i) ((K₀ * A.Y) * (w i) ^ 2) := by
    have he : (K₀ * A.Y) * (w i) ^ 2 = K₀ * A.Y ^ (2 * σ i - 1) := by
      have hpow : (w i) ^ 2 = A.Y ^ ((σ i - 1) * 2 : ℝ) := by
        simpa only [w, Nat.cast_ofNat] using (Real.rpow_mul_natCast A.Y_pos.le (σ i - 1) 2).symm
      have hy : A.Y * A.Y ^ ((σ i - 1) * 2 : ℝ) = A.Y ^ (2 * σ i - 1) := by
        calc
          _ = A.Y ^ (1 : ℝ) * A.Y ^ ((σ i - 1) * 2 : ℝ) := by rw [Real.rpow_one]
          _ = A.Y ^ (1 + (σ i - 1) * 2 : ℝ) := (Real.rpow_add A.Y_pos _ _).symm
          _ = _ := by congr 1; ring
      rw [hpow, mul_assoc, hy]
    rw [he]
    exact h i hi
  refine (hbnd S w (K₀ * A.Y) hK hw r g F hinput).trans ?_
  rw [← mul_assoc (A.scale * B) K₀ A.Y]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hD _) ?_
  · exact sum_nonneg (fun i hi => (hw i hi).le)
  · exact mul_nonneg (mul_nonneg (mul_nonneg A.scale_nonneg hB) hK₀) A.Y_pos.le

theorem zero_family_density_energy_le (A : Major) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type} (S : Finset ι) (σ : ι → ℝ) (K₀ D : ℝ),
      0 ≤ K₀ → (∑ i ∈ S, A.Y ^ (σ i - 1)) ≤ D →
      ∀ (r : ι → ℕ) (g : ι → ℕ → ℕ → ℂ) (F : ι → ℝ → ℂ),
      (∀ i ∈ S, 0 < r i ∧ GaussBound (r i) (g i) ∧ KernelL2 (F i) (K₀ * A.Y ^ (2 * σ i - 1))) →
      A.energy (fun q a β => ∑ i ∈ S, packet A.H (g i) (F i) q a β) ≤
        A.scale * B * K₀ * A.Y * D ^ 2 := by
  obtain ⟨B,hB,hSingle⟩ := zero_energy_le_uniform A
  exact ⟨B,hB,zero_family_density_energy_of_single A B hB hSingle⟩

end E8.ConductorEnergy
