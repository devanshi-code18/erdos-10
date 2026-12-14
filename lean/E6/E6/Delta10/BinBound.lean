import E6.Delta10.LargeSieve
import E6.Delta10.Jensen

/-!
# The large sieve over a dyadic range of moduli

For a range of odd moduli `e ∈ (u, 2u]`, the fractions `m/e` (`m` coprime to `e`) are
`1/(4u²)`-separated on the circle. Writing `V_b(x)^K = ∑_n c_n e(n x)` with `c_n = b^{-K}·#{Σ 2^{a_i} = n}`,
the large sieve gives
`∑_{e} c_e ∑_{m} |V_b(m/e)|^{2K} ≤ C (4u² + π N) D_K(b) / b^{2K}`, `N = K 2^{b-1}`,
where `D_K(b)` counts pairs of `K`-tuples of exponents in `[0, b)` with equal sums of powers of two
and `C` bounds `c_e`.
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- `V_b(x) = b⁻¹ ∑_{j<b} e(2^j x)`. -/
noncomputable def Vr (b : ℕ) (x : ℝ) : ℂ := (b : ℂ)⁻¹ * ∑ j ∈ range b, ex (2 ^ j * x)

lemma ee_natCast (e : ℕ) [NeZero e] (k : ℕ) : ee e (k : ZMod e) = ex ((k : ℝ) / e) := by
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  unfold ee
  rw [ZMod.val_natCast]
  have hk : ((k : ℝ) / e) = ((k % e : ℕ) : ℝ) / e + (((k / e : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    have := Nat.div_add_mod k e
    have hk' : (k : ℝ) = e * (k / e : ℕ) + (k % e : ℕ) := by exact_mod_cast this.symm
    rw [hk']; field_simp; ring
  rw [hk, ex_add, ex_int, mul_one]
  unfold ex; congr 1; push_cast; ring

lemma Vb_eq_Vr (e b m : ℕ) [NeZero e] : Vb e b (m : ZMod e) = Vr b ((m : ℝ) / e) := by
  unfold Vb Vr
  refine congrArg (fun z => (b : ℂ)⁻¹ * z) (sum_congr rfl (fun j _ => ?_))
  have : (m : ZMod e) * 2 ^ j = ((m * 2 ^ j : ℕ) : ZMod e) := by push_cast; ring
  rw [this, ee_natCast]
  exact congrArg ex (by push_cast; ring)

/-- `#{a ∈ [0, b)^K : ∑ 2^{a_i} = n}`. -/
def cnt (K b n : ℕ) : ℕ := (univ.filter (fun a : Fin K → Fin b => ∑ i, 2 ^ (a i : ℕ) = n)).card

/-- `D_K(b) = #{(a, a') ∈ ([0, b)^K)² : ∑ 2^{a_i} = ∑ 2^{a'_i}}`. -/
def DK (K b : ℕ) : ℕ :=
  (univ.filter (fun p : (Fin K → Fin b) × (Fin K → Fin b) =>
    ∑ i, 2 ^ (p.1 i : ℕ) = ∑ i, 2 ^ (p.2 i : ℕ))).card

lemma sum_two_pow_le (K b : ℕ) (a : Fin K → Fin b) : ∑ i, 2 ^ (a i : ℕ) ≤ K * 2 ^ (b - 1) := by
  calc ∑ i, 2 ^ (a i : ℕ) ≤ ∑ _i : Fin K, 2 ^ (b - 1) :=
        sum_le_sum (fun i _ => Nat.pow_le_pow_right (by norm_num) (by have := (a i).isLt; omega))
    _ = K * 2 ^ (b - 1) := by simp

/-- The coefficients of `V_b^K`. -/
noncomputable def vcoef (K b : ℕ) (n : ℕ) : ℂ := ((b : ℂ) ^ K)⁻¹ * (cnt K b n : ℂ)

lemma ex_sum {ι : Type*} (s : Finset ι) (y : ι → ℝ) : ex (∑ i ∈ s, y i) = ∏ i ∈ s, ex (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ex_add, ih]

lemma Vr_pow_eq (K b : ℕ) (x : ℝ) : Vr b x ^ K = fP (K * 2 ^ (b - 1)) (vcoef K b) x := by
  unfold Vr fP vcoef
  rw [mul_pow, inv_pow]
  have h1 : (∑ j ∈ range b, ex (2 ^ j * x)) ^ K
      = ∑ a : Fin K → Fin b, ex ((∑ i, 2 ^ (a i : ℕ) : ℕ) * x) := by
    rw [Finset.sum_range (fun j => ex (2 ^ j * x)), ← Fin.prod_const, Finset.prod_univ_sum,
      Fintype.piFinset_univ]
    refine Fintype.sum_congr _ _ (fun a => ?_)
    rw [← ex_sum]; congr 1; push_cast; rw [sum_mul]
  have h2 : ∑ a : Fin K → Fin b, ex ((∑ i, 2 ^ (a i : ℕ) : ℕ) * x)
      = ∑ n ∈ range (K * 2 ^ (b - 1) + 1), (cnt K b n : ℂ) * ex (n * x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (K * 2 ^ (b - 1) + 1))
      (g := fun a : Fin K → Fin b => ∑ i, 2 ^ (a i : ℕ))
      (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (sum_two_pow_le K b a)))]
    refine sum_congr rfl (fun n _ => ?_)
    rw [sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])]
    rw [sum_const, nsmul_eq_mul, cnt]
  rw [h1, h2, mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  ring

/-- Parseval for the coefficients: `∑_n |c_n|² = D_K(b) / b^{2K}`. -/
lemma sum_vcoef_sq (K b : ℕ) (hb : 0 < b) :
    ∑ n ∈ range (K * 2 ^ (b - 1) + 1), ‖vcoef K b n‖ ^ 2 = (DK K b : ℝ) / (b : ℝ) ^ (2 * K) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hsq : ∀ n, ‖vcoef K b n‖ ^ 2 = ((cnt K b n : ℝ) ^ 2) / (b : ℝ) ^ (2 * K) := by
    intro n
    unfold vcoef
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    field_simp; ring
  simp only [hsq, ← sum_div]
  congr 1
  -- `∑_n cnt(n)² = D_K(b)`
  have : (DK K b : ℝ) = ∑ n ∈ range (K * 2 ^ (b - 1) + 1), ((cnt K b n : ℕ) : ℝ) ^ 2 := by
    unfold DK cnt
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter _) (t := range (K * 2 ^ (b - 1) + 1))
      (g := fun p : (Fin K → Fin b) × (Fin K → Fin b) => ∑ i, 2 ^ (p.1 i : ℕ))
      (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (sum_two_pow_le K b p.1)))]
    refine sum_congr rfl (fun n _ => ?_)
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_ones, filter_filter, sq, ← Nat.cast_mul,
      ← Finset.card_product]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  rw [this]


/-! ## Farey separation and the bin bound -/

lemma frac_sep {u e e' m m' : ℕ} (he : u < e ∧ e ≤ 2 * u) (he' : u < e' ∧ e' ≤ 2 * u)
    (hm : m < e ∧ Nat.Coprime m e) (hm' : m' < e' ∧ Nat.Coprime m' e') (hne : (e, m) ≠ (e', m')) :
    1 / (4 * (u : ℝ) ^ 2) ≤ |(m : ℝ) / e - m' / e'| ∧
      1 / (4 * (u : ℝ) ^ 2) ≤ 1 - |(m : ℝ) / e - m' / e'| := by
  have he0 : 0 < e := by omega
  have he0' : 0 < e' := by omega
  set D : ℤ := (m : ℤ) * e' - (m' : ℤ) * e with hD
  have hD0 : D ≠ 0 := by
    intro h
    have h1 : m * e' = m' * e := by
      have : (m : ℤ) * e' = (m' : ℤ) * e := by linarith
      exact_mod_cast this
    have hee : e = e' := by
      apply Nat.dvd_antisymm
      · exact hm.2.symm.dvd_of_dvd_mul_left ⟨m', by rw [h1]; ring⟩
      · exact hm'.2.symm.dvd_of_dvd_mul_left ⟨m, by rw [← h1]; ring⟩
    subst hee
    have : m = m' := Nat.eq_of_mul_eq_mul_right he0 h1
    exact hne (by rw [this])
  have hDlt : |D| < (e : ℤ) * e' := by
    rw [abs_lt]
    have h1 : (m : ℤ) * e' < (e : ℤ) * e' :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hm.1) (by exact_mod_cast he0')
    have h2 : (m' : ℤ) * e < (e : ℤ) * e' := by
      rw [mul_comm (e : ℤ)]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hm'.1) (by exact_mod_cast he0)
    constructor <;> nlinarith [Int.natCast_nonneg m, Int.natCast_nonneg m', Int.natCast_nonneg e,
      Int.natCast_nonneg e']
  have hD1 : (1 : ℤ) ≤ |D| := Int.one_le_abs hD0
  have hD2 : |D| ≤ (e : ℤ) * e' - 1 := by linarith
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have heR' : (0 : ℝ) < e' := by exact_mod_cast he0'
  have hdiff : (m : ℝ) / e - m' / e' = (D : ℝ) / (e * e') := by
    rw [hD]; push_cast; field_simp
  have habs : |(m : ℝ) / e - m' / e'| = |(D : ℝ)| / (e * e') := by
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e * e')]
  have hD1R : (1 : ℝ) ≤ |(D : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD1
  have hD2R : |(D : ℝ)| ≤ (e : ℝ) * e' - 1 := by
    rw [← Int.cast_abs]; have := hD2; exact_mod_cast this
  have hee4 : (e : ℝ) * e' ≤ 4 * (u : ℝ) ^ 2 := by
    have h1 : (e : ℝ) ≤ 2 * u := by exact_mod_cast he.2
    have h2 : (e' : ℝ) ≤ 2 * u := by exact_mod_cast he'.2
    nlinarith
  have hpos : (0 : ℝ) < e * e' := by positivity
  have key : 1 / (4 * (u : ℝ) ^ 2) ≤ 1 / (e * e') :=
    one_div_le_one_div_of_le hpos hee4
  rw [habs]
  constructor
  · calc 1 / (4 * (u : ℝ) ^ 2) ≤ 1 / (e * e') := key
      _ ≤ |(D : ℝ)| / (e * e') := div_le_div_of_nonneg_right hD1R hpos.le
  · calc 1 / (4 * (u : ℝ) ^ 2) ≤ 1 / (e * e') := key
      _ ≤ 1 - |(D : ℝ)| / (e * e') := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]; linarith

/-- **The large sieve over a dyadic range of moduli.** -/
theorem bin_large_sieve (K b u : ℕ) (hb : 0 < b) (hu : 1 ≤ u) (E : Finset ℕ)
    (hE : ∀ e ∈ E, u < e ∧ e ≤ 2 * u) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ e ∈ E, cc e ≤ C) :
    ∑ e ∈ E, cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖Vb e b (m : ZMod e)‖ ^ (2 * K)
      ≤ C * ((4 * (u : ℝ) ^ 2 + π * (K * 2 ^ (b - 1) : ℕ)) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K))) := by
  set S : ℕ → Finset ℕ := fun e => (range e).filter (fun m => Nat.Coprime m e) with hS
  have hNZ : ∀ e ∈ E, NeZero e := fun e he => ⟨by have := (hE e he).1; omega⟩
  -- step 1: bound `c_e` by `C`
  have h1 : ∑ e ∈ E, cc e * ∑ m ∈ S e, ‖Vb e b (m : ZMod e)‖ ^ (2 * K)
      ≤ C * ∑ e ∈ E, ∑ m ∈ S e, ‖Vr b ((m : ℝ) / e)‖ ^ (2 * K) := by
    rw [mul_sum]
    refine sum_le_sum (fun e he => ?_)
    have := hNZ e he
    have hin : ∑ m ∈ S e, ‖Vb e b (m : ZMod e)‖ ^ (2 * K) = ∑ m ∈ S e, ‖Vr b ((m : ℝ) / e)‖ ^ (2 * K) :=
      sum_congr rfl (fun m _ => by rw [Vb_eq_Vr])
    rw [hin]
    exact mul_le_mul_of_nonneg_right (hC e he) (sum_nonneg (fun _ _ => by positivity))
  -- step 2: the points
  set P := E.sigma S with hP
  set pts := P.image (fun p : Σ _ : ℕ, ℕ => (p.2 : ℝ) / p.1) with hpts
  have hmemP : ∀ p ∈ P, u < p.1 ∧ p.1 ≤ 2 * u ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
    intro p hp
    rw [hP, mem_sigma] at hp
    have := hE p.1 hp.1
    simp only [hS, mem_filter, mem_range] at hp
    exact ⟨this.1, this.2, hp.2.1, hp.2.2⟩
  have hsepP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      1 / (4 * (u : ℝ) ^ 2) ≤ |(p.2 : ℝ) / p.1 - q.2 / q.1| ∧
        1 / (4 * (u : ℝ) ^ 2) ≤ 1 - |(p.2 : ℝ) / p.1 - q.2 / q.1| := by
    intro p hp q hq hpq
    obtain ⟨a1, a2, a3, a4⟩ := hmemP p hp
    obtain ⟨b1, b2, b3, b4⟩ := hmemP q hq
    refine frac_sep ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨a3, a4⟩ ⟨b3, b4⟩ ?_
    intro h
    apply hpq
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  have hδ0 : (0 : ℝ) < 1 / (4 * (u : ℝ) ^ 2) := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    positivity
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.2 : ℝ) / p.1) P := by
    intro p hp q hq hpq
    by_contra h
    have := (hsepP p hp q hq h).1
    simp only at hpq
    rw [hpq, sub_self, abs_zero] at this
    linarith
  have h2 : ∑ e ∈ E, ∑ m ∈ S e, ‖Vr b ((m : ℝ) / e)‖ ^ (2 * K)
      = ∑ x ∈ pts, ‖fP (K * 2 ^ (b - 1)) (vcoef K b) x‖ ^ 2 := by
    rw [Finset.sum_sigma', hpts, sum_image hinj]
    refine sum_congr rfl (fun p _ => ?_)
    rw [← Vr_pow_eq, norm_pow, ← pow_mul, mul_comm K 2]
  -- step 3: the large sieve
  have hδ1 : 1 / (4 * (u : ℝ) ^ 2) ≤ 1 := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    rw [div_le_one (by positivity)]; nlinarith
  have hls := large_sieve (K * 2 ^ (b - 1)) (vcoef K b) hδ0 hδ1 pts
    (fun x hx => by
      rw [hpts, mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨_, _, a3, _⟩ := hmemP p hp
      have hp1 : (0 : ℝ) < p.1 := by exact_mod_cast (by omega : 0 < p.1)
      exact ⟨by positivity, by rw [div_lt_one hp1]; exact_mod_cast a3⟩)
    (fun x hx y hy hxy => by
      rw [hpts, mem_image] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact hsepP p hp q hq (fun h => hxy (by rw [h])))
  rw [one_div, inv_inv, sum_vcoef_sq K b hb] at hls
  calc _ ≤ C * ∑ e ∈ E, ∑ m ∈ S e, ‖Vr b ((m : ℝ) / e)‖ ^ (2 * K) := h1
    _ = C * ∑ x ∈ pts, ‖fP (K * 2 ^ (b - 1)) (vcoef K b) x‖ ^ 2 := by rw [h2]
    _ ≤ C * ((4 * (u : ℝ) ^ 2 + π * (K * 2 ^ (b - 1) : ℕ)) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K))) :=
        mul_le_mul_of_nonneg_left hls hC0

end Erdos10.Delta10
