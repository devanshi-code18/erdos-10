import Mathlib

/-!
# Gallagher's large sieve inequality

For a trigonometric polynomial `f(x) = ∑_{n ≤ N} c_n e(n x)` and points `x_r ∈ [0, 1)` whose cyclic
distances are at least `δ ∈ (0, 1]`,
`∑_r |f(x_r)|² ≤ (δ⁻¹ + π N) ∑_n |c_n|²`
(P. X. Gallagher, *The large sieve*, Mathematika 14 (1967)). The proof is Gallagher's: a pointwise
averaging bound on intervals of length `δ`, disjointness of those intervals, Parseval on `[0, 1]`,
and the arithmetic–geometric mean inequality in place of the Cauchy–Schwarz inequality.
-/

open Real Finset MeasureTheory intervalIntegral

namespace Erdos10.Delta10

/-! ## Gallagher's pointwise bound -/

/-- Gallagher's lemma: for a `C¹` function `G` with `|G'| ≤ H` (`H` continuous),
`(b - a) G((a+b)/2) ≤ ∫_a^b G + (b - a)/2 ∫_a^b H`. -/
lemma gallagher_point {G G' H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ∀ t, HasDerivAt G (G' t) t) (hG'c : Continuous G') (hGc : Continuous G)
    (hH : ∀ t, |G' t| ≤ H t) (hHc : Continuous H) :
    (b - a) * G ((a + b) / 2) ≤ (∫ t in a..b, G t) + (b - a) / 2 * ∫ t in a..b, H t := by
  set m := (a + b) / 2 with hm
  have ham : a ≤ m := by rw [hm]; linarith
  have hmb : m ≤ b := by rw [hm]; linarith
  have hH0 : ∀ t, 0 ≤ H t := fun t => (abs_nonneg _).trans (hH t)
  have hGi : ∀ x y, IntervalIntegrable G volume x y := fun x y => hGc.intervalIntegrable x y
  have hHi : ∀ x y, IntervalIntegrable H volume x y := fun x y => hHc.intervalIntegrable x y
  have hG'i : ∀ x y, IntervalIntegrable G' volume x y := fun x y => hG'c.intervalIntegrable x y
  -- FTC: `G y - G x = ∫_x^y G'`
  have ftc : ∀ x y, G y - G x = ∫ t in x..y, G' t := fun x y =>
    (integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hG'i x y)).symm
  -- `∫_x^y G' ≤ ∫_x^y H` for `x ≤ y`
  have hmono : ∀ x y, x ≤ y → (∫ t in x..y, G' t) ≤ ∫ t in x..y, H t := fun x y hxy =>
    integral_mono_on hxy (hG'i x y) (hHi x y) (fun t _ => (le_abs_self _).trans (hH t))
  have hmono' : ∀ x y, x ≤ y → -(∫ t in x..y, G' t) ≤ ∫ t in x..y, H t := fun x y hxy => by
    rw [← intervalIntegral.integral_neg]
    exact integral_mono_on hxy ((hG'i x y).neg) (hHi x y)
      (fun t _ => (neg_le_abs _).trans (hH t))
  -- `∫` of `H` over a subinterval is at most over the larger one
  have hsub : ∀ x y z w, z ≤ x → x ≤ y → y ≤ w → (∫ t in x..y, H t) ≤ ∫ t in z..w, H t :=
    fun x y z w hzx hxy hyw =>
      integral_mono_interval hzx hxy hyw (Filter.Eventually.of_forall hH0) (hHi z w)
  -- left half: `G m ≤ G x + ∫_a^m H` for `x ∈ [a, m]`
  have hleft : (m - a) * G m ≤ (∫ t in a..m, G t) + (m - a) * ∫ t in a..m, H t := by
    have h1 : ∀ x ∈ Set.Icc a m, G m ≤ G x + ∫ t in a..m, H t := by
      intro x hx
      have := ftc x m
      have := hmono x m hx.2
      have := hsub x m a m hx.1 hx.2 le_rfl
      linarith
    have h2 := integral_mono_on ham (by simp) ((hGi a m).add intervalIntegrable_const) h1
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hGi a m)
      intervalIntegrable_const, intervalIntegral.integral_const] at h2
    simpa [smul_eq_mul] using h2
  -- right half: `G m ≤ G x + ∫_m^b H` for `x ∈ [m, b]`
  have hright : (b - m) * G m ≤ (∫ t in m..b, G t) + (b - m) * ∫ t in m..b, H t := by
    have h1 : ∀ x ∈ Set.Icc m b, G m ≤ G x + ∫ t in m..b, H t := by
      intro x hx
      have := ftc m x
      have := hmono' m x hx.1
      have := hsub m x m b le_rfl hx.1 hx.2
      linarith
    have h2 := integral_mono_on hmb (by simp) ((hGi m b).add intervalIntegrable_const) h1
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hGi m b)
      intervalIntegrable_const, intervalIntegral.integral_const] at h2
    simpa [smul_eq_mul] using h2
  have hsplitG := integral_add_adjacent_intervals (hGi a m) (hGi m b)
  have hsplitH := integral_add_adjacent_intervals (hHi a m) (hHi m b)
  have e1 : m - a = (b - a) / 2 := by rw [hm]; ring
  have e2 : b - m = (b - a) / 2 := by rw [hm]; ring
  rw [e1] at hleft; rw [e2] at hright
  have : (b - a) * G m = (b - a) / 2 * G m + (b - a) / 2 * G m := by ring
  rw [this, ← hsplitG, ← hsplitH]
  nlinarith

/-! ## Disjoint intervals -/

/-- If the points of `pts` are pairwise at distance at least `δ` and the intervals
`[x - δ/2, x + δ/2]` lie in `[s, t]`, then the integrals of a nonnegative continuous `F` over those
intervals add up to at most `∫_s^t F`. -/
lemma sum_integral_le {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hFc : Continuous F) {δ s : ℝ}
    (hδ : 0 ≤ δ) (pts : Finset ℝ) (hsep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → δ ≤ |x - y|) :
    ∀ t, s ≤ t → (∀ x ∈ pts, s ≤ x - δ / 2 ∧ x + δ / 2 ≤ t) →
      ∑ x ∈ pts, (∫ u in (x - δ / 2)..(x + δ / 2), F u) ≤ ∫ u in s..t, F u := by
  have hFi : ∀ x y, IntervalIntegrable F volume x y := fun x y => hFc.intervalIntegrable x y
  induction pts using Finset.induction_on_max with
  | empty =>
    intro t hst _
    simpa using intervalIntegral.integral_nonneg hst (fun u _ => hF0 u)
  | insert M rest hM ih =>
    intro t hst hpts
    have hMnot : M ∉ rest := fun h => lt_irrefl M (hM M h)
    rw [sum_insert hMnot]
    have hMc := hpts M (mem_insert_self M rest)
    have ih' := ih (fun x hx y hy hxy => hsep x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      (M - δ / 2) hMc.1 (fun x hx => by
        refine ⟨(hpts x (mem_insert_of_mem hx)).1, ?_⟩
        have hxM := hM x hx
        have := hsep M (mem_insert_self M rest) x (mem_insert_of_mem hx) (ne_of_gt hxM)
        rw [abs_of_pos (by linarith)] at this
        linarith)
    have hadj := integral_add_adjacent_intervals (hFi s (M - δ / 2)) (hFi (M - δ / 2) (M + δ / 2))
    have hmono : (∫ u in s..(M + δ / 2), F u) ≤ ∫ u in s..t, F u :=
      integral_mono_interval le_rfl (by linarith [hMc.1]) hMc.2
        (Filter.Eventually.of_forall hF0) (hFi s t)
    linarith


/-- Gallagher's bound summed over `δ`-separated points of `[0, 1)` (cyclic separation), for a
nonnegative `1`-periodic `C¹` function `G` with `|G'| ≤ H`, `H` continuous and `1`-periodic. -/
lemma sum_le_of_gallagher {G G' H : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (G' t) t)
    (hG'c : Continuous G') (hGc : Continuous G) (hH : ∀ t, |G' t| ≤ H t) (hHc : Continuous H)
    (hG0 : ∀ t, 0 ≤ G t) (hGp : Function.Periodic G 1) (hHp : Function.Periodic H 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (pts : Finset ℝ) (hpts : ∀ x ∈ pts, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → δ ≤ |x - y| ∧ δ ≤ 1 - |x - y|) :
    δ * ∑ x ∈ pts, G x ≤ (∫ t in (0:ℝ)..1, G t) + δ / 2 * ∫ t in (0:ℝ)..1, H t := by
  have hH0 : ∀ t, 0 ≤ H t := fun t => (abs_nonneg _).trans (hH t)
  set F : ℝ → ℝ := fun t => G t + δ / 2 * H t with hFdef
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    simp only [hFdef]; have := hG0 t; have := hH0 t; positivity
  have hFc : Continuous F := hGc.add (continuous_const.mul hHc)
  have hFp : Function.Periodic F 1 := fun t => by simp only [hFdef, hGp t, hHp t]
  have hGi : ∀ x y, IntervalIntegrable G volume x y := fun x y => hGc.intervalIntegrable x y
  have hHi : ∀ x y, IntervalIntegrable H volume x y := fun x y => hHc.intervalIntegrable x y
  have hFint : ∀ x y, (∫ t in x..y, F t) = (∫ t in x..y, G t) + δ / 2 * ∫ t in x..y, H t :=
    fun x y => by
      simp only [hFdef]
      rw [intervalIntegral.integral_add (hGi x y) ((hHi x y).const_mul _),
        intervalIntegral.integral_const_mul]
  rcases pts.eq_empty_or_nonempty with hemp | hne
  · subst hemp
    simp only [sum_empty, mul_zero]
    rw [← hFint]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => hF0 t)
  set μ := pts.min' hne with hμ
  have hμmem : μ ∈ pts := pts.min'_mem hne
  have hμle : ∀ x ∈ pts, μ ≤ x := fun x hx => pts.min'_le x hx
  -- pointwise Gallagher on each interval
  have hpt : ∀ x ∈ pts, δ * G x ≤ ∫ t in (x - δ / 2)..(x + δ / 2), F t := by
    intro x _
    have h := gallagher_point (a := x - δ / 2) (b := x + δ / 2) (by linarith) hG hG'c hGc hH hHc
    have e1 : x + δ / 2 - (x - δ / 2) = δ := by ring
    have e2 : (x - δ / 2 + (x + δ / 2)) / 2 = x := by ring
    rw [e1, e2] at h
    rw [hFint]; exact h
  have hsum := sum_integral_le (s := μ - δ / 2) hF0 hFc hδ0.le pts (fun x hx y hy hxy => (hsep x hx y hy hxy).1)
    (μ - δ / 2 + 1) (by linarith) (fun x hx => by
      refine ⟨by linarith [hμle x hx], ?_⟩
      by_cases hxμ : x = μ
      · rw [hxμ]; linarith
      · have := (hsep x hx μ hμmem hxμ).2
        rw [abs_of_nonneg (by linarith [hμle x hx])] at this
        linarith)
  have hper := hFp.intervalIntegral_add_eq (μ - δ / 2) 0
  rw [zero_add] at hper
  rw [mul_sum, ← hFint]
  calc ∑ x ∈ pts, δ * G x ≤ ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), F t := sum_le_sum hpt
    _ ≤ ∫ t in (μ - δ / 2)..(μ - δ / 2 + 1), F t := hsum
    _ = ∫ t in (0:ℝ)..1, F t := hper


/-! ## Trigonometric polynomials -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex
  have := Complex.exp_int_mul_two_pi_mul_I k
  rw [← this]; push_cast; ring_nf

lemma conj_ex (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

lemma continuous_ex : Continuous ex := by
  unfold ex; fun_prop

lemma integral_ex_int (k : ℤ) :
    (∫ x in (0:ℝ)..1, ex (k * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [ex]
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      simp [hk, pi_ne_zero, Complex.I_ne_zero]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have e : ∀ x : ℝ, ex (k * x) = Complex.exp (2 * π * Complex.I * k * x) := fun x => by
      unfold ex; push_cast; ring_nf
    simp only [e, h]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; push_cast; ring_nf
    rw [h1]; simp

/-- `f(x) = ∑_{n ≤ N} c_n e(n x)`. -/
noncomputable def fP (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ range (N + 1), c n * ex (n * x)

/-- The centered version `∑_{n ≤ N} c_n e((n - N/2) x)`. -/
noncomputable def gP (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), c n * ex (((n : ℝ) - N / 2) * x)

lemma gP_eq (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : gP N c x = ex (-(N / 2 : ℝ) * x) * fP N c x := by
  unfold gP fP
  rw [mul_sum]
  refine sum_congr rfl (fun n _ => ?_)
  have : ((n : ℝ) - N / 2) * x = -(N / 2 : ℝ) * x + n * x := by ring
  rw [this, ex_add]; ring

lemma norm_gP (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : ‖gP N c x‖ = ‖fP N c x‖ := by
  rw [gP_eq, norm_mul, norm_ex, one_mul]

lemma fP_periodic (N : ℕ) (c : ℕ → ℂ) : Function.Periodic (fP N c) 1 := fun x => by
  unfold fP
  refine sum_congr rfl (fun n _ => ?_)
  have : (n : ℝ) * (x + 1) = n * x + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [this, ex_add, ex_int, mul_one]

lemma continuous_fP (N : ℕ) (c : ℕ → ℂ) : Continuous (fP N c) := by
  unfold fP
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul
    (continuous_ex.comp (continuous_const.mul continuous_id)))

/-- Orthogonality of `e(n x)` on `[0, 1]`. -/
lemma integral_ex_sub (n m : ℕ) :
    (∫ x in (0:ℝ)..1, ex (n * x) * (starRingEnd ℂ) (ex (m * x))) = if n = m then 1 else 0 := by
  have e : ∀ x : ℝ, ex (n * x) * (starRingEnd ℂ) (ex (m * x)) = ex (((n : ℤ) - m : ℤ) * x) := by
    intro x
    rw [conj_ex, ← ex_add]; push_cast; ring_nf
  simp only [e, integral_ex_int, sub_eq_zero, Nat.cast_inj]

/-- Parseval on `[0, 1]`. -/
lemma integral_norm_fP_sq (N : ℕ) (c : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖fP N c x‖ ^ 2) = ∑ n ∈ range (N + 1), ‖c n‖ ^ 2 := by
  set S := range (N + 1)
  have hterm : ∀ n m : ℕ, Continuous (fun x : ℝ =>
      c n * (starRingEnd ℂ) (c m) * (ex (n * x) * (starRingEnd ℂ) (ex (m * x)))) := fun n m => by
    have h1 : Continuous (fun x : ℝ => ex (n * x)) := continuous_ex.comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun x : ℝ => ex (m * x)) := continuous_ex.comp (continuous_const.mul continuous_id)
    exact continuous_const.mul (h1.mul (Complex.continuous_conj.comp h2))
  have hc : ∀ x, ((‖fP N c x‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, ∑ m ∈ S,
      c n * (starRingEnd ℂ) (c m) * (ex (n * x) * (starRingEnd ℂ) (ex (m * x))) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', fP, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun n _ => sum_congr rfl (fun m _ => ?_))
    rw [map_mul]; ring
  have hint : (∫ x in (0:ℝ)..1, ∑ n ∈ S, ∑ m ∈ S,
      c n * (starRingEnd ℂ) (c m) * (ex (n * x) * (starRingEnd ℂ) (ex (m * x))))
      = ∑ n ∈ S, ∑ m ∈ S, c n * (starRingEnd ℂ) (c m) * (if n = m then 1 else 0) := by
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (continuous_finsetSum _ (fun m _ => hterm n m)).intervalIntegrable _ _)]
    refine sum_congr rfl (fun n _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun m _ => (hterm n m).intervalIntegrable _ _)]
    refine sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_ex_sub]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  rw [show (fun x : ℝ => ((‖fP N c x‖ ^ 2 : ℝ) : ℂ)) = fun x => ∑ n ∈ S, ∑ m ∈ S,
      c n * (starRingEnd ℂ) (c m) * (ex (n * x) * (starRingEnd ℂ) (ex (m * x))) from funext hc]
  rw [hint, Complex.ofReal_sum]
  refine sum_congr rfl (fun n hn => ?_)
  rw [sum_eq_single n (fun m _ hmn => by simp [Ne.symm hmn]) (fun h => absurd hn h)]
  simp only [ite_true, mul_one, Complex.mul_conj', Complex.ofReal_pow]

/-! ## Derivatives -/

lemma hasDerivAt_ex_mul (ν x : ℝ) :
    HasDerivAt (fun y : ℝ => ex (ν * y)) (2 * π * Complex.I * ν * ex (ν * x)) x := by
  unfold ex
  have h1 : HasDerivAt (fun y : ℝ => ((ν * y : ℝ) : ℂ)) (ν : ℂ) x := by
    have := ((hasDerivAt_id x).const_mul ν).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul (2 * π * Complex.I)).cexp
  convert h2 using 1; ring

/-- The coefficients of the derivative of `gP`. -/
noncomputable def dcoef (N : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  c n * (2 * π * Complex.I * (((n : ℝ) - N / 2 : ℝ) : ℂ))

lemma hasDerivAt_gP (N : ℕ) (c : ℕ → ℂ) (x : ℝ) : HasDerivAt (gP N c) (gP N (dcoef N c) x) x := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) (x := x)
    (A := fun n y => c n * ex (((n : ℝ) - N / 2) * y))
    (fun n _ => (hasDerivAt_ex_mul ((n : ℝ) - N / 2) x).const_mul (c n))
  have e : gP N c = fun y => ∑ n ∈ range (N + 1), c n * ex (((n : ℝ) - N / 2) * y) := by
    funext y; rfl
  rw [e]
  convert h using 1
  unfold gP dcoef
  refine sum_congr rfl (fun n _ => ?_)
  ring

lemma continuous_gP (N : ℕ) (c : ℕ → ℂ) : Continuous (gP N c) := by
  unfold gP
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul
    (continuous_ex.comp (continuous_const.mul continuous_id)))

lemma hasDerivAt_norm_sq {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => ‖g y‖ ^ 2) (2 * ((g x).re * g'.re + (g x).im * g'.im)) x := by
  have hre : HasDerivAt (fun y => (g y).re) g'.re x := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg
    convert this using 1 <;> rfl
  have him : HasDerivAt (fun y => (g y).im) g'.im x := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg
    convert this using 1 <;> rfl
  have e : (fun y => ‖g y‖ ^ 2) = fun y => (g y).re ^ 2 + (g y).im ^ 2 := funext fun y => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e]
  convert (hre.pow 2).add (him.pow 2) using 1
  simp; ring

lemma abs_deriv_le (z w : ℂ) : |2 * (z.re * w.re + z.im * w.im)| ≤ 2 * (‖z‖ * ‖w‖) := by
  have e : z.re * w.re + z.im * w.im = ((starRingEnd ℂ) z * w).re := by
    simp [Complex.mul_re]
  rw [e, abs_mul, abs_two]
  have := Complex.abs_re_le_norm ((starRingEnd ℂ) z * w)
  rw [norm_mul, Complex.norm_conj] at this
  linarith

lemma sum_norm_dcoef_sq_le (N : ℕ) (c : ℕ → ℂ) :
    ∑ n ∈ range (N + 1), ‖dcoef N c n‖ ^ 2 ≤ (π * N) ^ 2 * ∑ n ∈ range (N + 1), ‖c n‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum (fun n hn => ?_)
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
  unfold dcoef
  rw [norm_mul, mul_pow]
  have h1 : ‖(2 * π * Complex.I * (((n : ℝ) - N / 2 : ℝ) : ℂ))‖ = 2 * π * |(n : ℝ) - N / 2| := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos pi_pos, mul_one]
  rw [h1]
  have h2 : |(n : ℝ) - N / 2| ≤ N / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h3 : (2 * π * |(n : ℝ) - N / 2|) ^ 2 ≤ (π * N) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [pi_pos]
  nlinarith [sq_nonneg ‖c n‖]

/-! ## The large sieve -/

/-- **Gallagher's large sieve inequality.** For `δ ∈ (0, 1]` and points of `[0, 1)` at cyclic
distance at least `δ` from each other, `∑_x |∑_{n ≤ N} c_n e(n x)|² ≤ (δ⁻¹ + π N) ∑_n |c_n|²`. -/
theorem large_sieve (N : ℕ) (c : ℕ → ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (pts : Finset ℝ)
    (hpts : ∀ x ∈ pts, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → δ ≤ |x - y| ∧ δ ≤ 1 - |x - y|) :
    ∑ x ∈ pts, ‖fP N c x‖ ^ 2 ≤ (δ⁻¹ + π * N) * ∑ n ∈ range (N + 1), ‖c n‖ ^ 2 := by
  set S := ∑ n ∈ range (N + 1), ‖c n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun n _ => by positivity)
  set d := dcoef N c
  set G : ℝ → ℝ := fun y => ‖gP N c y‖ ^ 2 with hGdef
  set G' : ℝ → ℝ := fun y => 2 * ((gP N c y).re * (gP N d y).re + (gP N c y).im * (gP N d y).im)
    with hG'def
  set H : ℝ → ℝ := fun y => 2 * (‖fP N c y‖ * ‖fP N d y‖) with hHdef
  have hG : ∀ t, HasDerivAt G (G' t) t := fun t => hasDerivAt_norm_sq (hasDerivAt_gP N c t)
  have hgc := continuous_gP N c
  have hgdc := continuous_gP N d
  have hG'c : Continuous G' := by
    simp only [hG'def]
    exact continuous_const.mul (((Complex.continuous_re.comp hgc).mul (Complex.continuous_re.comp hgdc)).add
      ((Complex.continuous_im.comp hgc).mul (Complex.continuous_im.comp hgdc)))
  have hGc : Continuous G := (continuous_norm.comp hgc).pow 2
  have hH : ∀ t, |G' t| ≤ H t := fun t => by
    have := abs_deriv_le (gP N c t) (gP N d t)
    simpa [hG'def, hHdef, norm_gP] using this
  have hHc : Continuous H := continuous_const.mul
    ((continuous_norm.comp (continuous_fP N c)).mul (continuous_norm.comp (continuous_fP N d)))
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hGeq : ∀ t, G t = ‖fP N c t‖ ^ 2 := fun t => by simp [hGdef, norm_gP]
  have hGp : Function.Periodic G 1 := fun t => by rw [hGeq, hGeq, fP_periodic]
  have hHp : Function.Periodic H 1 := fun t => by
    simp only [hHdef]; rw [fP_periodic N c t, fP_periodic N d t]
  have key := sum_le_of_gallagher hG hG'c hGc hH hHc hG0 hGp hHp hδ0 hδ1 pts hpts hsep
  have hIG : (∫ t in (0:ℝ)..1, G t) = S := by
    simp only [hGeq]; exact integral_norm_fP_sq N c
  have hIH : (∫ t in (0:ℝ)..1, H t) ≤ 2 * π * N * S := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hd : ∀ n, d n = 0 ∨ n ≠ 0 := fun n => by
        by_cases h : n = 0
        · left; simp [d, dcoef, h]
        · right; exact h
      have hfd : ∀ y, fP 0 d y = 0 := fun y => by
        simp [fP, d, dcoef]
      simp [hHdef, hfd]
    · set lam : ℝ := π * N with hlam
      have hlam0 : 0 < lam := by positivity
      have hpt : ∀ y, H y ≤ lam * ‖fP N c y‖ ^ 2 + lam⁻¹ * ‖fP N d y‖ ^ 2 := fun y => by
        simp only [hHdef]
        have h := sq_nonneg (lam * ‖fP N c y‖ - ‖fP N d y‖)
        have e : lam⁻¹ * ‖fP N d y‖ ^ 2 = ‖fP N d y‖ ^ 2 / lam := by ring
        rw [e, ← sub_nonneg]
        have : lam * ‖fP N c y‖ ^ 2 + ‖fP N d y‖ ^ 2 / lam - 2 * (‖fP N c y‖ * ‖fP N d y‖)
            = (lam * ‖fP N c y‖ - ‖fP N d y‖) ^ 2 / lam := by field_simp; ring
        rw [this]; positivity
      have hi1 : IntervalIntegrable H volume 0 1 := hHc.intervalIntegrable _ _
      have hc1 : Continuous (fun y => ‖fP N c y‖ ^ 2) := (continuous_norm.comp (continuous_fP N c)).pow 2
      have hc2 : Continuous (fun y => ‖fP N d y‖ ^ 2) := (continuous_norm.comp (continuous_fP N d)).pow 2
      have i1 : IntervalIntegrable (fun y => lam * ‖fP N c y‖ ^ 2) volume 0 1 :=
        (continuous_const.mul hc1).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun y => lam⁻¹ * ‖fP N d y‖ ^ 2) volume 0 1 :=
        (continuous_const.mul hc2).intervalIntegrable _ _
      have hmono := integral_mono_on zero_le_one hi1 (i1.add i2) (fun y _ => hpt y)
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul lam,
        intervalIntegral.integral_const_mul lam⁻¹, integral_norm_fP_sq, integral_norm_fP_sq] at hmono
      have hd := sum_norm_dcoef_sq_le N c
      have : lam⁻¹ * ∑ n ∈ range (N + 1), ‖d n‖ ^ 2 ≤ lam * S := by
        rw [inv_mul_le_iff₀ hlam0]
        have : lam * (lam * S) = (π * N) ^ 2 * S := by rw [hlam]; ring
        rw [this]; exact hd
      have e2 : 2 * π * N * S = lam * S + lam * S := by rw [hlam]; ring
      rw [e2]; linarith
  have hsum : ∑ x ∈ pts, ‖fP N c x‖ ^ 2 = ∑ x ∈ pts, G x := sum_congr rfl (fun x _ => (hGeq x).symm)
  rw [hsum]
  rw [hIG] at key
  have h3 : δ * ∑ x ∈ pts, G x ≤ S + δ * (π * N * S) := by
    have := mul_le_mul_of_nonneg_left hIH (by positivity : (0:ℝ) ≤ δ / 2)
    nlinarith
  have h4 : ∑ x ∈ pts, G x ≤ δ⁻¹ * (S + δ * (π * N * S)) := by
    rw [le_inv_mul_iff₀ hδ0]; exact h3
  calc ∑ x ∈ pts, G x ≤ δ⁻¹ * (S + δ * (π * N * S)) := h4
    _ = (δ⁻¹ + π * N) * S := by field_simp

end Erdos10.Delta10
