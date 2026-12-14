import E5.Clusters

/-!
# Theorem 6.14 (A‴): the global mean square `Σ_{h<N} |E(h/N)|²` and the sup of `|E|`
-/

namespace E5

open Real Finset ArithmeticFunction

lemma sum_inv_le_log (Q : ℕ) : ∑ q ∈ Icc 1 Q, (1 / (q : ℝ)) ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- the grid data -/
structure Grid where
  L : ℕ
  LD : ℕ
  hLD1 : 1 ≤ LD
  hLD2 : 2 * LD + 4 ≤ L
  hLD3 : L ≤ 2 * LD + 5

namespace Grid

variable (G : Grid)

def N : ℕ := 2 ^ G.L
def QD : ℕ := 2 ^ G.LD
def x : ℕ := 2 ^ G.L - 1

lemma QD_pos : 0 < G.QD := by unfold QD; positivity
lemma N_pos : 0 < G.N := by unfold N; positivity

noncomputable def θ (h : ℕ) : ℝ := (h : ℝ) / (2 ^ G.L : ℕ)
noncomputable def dq (h : ℕ) : ℕ := dirQ (G.θ h) G.QD G.QD_pos
noncomputable def da (h : ℕ) : ℤ := dirA (G.θ h) G.QD G.QD_pos
noncomputable def β (h : ℕ) : ℝ := G.θ h - G.da h / G.dq h

/-- the error `E` at the grid point `h/N` -/
noncomputable def E (h : ℕ) : ℂ := trig (Icc 1 G.x) (αc (G.dq h) (G.da h)) (G.β h)

lemma QD_two : 2 ≤ G.QD := by
  unfold QD; calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ G.LD := Nat.pow_le_pow_right (by norm_num) G.hLD1

lemma QD_sq_le : G.QD * G.QD * 16 ≤ G.N := by
  unfold QD N; rw [← pow_add, show 16 = 2 ^ 4 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have := G.hLD2; omega)

lemma N_le_QD_sq : G.N ≤ 32 * (G.QD * G.QD) := by
  unfold QD N; rw [← pow_add, show 32 = 2 ^ 5 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have := G.hLD3; omega)

lemma x_two : 2 ≤ G.x := by
  unfold x; have : 2 ^ 4 ≤ 2 ^ G.L := Nat.pow_le_pow_right (by norm_num) (by have := G.hLD2; omega)
  omega

lemma θ_range (h : ℕ) (hh : h < G.N) : 0 ≤ G.θ h ∧ G.θ h < 1 := by
  unfold θ
  have hN : (0 : ℝ) < (2 ^ G.L : ℕ) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hN]; exact_mod_cast hh

lemma dq_spec (h : ℕ) : 1 ≤ G.dq h ∧ G.dq h ≤ G.QD := ⟨(dirQ_spec _ _ _).1, (dirQ_spec _ _ _).2.1⟩

lemma da_spec (h : ℕ) : Int.gcd (G.da h) (G.dq h) = 1 ∧ |G.β h| ≤ 1 / ((G.dq h : ℝ) * G.QD) :=
  dirA_spec _ _ _

lemma da_range (h : ℕ) (hh : h < G.N) : 0 ≤ G.da h ∧ G.da h ≤ G.dq h := by
  have := G.θ_range h hh
  exact dirA_range (G.θ h) this.1 this.2 G.QD G.QD_two

lemma q_le_sqrt_x (q : ℕ) (hq : q ≤ G.QD) : (q : ℝ) ≤ √(G.x : ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 : q * q ≤ G.QD * G.QD := Nat.mul_le_mul hq hq
  have h2 := G.QD_sq_le
  have h3 : G.QD * G.QD ≤ G.x := by unfold x; unfold N at h2; omega
  have : q * q ≤ G.x := le_trans h1 h3
  rw [sq]; exact_mod_cast this

lemma log_qx_le (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ G.QD) : Real.log (q * G.x) ≤ 2 * G.L := by
  have hx : (G.x : ℝ) ≤ 2 ^ G.L := by unfold x; have : 1 ≤ 2 ^ G.L := Nat.one_le_two_pow
                                      push_cast [this]; linarith
  have hqN : (q : ℝ) ≤ 2 ^ G.L := by
    have : q ≤ 2 ^ G.L := le_trans hq (by unfold QD; exact Nat.pow_le_pow_right (by norm_num) (by have := G.hLD2; omega))
    exact_mod_cast this
  have hx1 : (1 : ℝ) ≤ G.x := by have := G.x_two; exact_mod_cast (show 1 ≤ G.x by omega)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hb : (q : ℝ) * G.x ≤ 2 ^ (2 * G.L) := by
    calc (q : ℝ) * G.x ≤ 2 ^ G.L * 2 ^ G.L := mul_le_mul hqN hx (by positivity) (by positivity)
      _ = 2 ^ (2 * G.L) := by rw [← pow_add]; ring_nf
  have := log_le_L (2 * G.L) (q * G.x) (by positivity) hb
  push_cast at this; exact this

end Grid

end E5

namespace E5

open Real Finset ArithmeticFunction

namespace Grid

variable (G : Grid)

lemma E_fiber (h q a : ℕ) (hh : h < G.N) (hq : G.dq h = q) (ha : (G.da h).toNat = a) :
    G.E h = trig (Icc 1 G.x) (αc q (a : ℤ)) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q) := by
  have h0 := (G.da_range h hh).1
  have hda : G.da h = (a : ℤ) := by rw [← ha, Int.toNat_of_nonneg h0]
  unfold E β θ
  rw [hq, hda]; push_cast; rfl

lemma fiber_close (h q a : ℕ) (hh : h < G.N) (hq : G.dq h = q) (ha : (G.da h).toNat = a) :
    |(h : ℝ) / (2 ^ G.L : ℕ) - a / q| ≤ 1 / ((q : ℝ) * G.QD) := by
  have h0 := (G.da_range h hh).1
  have hda : G.da h = (a : ℤ) := by rw [← ha, Int.toNat_of_nonneg h0]
  have := (G.da_spec h).2
  unfold β θ at this
  rw [hq, hda] at this; simpa only [Int.cast_natCast] using this

lemma sqrt_x_le : √(G.x : ℝ) ≤ 6 * G.QD := by
  have h1 := G.N_le_QD_sq
  have hxN : G.x ≤ G.N := Nat.sub_le _ _
  have h2 : (G.x : ℝ) ≤ (6 * G.QD : ℝ) ^ 2 := by
    have : (G.x : ℝ) ≤ 32 * ((G.QD : ℝ) * G.QD) := by exact_mod_cast hxN.trans h1
    nlinarith [sq_nonneg (G.QD : ℝ)]
  calc √(G.x : ℝ) ≤ √((6 * G.QD : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
    _ = 6 * G.QD := Real.sqrt_sq (by positivity)

lemma six_QD_le_N : 6 * (G.QD : ℝ) ≤ G.N := by
  have h1 : (G.QD : ℝ) * G.QD * 16 ≤ G.N := by exact_mod_cast G.QD_sq_le
  have h2 : (2 : ℝ) ≤ G.QD := by exact_mod_cast G.QD_two
  nlinarith

/-- the offsets of the Gallagher intervals at denominator `q` stay on the restricted range -/
lemma qlevel_offset (q : ℕ) (hq1 : 1 ≤ q) :
    (2 / ((q : ℝ) * G.QD) + 3 / (2 ^ G.L : ℕ)) * √((2 ^ G.L - 1 : ℕ) : ℝ) ≤ 16 := by
  have hs : √(G.x : ℝ) ≤ 6 * G.QD := G.sqrt_x_le
  have hsN : √(G.x : ℝ) ≤ G.N := hs.trans G.six_QD_le_N
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  have hQ : (0 : ℝ) < G.QD := by exact_mod_cast G.QD_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hs0 : 0 ≤ √(G.x : ℝ) := Real.sqrt_nonneg _
  change (2 / ((q : ℝ) * G.QD) + 3 / (G.N : ℝ)) * √(G.x : ℝ) ≤ 16
  have e1 : 2 / ((q : ℝ) * G.QD) * √(G.x : ℝ) ≤ 12 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : 3 / (G.N : ℝ) * √(G.x : ℝ) ≤ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith
  nlinarith

/-- the offset at a grid point stays on the restricted range -/
lemma sup_offset (q : ℕ) (hq1 : 1 ≤ q) (β : ℝ) (hβ : |β| ≤ 1 / ((q : ℝ) * G.QD)) :
    |β| * √(G.x : ℝ) ≤ 16 := by
  have hs : √(G.x : ℝ) ≤ 6 * G.QD := G.sqrt_x_le
  have hQ : (0 : ℝ) < G.QD := by exact_mod_cast G.QD_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  calc |β| * √(G.x : ℝ) ≤ 1 / ((q : ℝ) * G.QD) * (6 * G.QD) :=
        mul_le_mul hβ hs (Real.sqrt_nonneg _) (by positivity)
    _ = 6 / q := by field_simp
    _ ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith

/-- the per-`q` bound, simplified -/
lemma Pq_le (C : ℝ) (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ G.QD) :
    (3 / ((q : ℝ) * G.QD) + 4 / (2 ^ G.L : ℕ)) *
      (8 * q * MtB C (2 ^ G.L - 1) q (2 / ((q : ℝ) * G.QD) + 3 / (2 ^ G.L : ℕ)) ^ 2) *
        ((2 ^ G.L : ℕ) + 8 * π * ((2 ^ G.L - 1 : ℕ) : ℝ)) ≤
      (|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 *
        (160 / G.QD + 48 * G.N / (q * (G.QD : ℝ) ^ 2) + 128 * q / G.N) := by
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  have hQ : (0 : ℝ) < G.QD := by exact_mod_cast G.QD_pos
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hxN : ((2 ^ G.L - 1 : ℕ) : ℝ) ≤ G.N := by
    unfold N; have : 1 ≤ 2 ^ G.L := Nat.one_le_two_pow
    push_cast [this]; linarith
  have hx0 : (0 : ℝ) ≤ ((2 ^ G.L - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNe : ((2 ^ G.L : ℕ) : ℝ) = G.N := rfl
  rw [hNe]
  set x : ℝ := ((2 ^ G.L - 1 : ℕ) : ℝ)
  set B := 2 / ((q : ℝ) * G.QD) + 3 / G.N
  have hlog : Real.log (q * x) ≤ 2 * G.L := G.log_qx_le q hq1 hq
  have hl0 : 0 ≤ Real.log (q * x) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ x := by have := G.x_two; simp only [x]; exact_mod_cast (show 1 ≤ G.x by omega)
    nlinarith)
  have hMt : MtB C (2 ^ G.L - 1) q B ^ 2 ≤ (|C| + 2) ^ 2 * G.N * (4 + 2 * G.N / (q * G.QD)) * (1 + 2 * G.L) ^ 4 := by
    unfold MtB
    have e : ((|C| + 2) * √x * √(1 + B * x) * (1 + Real.log (q * x)) ^ 2) ^ 2 =
        (|C| + 2) ^ 2 * x * (1 + B * x) * (1 + Real.log (q * x)) ^ 4 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt (by positivity)]; ring
    rw [e]
    have hBx : 1 + B * x ≤ 4 + 2 * G.N / (q * G.QD) := by
      simp only [B]
      have h1 : 2 / ((q : ℝ) * G.QD) * x ≤ 2 * G.N / (q * G.QD) := by
        rw [div_mul_eq_mul_div, mul_comm]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      have h2 : 3 / (G.N : ℝ) * x ≤ 3 := by rw [div_mul_eq_mul_div, div_le_iff₀ hN]; nlinarith
      nlinarith
    have hl4 : (1 + Real.log (q * x)) ^ 4 ≤ (1 + 2 * G.L) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have : 0 ≤ (|C| + 2) ^ 2 := sq_nonneg _
    apply mul_le_mul _ hl4 (by positivity) (by positivity)
    apply mul_le_mul _ hBx (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hxN this
  have hpi : (G.N : ℝ) + 8 * π * x ≤ (1 + 8 * π) * G.N := by nlinarith [Real.pi_pos]
  have key : (3 / ((q : ℝ) * G.QD) + 4 / G.N) * (8 * q) * (4 + 2 * G.N / (q * G.QD)) =
      160 / G.QD + 48 * G.N / (q * (G.QD : ℝ) ^ 2) + 128 * q / G.N := by
    field_simp; ring
  have hpos : 0 ≤ (3 / ((q : ℝ) * G.QD) + 4 / G.N) * (8 * q) := by positivity
  calc (3 / ((q : ℝ) * G.QD) + 4 / G.N) * (8 * q * MtB C (2 ^ G.L - 1) q B ^ 2) * (G.N + 8 * π * x)
      ≤ (3 / ((q : ℝ) * G.QD) + 4 / G.N) * (8 * q * ((|C| + 2) ^ 2 * G.N * (4 + 2 * G.N / (q * G.QD)) *
          (1 + 2 * G.L) ^ 4)) * ((1 + 8 * π) * G.N) := by
        apply mul_le_mul _ hpi (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hMt (by positivity)
    _ = (|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 *
          ((3 / ((q : ℝ) * G.QD) + 4 / G.N) * (8 * q) * (4 + 2 * G.N / (q * G.QD))) := by ring
    _ = _ := by rw [key]

/-- **Global mean square of `E`.** -/
theorem sumE2 (C : ℝ) (hC : TiltGBoundRestricted C) :
    ∑ h ∈ range G.N, ‖G.E h‖ ^ 2 ≤
      (|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)) := by
  classical
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  have hQ : (0 : ℝ) < G.QD := by exact_mod_cast G.QD_pos
  set K0 := (|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2
  have hK0 : 0 ≤ K0 := by positivity
  rw [← sum_fiberwise_of_maps_to (g := G.dq) (t := Icc 1 G.QD) (fun h _ => mem_Icc.2 (G.dq_spec h))]
  have hq_bound : ∀ q ∈ Icc 1 G.QD, ∑ h ∈ (range G.N).filter (fun h => G.dq h = q), ‖G.E h‖ ^ 2 ≤
      K0 * (160 / G.QD + 48 * G.N / (q * (G.QD : ℝ) ^ 2) + 128 * q / G.N) := by
    intro q hq
    rw [mem_Icc] at hq
    haveI : NeZero q := ⟨by omega⟩
    rw [← sum_fiberwise_of_maps_to (g := fun h => (G.da h).toNat) (t := Aq q)]
    swap
    · intro h hh
      simp only [mem_filter, mem_range] at hh
      simp only [Aq, mem_filter, mem_range]
      have hr := G.da_range h hh.1
      have hg := (G.da_spec h).1
      rw [hh.2] at hr hg
      refine ⟨by omega, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg hr.1]; exact hg
    have e : ∀ a ∈ Aq q, ∑ h ∈ ((range G.N).filter (fun h => G.dq h = q)).filter (fun h => (G.da h).toNat = a),
        ‖G.E h‖ ^ 2 = ∑ h ∈ ((range G.N).filter (fun h => G.dq h = q)).filter (fun h => (G.da h).toNat = a),
          ‖trig (Icc 1 (2 ^ G.L - 1)) (αc q (a : ℤ)) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ ^ 2 := by
      intro a _
      apply sum_congr rfl; intro h hh
      simp only [mem_filter, mem_range] at hh
      rw [G.E_fiber h q a hh.1.1 hh.1.2 hh.2]; rfl
    rw [sum_congr rfl e]
    have hql := q_level C hC G.L G.QD q G.QD_pos G.x_two (G.q_le_sqrt_x q hq.2) (G.qlevel_offset q hq.1)
      (fun a => ((range G.N).filter (fun h => G.dq h = q)).filter (fun h => (G.da h).toNat = a))
      (fun a _ h hh => by
        simp only [mem_filter, mem_range] at hh
        exact G.fiber_close h q a hh.1.1 hh.1.2 hh.2)
    exact hql.trans (G.Pq_le C q hq.1 hq.2)
  refine (sum_le_sum hq_bound).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK0
  rw [sum_add_distrib, sum_add_distrib]
  have s1 : ∑ q ∈ Icc 1 G.QD, (160 / (G.QD : ℝ)) = 160 := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; field_simp
  have s2 : ∑ q ∈ Icc 1 G.QD, (48 * (G.N : ℝ) / (q * (G.QD : ℝ) ^ 2)) ≤ 1536 * (1 + (G.L : ℝ)) := by
    have e : ∀ q ∈ Icc 1 G.QD, 48 * (G.N : ℝ) / (q * (G.QD : ℝ) ^ 2) = 48 * (G.N / (G.QD : ℝ) ^ 2) * (1 / q) := by
      intro q hq; rw [mem_Icc] at hq
      have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      field_simp
    rw [sum_congr rfl e, ← mul_sum]
    have hr : (G.N : ℝ) / (G.QD : ℝ) ^ 2 ≤ 32 := by
      rw [div_le_iff₀ (by positivity)]
      have := G.N_le_QD_sq; have : (G.N : ℝ) ≤ 32 * ((G.QD : ℝ) * G.QD) := by exact_mod_cast this
      nlinarith
    have hl : 1 + Real.log G.QD ≤ 1 + G.L := by
      have := log_le_L G.L G.QD (by exact_mod_cast G.QD_pos) (by
        unfold QD; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by have := G.hLD2; omega))
      linarith
    have hh := sum_inv_le_log G.QD
    have : 0 ≤ (G.N : ℝ) / (G.QD : ℝ) ^ 2 := by positivity
    calc 48 * ((G.N : ℝ) / (G.QD : ℝ) ^ 2) * ∑ q ∈ Icc 1 G.QD, 1 / (q : ℝ) ≤ 48 * 32 * (1 + G.L) := by
          apply mul_le_mul (by linarith) (hh.trans hl) (sum_nonneg fun q _ => by positivity) (by norm_num)
      _ = 1536 * (1 + G.L) := by ring
  have s3 : ∑ q ∈ Icc 1 G.QD, (128 * (q : ℝ) / G.N) ≤ 8 := by
    have e : ∑ q ∈ Icc 1 G.QD, (128 * (q : ℝ) / G.N) ≤ ∑ q ∈ Icc 1 G.QD, (128 * (G.QD : ℝ) / G.N) := by
      apply sum_le_sum; intro q hq; rw [mem_Icc] at hq
      apply div_le_div_of_nonneg_right _ hN.le
      have : (q : ℝ) ≤ G.QD := by exact_mod_cast hq.2
      linarith
    refine e.trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have := G.QD_sq_le; have : (G.QD : ℝ) * G.QD * 16 ≤ G.N := by exact_mod_cast this
    rw [show (G.QD : ℝ) * (128 * G.QD / G.N) = 128 * (G.QD * G.QD) / G.N by ring, div_le_iff₀ hN]
    linarith
  have : (0 : ℝ) ≤ G.L := Nat.cast_nonneg _
  linarith

/-- **Sup of `E`.** -/
theorem supE2 (C : ℝ) (hC : TiltGBoundRestricted C) (h : ℕ) (hh : h < G.N) :
    ‖G.E h‖ ^ 2 ≤ (|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4 := by
  classical
  set q := G.dq h
  have hq := G.dq_spec h
  haveI : NeZero q := ⟨by omega⟩
  set a := (G.da h).toNat
  have hr := G.da_range h hh
  have ha : a ∈ Aq q := by
    simp only [Aq, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg hr.1]; exact (G.da_spec h).1
  have hE := G.E_fiber h q a hh rfl rfl
  have hoff := G.sup_offset q hq.1 _ (G.fiber_close h q a hh rfl rfl)
  have hms := meansq_fA C hC G.x q G.x_two (G.q_le_sqrt_x q hq.2) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q) hoff
  have hsingle := single_le_sum (f := fun a' : ℕ => ‖trig (Icc 1 G.x) (αc q (a' : ℤ)) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ ^ 2)
    (fun _ _ => sq_nonneg _) ha
  rw [hE]
  refine hsingle.trans (hms.trans ?_)
  -- 8 q M̃² ≤ ...
  have hβ := G.fiber_close h q a hh rfl rfl
  set β := (h : ℝ) / (2 ^ G.L : ℕ) - a / q
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  have hQ : (0 : ℝ) < G.QD := by exact_mod_cast G.QD_pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
  have hqQ : (q : ℝ) ≤ G.QD := by exact_mod_cast hq.2
  have hxN : (G.x : ℝ) ≤ G.N := by
    unfold x N; have : 1 ≤ 2 ^ G.L := Nat.one_le_two_pow
    push_cast [this]; linarith
  have hx0 : (0 : ℝ) ≤ G.x := Nat.cast_nonneg _
  unfold Mt
  have e : 8 * (q : ℝ) * ((|C| + 2) * √(G.x : ℝ) * √(1 + |β| * G.x) * (1 + Real.log (q * G.x)) ^ 2) ^ 2 =
      (|C| + 2) ^ 2 * G.x * (8 * (q * (1 + |β| * G.x))) * (1 + Real.log (q * G.x)) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt (by positivity)]; ring
  rw [e]
  have h1 : (q : ℝ) * (1 + |β| * G.x) ≤ G.QD + G.N / G.QD := by
    have : (q : ℝ) * (|β| * G.x) ≤ G.N / G.QD := by
      calc (q : ℝ) * (|β| * G.x) ≤ q * (1 / ((q : ℝ) * G.QD) * G.N) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hβ hxN hx0 (by positivity)
        _ = G.N / G.QD := by field_simp
    nlinarith
  have hl := G.log_qx_le q hq.1 hq.2
  have hl0 : 0 ≤ Real.log (q * G.x) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ G.x := by have := G.x_two; exact_mod_cast (show 1 ≤ G.x by omega)
    nlinarith)
  have hl4 : (1 + Real.log (q * G.x)) ^ 4 ≤ (1 + 2 * G.L) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have : 0 ≤ (|C| + 2) ^ 2 := sq_nonneg _
  apply mul_le_mul _ hl4 (by positivity) (by positivity)
  apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hxN this

/-- legacy form: an unrestricted bound for a fixed constant -/
theorem sumE2_of_gbound (C : ℝ) (hC : GBound C) :
    ∑ h ∈ range G.N, ‖G.E h‖ ^ 2 ≤
      (|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)) :=
  G.sumE2 C hC.restricted

/-- legacy form: an unrestricted bound for a fixed constant -/
theorem supE2_of_gbound (C : ℝ) (hC : GBound C) (h : ℕ) (hh : h < G.N) :
    ‖G.E h‖ ^ 2 ≤ (|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4 :=
  G.supE2 C hC.restricted h hh

end Grid

end E5
