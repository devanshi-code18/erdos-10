import E5.LDP2

/-! # Corollary 6.15: the concentration lower bound -/

namespace E5

open Real Finset

lemma rpow_le_maxinv {z x T : ℝ} (hz : 0 < z) (hT : 0 ≤ T) (hx : |x| ≤ T) :
    z ^ x ≤ (max z z⁻¹) ^ T := by
  have hK1 : 1 ≤ max z z⁻¹ := by
    rcases le_total 1 z with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (one_le_inv₀ hz |>.2 h)
  rw [abs_le] at hx
  rcases le_total 1 z with h | h
  · calc z ^ x ≤ z ^ T := Real.rpow_le_rpow_of_exponent_le h hx.2
      _ ≤ (max z z⁻¹) ^ T := Real.rpow_le_rpow hz.le (le_max_left _ _) hT
  · have hzi : 1 ≤ z⁻¹ := one_le_inv₀ hz |>.2 h
    calc z ^ x = z⁻¹ ^ (-x) := by rw [Real.inv_rpow hz.le, Real.rpow_neg hz.le, inv_inv]
      _ ≤ z⁻¹ ^ T := Real.rpow_le_rpow_of_exponent_le hzi (by linarith)
      _ ≤ (max z z⁻¹) ^ T := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hT

lemma pow_le_exp_bern {l η : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (k : ℕ) :
    (1 - l + l * exp η) ^ k ≤ exp (k * (l * η + η ^ 2 / 8)) := by
  have hb := bern_pos hl0 hl1 η
  rw [← Real.exp_log hb, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  exact mul_le_mul_of_nonneg_left (hoeffding_bernoulli hl0 hl1 η) (by positivity)

/-- **Concentration.** -/
theorem conc (qlo qhi : ℝ) (hqlo : 2 / 5 ≤ qlo) (hqhi : qhi ≤ 3 / 5) (hT : TiltPNT qlo qhi) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ls : ℝ, qlo + 2 / √L ≤ ls → ls ≤ qhi - 2 / √L →
      0 < (((primesBelow L).filter
          (fun p => ls * L - 2 * √L ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ ls * L + 2 * √L)).card : ℝ) ∧
      L * binEntropy ls - 4 * √L ≤
        Real.log (((primesBelow L).filter
          (fun p => ls * L - 2 * √L ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ ls * L + 2 * √L)).card) := by
  obtain ⟨C₀, hC⟩ := hT 1 one_pos
  refine ⟨max 64 (⌈8 * C₀⌉₊ + 1), fun L hL ls h1 h2 => ?_⟩
  have hL64 : (64 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_left _ _) hL
  have hLC : 8 * C₀ < L := by
    have : ⌈8 * C₀⌉₊ + 1 ≤ L := le_trans (le_max_right _ _) hL
    have h' : (8 * C₀ : ℝ) ≤ ⌈8 * C₀⌉₊ := Nat.le_ceil _
    have : ((⌈8 * C₀⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast this
    push_cast at this; linarith
  have hLpos : (0 : ℝ) < L := by linarith
  set sq := √(L : ℝ) with hsq
  have hsq8 : 8 ≤ sq := by
    rw [hsq, show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hsqsq : sq * sq = L := Real.mul_self_sqrt hLpos.le
  have hsqpos : 0 < sq := by linarith
  set T := 2 * sq with hTdef
  set η := 8 / sq with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hηdef, div_le_one hsqpos]; linarith
  have hηT : η * T = 16 := by rw [hηdef, hTdef]; field_simp; ring
  have hLη : (L : ℝ) * η ^ 2 = 64 := by rw [hηdef, ← hsqsq]; field_simp; ring
  have hη4 : η / 4 = 2 / sq := by rw [hηdef]; ring
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  clear_value η T sq
  -- the tilt parameter
  have hl0 : 0 < ls := by have : 0 < 2 / sq := by positivity
                          linarith
  have hl1 : ls < 1 := by have : 0 < 2 / sq := by positivity
                          linarith
  have hlo4 : 2 / 5 ≤ ls := by have : 0 < 2 / sq := by positivity
                               linarith
  have hhi6 : ls ≤ 3 / 5 := by have : 0 < 2 / sq := by positivity
                               linarith
  have h1l : 0 < 1 - ls := by linarith
  set z := ls / (1 - ls) with hz
  have hz0 : 0 < z := by positivity
  -- hypothesis at z, z e^η, z e^{−η}
  have hε : C₀ * (L : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 8 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hLpos]; linarith
  have hyp : ∀ w : ℝ, 0 < w → qlo ≤ w / (1 + w) → w / (1 + w) ≤ qhi →
      |tiltSum L w - mainT L w| ≤ (1 / 8) * mainT L w := by
    intro w hw a b
    have hM : 0 ≤ mainT L w := by unfold mainT; positivity
    exact (hC L (by omega) w hw a b).trans (mul_le_mul_of_nonneg_right hε hM)
  have hqz : z / (1 + z) = ls := q_of_z hl0 hl1
  have hqp : z * exp η / (1 + z * exp η) = uq ls η := q_of_ztilt hl0 hl1 η
  have hqm : z * exp (-η) / (1 + z * exp (-η)) = uq ls (-η) := q_of_ztilt hl0 hl1 (-η)
  have up1 := tilt_q_bound hl0.le hl1.le η hη0
  have up2 := uq_ge hl0 hl1 η hη0
  have dn1 := tilt_q_bound' hl0.le hl1.le (-η) (by linarith)
  have dn2 := uq_le hl0 hl1 (-η) (by linarith)
  have hA := hyp z hz0 (by rw [hqz]; linarith) (by rw [hqz]; linarith)
  have hP := hyp (z * exp η) (by positivity) (by rw [hqp]; linarith) (by rw [hqp]; linarith)
  have hN := hyp (z * exp (-η)) (by positivity) (by rw [hqm]; linarith) (by rw [hqm]; linarith)
  rw [abs_le] at hA hP hN
  set M := mainT L z with hMdef
  have hM0 : 0 < M := mainT_pos hl0 hl1 L
  have hMp := mainT_tilt hl0 hl1 L (by omega) η
  have hMm := mainT_tilt hl0 hl1 L (by omega) (-η)
  -- tails
  set a := ls * L - T
  set b := ls * L + T
  have hsplit := tiltSum_split L z a b
  have hhi := upper_tail L hz0 (a := b) hη0
  have hlo := lower_tail L hz0 (a := a) hη0 b
  have hb1 := pow_le_exp_bern hl0.le hl1.le (η := η) (L - 1)
  have hb2 := pow_le_exp_bern hl0.le hl1.le (η := -η) (L - 1)
  have hL1 : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hL1] at hb1 hb2
  -- e^{−ηb} M(z e^η) ≤ e^{−7} M and e^{ηa} M(z e^{−η}) ≤ e^{−8} M
  have r1 : exp (-(η * b)) * mainT L (z * exp η) ≤ exp (-7) * M := by
    rw [hMp]
    have : exp (-(η * b)) * (M * exp η * (1 - ls + ls * exp η) ^ (L - 1)) ≤
        exp (-(η * b)) * (M * exp η * exp ((L - 1) * (ls * η + η ^ 2 / 8))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hb1 (by positivity)
    refine this.trans ?_
    rw [show exp (-(η * b)) * (M * exp η * exp ((L - 1) * (ls * η + η ^ 2 / 8))) =
      M * exp (-(η * b) + η + (L - 1) * (ls * η + η ^ 2 / 8)) by
        rw [Real.exp_add, Real.exp_add]; ring]
    rw [mul_comm (exp (-7))]
    apply mul_le_mul_of_nonneg_left _ hM0.le
    apply Real.exp_le_exp.2
    have e : -(η * b) + η + (L - 1) * (ls * η + η ^ 2 / 8) =
        η * (1 - ls) - η * T + (L * η ^ 2) / 8 - η ^ 2 / 8 := by simp only [b]; ring
    rw [e, hηT, hLη]
    have h1 : η * (1 - ls) ≤ 1 := by
      have : η * (1 - ls) ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith) hη0
      linarith
    have h2 := sq_nonneg η
    linarith
  have r2 : exp (η * a) * mainT L (z * exp (-η)) ≤ exp (-8) * M := by
    rw [hMm]
    have : exp (η * a) * (M * exp (-η) * (1 - ls + ls * exp (-η)) ^ (L - 1)) ≤
        exp (η * a) * (M * exp (-η) * exp ((L - 1) * (ls * -η + (-η) ^ 2 / 8))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    refine this.trans ?_
    rw [show exp (η * a) * (M * exp (-η) * exp ((L - 1) * (ls * -η + (-η) ^ 2 / 8))) =
      M * exp (η * a + -η + (L - 1) * (ls * -η + (-η) ^ 2 / 8)) by
        rw [Real.exp_add, Real.exp_add]; ring]
    rw [mul_comm (exp (-8))]
    apply mul_le_mul_of_nonneg_left _ hM0.le
    apply Real.exp_le_exp.2
    have e : η * a + -η + (L - 1) * (ls * -η + (-η) ^ 2 / 8) =
        -(η * (1 - ls)) - η * T + (L * η ^ 2) / 8 - η ^ 2 / 8 := by simp only [a]; ring
    rw [e, hηT, hLη]
    have h1 := mul_nonneg hη0 h1l.le
    have h2 := sq_nonneg η
    linarith
  have e7 : exp (-7 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    have := Real.add_one_le_exp (7 : ℝ); norm_num at this ⊢; linarith
  have e8 : exp (-8 : ℝ) ≤ 1 / 9 := by
    rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    have := Real.add_one_le_exp (8 : ℝ); norm_num at this ⊢; linarith
  -- the middle part carries at least half of M
  set S := (primesBelow L).filter (fun p => a ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ b) with hS
  set mid := ∑ p ∈ S, Real.log p * z ^ s2 p
  have hMp0 : 0 ≤ mainT L (z * exp η) := by unfold mainT; positivity
  have hMm0 : 0 ≤ mainT L (z * exp (-η)) := by unfold mainT; positivity
  have hmid : M / 2 ≤ mid := by
    have t1 : exp (-(η * b)) * tiltSum L (z * exp η) ≤ exp (-(η * b)) * ((9 / 8) * mainT L (z * exp η)) :=
      mul_le_mul_of_nonneg_left (by linarith [hP.2]) (by positivity)
    have t2 : exp (η * a) * tiltSum L (z * exp (-η)) ≤ exp (η * a) * ((9 / 8) * mainT L (z * exp (-η))) :=
      mul_le_mul_of_nonneg_left (by linarith [hN.2]) (by positivity)
    have : tiltSum L z ≥ (7 / 8) * M := by linarith [hA.1]
    have m7 : exp (-7) * M ≤ (1 / 8) * M := mul_le_mul_of_nonneg_right e7 hM0.le
    have m8 : exp (-8) * M ≤ (1 / 9) * M := mul_le_mul_of_nonneg_right e8 hM0.le
    have t1' : exp (-(η * b)) * ((9 / 8) * mainT L (z * exp η)) =
        (9 / 8) * (exp (-(η * b)) * mainT L (z * exp η)) := by ring
    have t2' : exp (η * a) * ((9 / 8) * mainT L (z * exp (-η))) =
        (9 / 8) * (exp (η * a) * mainT L (z * exp (-η))) := by ring
    linarith [hsplit, hhi, hlo, t1, t2, r1, r2, t1', t2']
  -- each middle term is at most (L log 2) z^{λL} K^T
  set K := max z z⁻¹
  have hterm : ∀ p ∈ S, Real.log p * z ^ s2 p ≤ (L * Real.log 2) * (z ^ (ls * L) * K ^ T) := by
    intro p hp
    simp only [hS, primesBelow, mem_filter, mem_range] at hp
    obtain ⟨⟨hp1, hp2⟩, ha, hb⟩ := hp
    have hlog : Real.log p ≤ L * Real.log 2 := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by exact_mod_cast hp2.pos)
      exact_mod_cast hp1.le
    have hzs : z ^ s2 p ≤ z ^ (ls * L) * K ^ T := by
      rw [← Real.rpow_natCast, show ((s2 p : ℕ) : ℝ) = ls * L + ((s2 p : ℝ) - ls * L) by ring,
        Real.rpow_add hz0]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_maxinv hz0 hT0
      rw [abs_le]; constructor <;> linarith
    have hl := log_nonneg_prime p hp2
    calc Real.log p * z ^ s2 p ≤ (L * Real.log 2) * z ^ s2 p :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ ≤ (L * Real.log 2) * (z ^ (ls * L) * K ^ T) :=
          mul_le_mul_of_nonneg_left hzs (by positivity)
  have hcount : mid ≤ S.card * ((L * Real.log 2) * (z ^ (ls * L) * K ^ T)) := by
    have := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  -- logarithms
  have hW : 0 < (L * Real.log 2) * (z ^ (ls * L) * K ^ T) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < K := lt_of_lt_of_le hz0 (le_max_left _ _)
    positivity
  have hcard_pos : (0 : ℝ) < S.card := by
    by_contra hc; push Not at hc
    have : (S.card : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
    rw [this, zero_mul] at hcount
    linarith
  have hmain : Real.log (M / 2) ≤ Real.log S.card + Real.log ((L * Real.log 2) * (z ^ (ls * L) * K ^ T)) := by
    rw [← Real.log_mul hcard_pos.ne' hW.ne']
    exact Real.log_le_log (by positivity) (hmid.trans hcount)
  -- evaluate
  have hlogM : Real.log (M / 2) = Real.log ls - L * Real.log (1 - ls) := by
    rw [hMdef, mainT_eq hl0 hl1, show 2 * ls * (1 - ls)⁻¹ ^ L / 2 = ls * (1 - ls)⁻¹ ^ L by ring,
      Real.log_mul hl0.ne' (by positivity), Real.log_pow, Real.log_inv]
    ring
  have hlogW : Real.log ((L * Real.log 2) * (z ^ (ls * L) * K ^ T)) =
      Real.log (L * Real.log 2) + ls * L * Real.log z + T * Real.log K := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK : 0 < K := lt_of_lt_of_le hz0 (le_max_left _ _)
    have hx : 0 < (L : ℝ) * Real.log 2 := by positivity
    have hy : 0 < z ^ (ls * L) := by positivity
    have hk : 0 < K ^ T := by positivity
    rw [Real.log_mul hx.ne' (mul_pos hy hk).ne', Real.log_mul hy.ne' hk.ne', Real.log_rpow hz0,
      Real.log_rpow hK]
    ring
  have hent := log_tilt_identity hl0 hl1
  have hlog1z : Real.log (1 + ls / (1 - ls)) = -Real.log (1 - ls) := by
    rw [show 1 + ls / (1 - ls) = (1 - ls)⁻¹ by field_simp; ring, Real.log_inv]
  rw [hlog1z] at hent
  -- numeric bounds
  have hls : -(3 / 2) ≤ Real.log ls := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ls by positivity)
    rw [one_div, Real.log_inv] at this
    have : 1 / ls ≤ 5 / 2 := by rw [div_le_iff₀ hl0]; linarith
    rw [one_div] at this
    linarith
  have hlogL : Real.log (L * Real.log 2) ≤ 2 * sq := by
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : Real.log (L * Real.log 2) ≤ Real.log L := by
      apply Real.log_le_log (by positivity)
      exact mul_le_of_le_one_right hLpos.le h2.le
    have hl2 : Real.log L = 2 * Real.log sq := by
      rw [← hsqsq, Real.log_mul hsqpos.ne' hsqpos.ne']; ring
    have := Real.log_le_sub_one_of_pos hsqpos
    linarith
  have hK : Real.log K ≤ 1 / 2 := by
    have hz32 : z ≤ 3 / 2 := by rw [hz, div_le_iff₀ h1l]; linarith
    have hz23 : 2 / 3 ≤ z := by rw [hz, le_div_iff₀ h1l]; linarith
    have hK32 : K ≤ 3 / 2 := by
      apply max_le hz32
      rw [inv_le_comm₀ hz0 (by norm_num)]; linarith
    have hK0 : 0 < K := lt_of_lt_of_le hz0 (le_max_left _ _)
    have := Real.log_le_sub_one_of_pos hK0
    linarith
  have hTK : T * Real.log K ≤ sq := by
    rw [hTdef]
    have : 2 * sq * Real.log K ≤ 2 * sq * (1 / 2) := mul_le_mul_of_nonneg_left hK (by positivity)
    linarith
  -- conclude
  rw [hlogM, hlogW] at hmain
  have hE : L * binEntropy ls = -(L * Real.log (1 - ls)) - ls * L * Real.log z := by
    rw [← hent]; ring
  exact ⟨hcard_pos, by linarith [hmain, hE, hls, hlogL, hTK]⟩

end E5
