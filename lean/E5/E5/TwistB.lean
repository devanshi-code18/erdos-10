import E5.Twist

/-!
# Theorem 6.14 for complex tilts: bounds for the twisted transform
-/

namespace E5

open Real Finset ArithmeticFunction

/-- the twisted factor `|g(t + ψ)|^p` -/
noncomputable def Ftw (q ψ p : ℝ) (t : ℝ) : ℝ := ‖g q (t + ψ)‖ ^ p

lemma Ftw_nonneg (q ψ p t : ℝ) : 0 ≤ Ftw q ψ p t := Real.rpow_nonneg (norm_nonneg _) _

lemma Ftw_per (q ψ p : ℝ) (t : ℝ) (k : ℕ) : Ftw q ψ p (t + k) = Ftw q ψ p t := by
  unfold Ftw; rw [show t + k + ψ = t + ψ + k by ring, g_add_nat]

lemma norm_whatT (q ψ : ℝ) (L : ℕ) (θ : ℝ) : ‖whatT q ψ L θ‖ = ∏ j ∈ range L, ‖g q (2 ^ j * θ + ψ)‖ := by
  unfold whatT; rw [norm_prod]

/-- `Σ_h |ŵ_ψ(h/N)|^p` is a transfer sum with base points `0` -/
theorem step0T_p (q ψ p : ℝ) (L : ℕ) :
    ∑ h ∈ range (2 ^ L), ‖whatT q ψ L (h / 2 ^ L)‖ ^ p = BvarF (Ftw q ψ p) L (fun _ => 0) := by
  unfold BvarF
  apply sum_congr rfl; intro h _
  rw [norm_whatT, ← Erdos10.Totient.prod_rpow' _ _ (fun _ _ => norm_nonneg _), ← prod_range_reflect]
  apply prod_congr rfl; intro j hj
  have hj' : j < L := mem_range.1 hj
  unfold Ftw
  congr 3
  rw [add_zero]
  have hL : (2 : ℝ) ^ L = 2 ^ (L - 1 - j) * 2 ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hL]; field_simp

/-- **Twisted `L^p` sums from the perturbed certificate.** -/
theorem sum_whatT_le (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp1 : 1 ≤ (P.pa : ℝ) / P.pb) (hq₁1 : (P.qn : ℝ) / P.qd ≤ 1)
    (q ψ : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd) (L : ℕ) :
    ∑ h ∈ range (2 ^ L), ‖whatT q ψ L (h / 2 ^ L)‖ ^ ((P.pa : ℝ) / P.pb) ≤
      (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) *
        ((P.lamN : ℝ) / P.lamD + 2 * (2 * π * ((P.pa : ℝ) / P.pb) * |ψ|) * ((hHi : ℝ) / hLo)) ^ L := by
  set q₁ := (P.qn : ℝ) / P.qd
  have hq₁h : 1 / 2 ≤ q₁ := by
    have hc' := hc
    unfold certOK at hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hq2⟩, hqn⟩, hpb⟩, hS⟩, hlamD⟩, hLo1⟩, hent⟩, hrow⟩ := hc'
    have hqd : (0 : ℝ) < P.qd := by have : 1 ≤ P.qd := by omega
                                    exact_mod_cast this
    simp only [q₁]; rw [le_div_iff₀ hqd]; have : (P.qd : ℝ) ≤ 2 * P.qn := by exact_mod_cast hq
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hcq : q₁ * (1 - q₁) ≤ q * (1 - q) := by nlinarith
  rw [step0T_p]
  exact cert_sound_F P E h hLo hHi hc (Ftw q ψ _) _ (by positivity) (Ftw_nonneg q ψ _)
    (fun t => twist_le q q₁ ψ _ t hq0 hq1 (by linarith) hq₁1 hcq hp1) (Ftw_per q ψ _) L (fun _ => 0)
    (fun _ => le_rfl) (fun _ => one_pos)

lemma prod_reflectT (q ψ x : ℝ) (b : ℕ) :
    ∏ j ∈ range b, ‖g q (2 ^ j * x + ψ)‖ = ∏ i ∈ range b, ‖g q ((2 ^ b * x) / 2 ^ (i + 1) + ψ)‖ := by
  rw [← prod_range_reflect]
  apply prod_congr rfl; intro j hj
  have hj' : j < b := mem_range.1 hj
  congr 3
  have hb : (2 : ℝ) ^ b = 2 ^ (b - 1 - j) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  rw [hb]; field_simp

set_option maxHeartbeats 1000000 in
/-- **Sums over separated points, twisted.** -/
theorem sum_separatedT (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1) (hq₁1 : (P.qn : ℝ) / P.qd ≤ 1)
    (q ψ : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd) (b : ℕ)
    (X : Finset ℝ) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (2 : ℝ)⁻¹ ^ b ≤ |x - y|) :
    ∑ x ∈ X, ∏ j ∈ range b, ‖g q (2 ^ j * x + ψ)‖ ≤
      (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) *
        ((P.lamN : ℝ) / P.lamD + 2 * (2 * π * |ψ|) * ((hHi : ℝ) / hLo)) ^ b := by
  have hp1 : (P.pa : ℝ) / P.pb = 1 := by rw [hp.1, hp.2]; norm_num
  set q₁ := (P.qn : ℝ) / P.qd
  have hq₁h : 1 / 2 ≤ q₁ := by
    have hc' := hc
    unfold certOK at hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hq2⟩, hqn⟩, hpb⟩, hS⟩, hlamD⟩, hLo1⟩, hent⟩, hrow⟩ := hc'
    have hqd : (0 : ℝ) < P.qd := by have : 1 ≤ P.qd := by omega
                                    exact_mod_cast this
    simp only [q₁]; rw [le_div_iff₀ hqd]; have : (P.qd : ℝ) ≤ 2 * P.qn := by exact_mod_cast hq
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hcq : q₁ * (1 - q₁) ≤ q * (1 - q) := by nlinarith
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  set kx : ℝ → ℕ := fun x => ⌊2 ^ b * x⌋₊
  set ux : ℝ → ℝ := fun x => 2 ^ b * x - kx x
  have hinj : Set.InjOn kx X := by
    intro x hx y hy hxy
    by_contra hne
    have hs := hsep x hx y hy hne
    have hx0 := (hX x hx).1
    have hy0 := (hX y hy).1
    have a1 := Nat.floor_le (show 0 ≤ 2 ^ b * x by positivity)
    have a2 := Nat.lt_floor_add_one (2 ^ b * x)
    have b1 := Nat.floor_le (show 0 ≤ 2 ^ b * y by positivity)
    have b2 := Nat.lt_floor_add_one (2 ^ b * y)
    simp only [kx] at hxy
    rw [hxy] at a1 a2
    have : |2 ^ b * x - 2 ^ b * y| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← mul_sub, abs_mul, abs_of_pos h2b] at this
    have : (2 : ℝ) ^ b * |x - y| ≥ 1 := by
      calc (2 : ℝ) ^ b * |x - y| ≥ 2 ^ b * 2⁻¹ ^ b := mul_le_mul_of_nonneg_left hs h2b.le
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  classical
  set u : ℕ → ℝ := fun k => if hk : ∃ x ∈ X, kx x = k then ux (Classical.choose hk) else 0
  have hu : ∀ x ∈ X, u (kx x) = ux x := by
    intro x hx
    have hk : ∃ y ∈ X, kx y = kx x := ⟨x, hx, rfl⟩
    simp only [u, dif_pos hk]
    have := Classical.choose_spec hk
    rw [hinj this.1 hx this.2]
  have hu0 : ∀ k, 0 ≤ u k := by
    intro k; simp only [u]; split_ifs with hk
    · simp only [ux, kx]; have := (hX _ (Classical.choose_spec hk).1).1
      linarith [Nat.floor_le (show 0 ≤ 2 ^ b * Classical.choose hk by positivity)]
    · exact le_rfl
  have hu1 : ∀ k, u k < 1 := by
    intro k; simp only [u]; split_ifs with hk
    · simp only [ux, kx]; linarith [Nat.lt_floor_add_one (2 ^ b * Classical.choose hk)]
    · norm_num
  have key := cert_sound_F P E h hLo hHi hc (Ftw q ψ 1) (2 * π * 1 * |ψ|) (by positivity) (Ftw_nonneg q ψ 1)
    (fun t => by
      have := twist_le q q₁ ψ ((P.pa : ℝ) / P.pb) t hq0 hq1 (by linarith) hq₁1 hcq (by rw [hp1])
      rw [hp1] at this; rw [hp1]; unfold Ftw; exact this) (Ftw_per q ψ 1) b u hu0 hu1
  rw [mul_one] at key
  refine le_trans ?_ key
  have hk_lt : ∀ x ∈ X, kx x < 2 ^ b := by
    intro x hx
    have hx1 := (hX x hx).2
    simp only [kx]
    rw [Nat.floor_lt (by have := (hX x hx).1; positivity)]
    push_cast; nlinarith
  have e : ∑ x ∈ X, ∏ j ∈ range b, ‖g q (2 ^ j * x + ψ)‖ =
      ∑ k ∈ X.image kx, ∏ i ∈ range b, Ftw q ψ 1 ((k + u k) / 2 ^ (i + 1)) := by
    rw [sum_image hinj]
    apply sum_congr rfl; intro x hx
    rw [prod_reflectT, hu x hx]
    apply prod_congr rfl; intro i _
    unfold Ftw
    rw [Real.rpow_one]; congr 3; simp only [ux]; ring
  rw [e]
  unfold BvarF
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.1 hk; exact mem_range.2 (hk_lt x hx)
  · intro k _ _; apply prod_nonneg; intro i _; exact Ftw_nonneg _ _ _ _

/-! ## symmetry and periodicity -/

lemma whatT_neg (q ψ : ℝ) (L : ℕ) (t : ℝ) : ‖whatT q ψ L (-t)‖ = ‖whatT q (-ψ) L t‖ := by
  rw [norm_whatT, norm_whatT]
  apply prod_congr rfl; intro j _
  rw [← g_neg]; congr 2; ring

lemma whatT_add_nat (q ψ : ℝ) (L : ℕ) (t : ℝ) (k : ℕ) : whatT q ψ L (t + k) = whatT q ψ L t := by
  unfold whatT
  apply prod_congr rfl; intro j _
  rw [show (2 : ℝ) ^ j * (t + k) + ψ = 2 ^ j * t + ψ + ((2 ^ j * k : ℕ) : ℝ) by push_cast; ring, g_add_nat]

/-- reindexing `h ↦ −h mod N` (the twist changes sign) -/
lemma reindex_negT (L Q : ℕ) (q ψ : ℝ) :
    ∑ h ∈ range (2 ^ L), ‖whatT q ψ L (h / 2 ^ L)‖ * ‖SL L (-(h / 2 ^ L)) - SQ L Q (-(h / 2 ^ L))‖ =
      ∑ h ∈ range (2 ^ L), ‖whatT q (-ψ) L (h / 2 ^ L)‖ * ‖SL L (h / 2 ^ L) - SQ L Q (h / 2 ^ L)‖ := by
  set N := 2 ^ L
  have hN : 0 < N := by positivity
  apply sum_nbij' (fun h => (N - h) % N) (fun h => (N - h) % N)
  · intro h _; exact mem_range.2 (Nat.mod_lt _ hN)
  · intro h _; exact mem_range.2 (Nat.mod_lt _ hN)
  · intro h hh; have := mem_range.1 hh
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - h < N), Nat.mod_eq_of_lt (by omega : N - (N - h) < N)]; omega
  · intro h hh; have := mem_range.1 hh
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - h < N), Nat.mod_eq_of_lt (by omega : N - (N - h) < N)]; omega
  · intro h hh
    have hh' := mem_range.1 hh
    have hN' : ((N : ℕ) : ℝ) = (2 : ℝ) ^ L := by simp [N]
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      have h00 : (N - 0) % N = 0 := by simp
      rw [h00]
      have := whatT_neg q ψ L 0
      rw [neg_zero] at this
      simp only [Nat.cast_zero, zero_div, neg_zero]
      rw [this]
    · have hm : (N - h) % N = N - h := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have e : ((N - h : ℕ) : ℝ) / 2 ^ L = -((h : ℝ) / 2 ^ L) + 1 := by
        rw [Nat.cast_sub hh'.le, hN']; field_simp; ring
      have hw : whatT q (-ψ) L (-((h : ℝ) / 2 ^ L) + 1) = whatT q (-ψ) L (-((h : ℝ) / 2 ^ L)) := by
        have := whatT_add_nat q (-ψ) L (-((h : ℝ) / 2 ^ L)) 1
        simpa using this
      rw [e, hw, whatT_neg, neg_neg, delta_add_one]

end E5
