import E7.Cyclo

/-!
# E7 / Theorem 10.4, `k = 4`: algebraic and 2-adic characterization

`covered_quad_iff`: for `0 < x < y < z`, `{a, a+x, a+y, a+z}` is algebraically covered iff for some `s`
one of the matchings `(x, z−y)`, `(y, z−x)`, `(z, y−x)` has both differences of exact 2-adic order `s`
(`Ex s m : m % 2^{s+1} = 2^s`). `covered_quad_iff_pat`: iff at the first 2-adic level `j` where the gaps are
not all `≡ 0 (mod 2^{j+1})`, the four elements split `2+2` (one of three residue patterns mod `2^{j+1}`).
-/

open Polynomial Finset

namespace E7.Cyclo4

open E7.Cyclo

/-- **unit-circle lemma, four terms**: `1 + a + b + c = 0` with unit `a, b, c` splits into antipodal pairs -/
lemma unit_circle_four (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : 1 + a + b + c = 0) :
    (a = -1 ∧ c = -b) ∨ (b = -1 ∧ c = -a) ∨ (c = -1 ∧ b = -a) := by
  have haa : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have hbb : b * (starRingEnd ℂ) b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  have hc' : c = -1 - a - b := by linear_combination h
  rw [hc', map_sub, map_sub, map_neg, map_one] at hcc
  by_cases hs : 1 + a = 0
  · left
    have ha1 : a = -1 := by linear_combination hs
    exact ⟨ha1, by rw [hc', ha1]; ring⟩
  · have hs' : (starRingEnd ℂ) (1 + a) ≠ 0 := by
      rw [_root_.map_ne_zero]; exact hs
    have key : (starRingEnd ℂ) (1 + a) * ((b + 1) * (b + a)) = 0 := by
      rw [map_add, map_one]
      linear_combination b * hcc + haa - (1 + a + b) * hbb
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 hs'
    rcases mul_eq_zero.mp h0 with h1 | h1
    · right; left
      have hb1 : b = -1 := by linear_combination h1
      exact ⟨hb1, by rw [hc', hb1]; ring⟩
    · right; right
      have hba : b = -a := by linear_combination h1
      exact ⟨by rw [hc', hba]; ring, hba⟩

/-- exact 2-adic order `s` -/
def Ex (s m : ℕ) : Prop := m % 2 ^ (s + 1) = 2 ^ s

lemma Ex_iff (s m : ℕ) : Ex s m ↔ 2 ^ s ∣ m ∧ ¬ 2 ^ (s + 1) ∣ m := by
  unfold Ex
  rw [Nat.mod_pow_succ]
  have hlt : m % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hpos : 0 < 2 ^ s := by positivity
  have hb : m / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by norm_num)
  constructor
  · intro h
    have h1 : m % 2 ^ s = 0 := by
      have := congrArg (· % 2 ^ s) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_self] at this
      exact this
    refine ⟨Nat.dvd_of_mod_eq_zero h1, fun h2 => ?_⟩
    have h3 : m % 2 ^ (s + 1) = 0 := Nat.mod_eq_zero_of_dvd h2
    rw [Nat.mod_pow_succ, h1, zero_add] at h3
    rw [h1, zero_add] at h
    rw [h] at h3; omega
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_eq_zero_of_dvd h1, zero_add]
    have hne : m / 2 ^ s % 2 ≠ 0 := by
      intro h0; apply h2
      obtain ⟨q, hq⟩ := h1
      rw [hq, Nat.mul_div_cancel_left _ hpos] at h0
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
      exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩
    have : m / 2 ^ s % 2 = 1 := by omega
    rw [this, mul_one]

/-- `ζ_d^m = −1` iff `d ∣ 2m` and `d ∤ m` -/
lemma zeta_pow_eq_neg_one_iff (d m : ℕ) (hd : 0 < d) : zeta d ^ m = -1 ↔ d ∣ 2 * m ∧ ¬ d ∣ m := by
  have hp := zeta_prim d hd
  rw [← hp.pow_eq_one_iff_dvd, ← hp.pow_eq_one_iff_dvd, mul_comm, pow_mul]
  constructor
  · intro h; rw [h]; refine ⟨by norm_num, ?_⟩
    intro h1; norm_num at h1
  · rintro ⟨h1, h2⟩
    have : (zeta d ^ m - 1) * (zeta d ^ m + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linear_combination h) h2
    · linear_combination h

/-- `d ∣ 2m ∧ d ∤ m` for two numbers at once iff they have the same exact 2-adic order -/
lemma common_d_iff (m₁ m₂ : ℕ) :
    (∃ d : ℕ, 0 < d ∧ (d ∣ 2 * m₁ ∧ ¬ d ∣ m₁) ∧ (d ∣ 2 * m₂ ∧ ¬ d ∣ m₂)) ↔ ∃ s, Ex s m₁ ∧ Ex s m₂ := by
  constructor
  · rintro ⟨d, hd, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    set t := d.factorization 2
    set o := d / 2 ^ t
    have hdo : d = 2 ^ t * o := (Nat.ordProj_mul_ordCompl_eq_self d 2).symm
    have ho : ¬ 2 ∣ o := Nat.not_dvd_ordCompl Nat.prime_two hd.ne'
    have hcop : Nat.Coprime (2 ^ t) o :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho)
    have hocop : Nat.Coprime o 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho |>.symm
    -- generic step
    have step : ∀ m, d ∣ 2 * m → ¬ d ∣ m → 1 ≤ t ∧ Ex (t - 1) m := by
      intro m hm1 hm2
      have hom : o ∣ m := hocop.dvd_of_dvd_mul_left (hdo ▸ (Dvd.intro_left _ rfl : o ∣ 2 ^ t * o) |>.trans hm1)
      have h2t : 2 ^ t ∣ 2 * m := (Dvd.intro _ rfl : 2 ^ t ∣ 2 ^ t * o).trans (hdo ▸ hm1)
      have hnt : ¬ 2 ^ t ∣ m := fun h => hm2 (hdo ▸ hcop.mul_dvd_of_dvd_of_dvd h hom)
      have ht1 : 1 ≤ t := by
        by_contra h0; push_neg at h0
        have : t = 0 := by omega
        rw [this, pow_zero] at hnt; exact hnt (one_dvd _)
      refine ⟨ht1, (Ex_iff _ _).mpr ⟨?_, by rw [Nat.sub_add_cancel ht1]; exact hnt⟩⟩
      rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm] at h2t
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2t
    exact ⟨t - 1, (step m₁ h1 h2).2, (step m₂ h3 h4).2⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨hd1, hnd1⟩ := (Ex_iff s m₁).mp h1
    obtain ⟨hd2, hnd2⟩ := (Ex_iff s m₂).mp h2
    refine ⟨2 ^ (s + 1), by positivity, ⟨?_, hnd1⟩, ⟨?_, hnd2⟩⟩
    · obtain ⟨q, hq⟩ := hd1; exact ⟨q, by rw [hq, pow_succ]; ring⟩
    · obtain ⟨q, hq⟩ := hd2; exact ⟨q, by rw [hq, pow_succ]; ring⟩

/-- `f_{{a,a+x,a+y,a+z}} = 1 + X^x + X^y + X^z` -/
lemma fA_quad (a x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h : ({a, a + x, a + y, a + z} : Finset ℕ).Nonempty) :
    fA {a, a + x, a + y, a + z} h = 1 + X ^ x + X ^ y + X ^ z := by
  have hmin : ({a, a + x, a + y, a + z} : Finset ℕ).min' h = a := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    apply Finset.le_min'; intro w hw; simp at hw; omega
  unfold fA; rw [hmin]
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair (by omega)]
  simp only [Nat.sub_self, pow_zero, Nat.add_sub_cancel_left]
  ring

lemma zeta_pow_sub (d m n : ℕ) (hmn : m ≤ n) : zeta d ^ n = zeta d ^ m * zeta d ^ (n - m) := by
  rw [← pow_add, Nat.add_sub_cancel' hmn]

/-- **Theorem 10.4, `k = 4`, algebraic part** -/
theorem covered_quad_iff (a x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    covered {a, a + x, a + y, a + z} ↔
      ∃ s, (Ex s x ∧ Ex s (z - y)) ∨ (Ex s y ∧ Ex s (z - x)) ∨ (Ex s z ∧ Ex s (y - x)) := by
  have hne : ({a, a + x, a + y, a + z} : Finset ℕ).Nonempty := by simp
  rw [covered_iff_root _ hne, fA_quad a x y z hx hxy hyz hne]
  simp only [map_add, map_one, map_pow, aeval_X]
  constructor
  · rintro ⟨d, hd, hroot⟩
    have hz1 := zeta_pow_sub d y z hyz.le
    have hz2 := zeta_pow_sub d x z (hxy.trans hyz).le
    have hz3 := zeta_pow_sub d x y hxy.le
    have hu : ∀ m, zeta d ^ m ≠ 0 := fun m => pow_ne_zero _ (by
      intro h0; have := norm_zeta_pow d hd 1; rw [pow_one, h0, norm_zero] at this; norm_num at this)
    rcases unit_circle_four _ _ _ (norm_zeta_pow d hd x) (norm_zeta_pow d hd y) (norm_zeta_pow d hd z) hroot with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e2 : zeta d ^ (z - y) = -1 := by
        rw [hz1] at h2; exact mul_left_cancel₀ (hu y) (by rw [h2]; ring)
      obtain ⟨s, hs1, hs2⟩ := (common_d_iff x (z - y)).mp
        ⟨d, hd, (zeta_pow_eq_neg_one_iff d x hd).mp h1, (zeta_pow_eq_neg_one_iff d _ hd).mp e2⟩
      exact ⟨s, Or.inl ⟨hs1, hs2⟩⟩
    · have e2 : zeta d ^ (z - x) = -1 := by
        rw [hz2] at h2; exact mul_left_cancel₀ (hu x) (by rw [h2]; ring)
      obtain ⟨s, hs1, hs2⟩ := (common_d_iff y (z - x)).mp
        ⟨d, hd, (zeta_pow_eq_neg_one_iff d y hd).mp h1, (zeta_pow_eq_neg_one_iff d _ hd).mp e2⟩
      exact ⟨s, Or.inr (Or.inl ⟨hs1, hs2⟩)⟩
    · have e2 : zeta d ^ (y - x) = -1 := by
        rw [hz3] at h2; exact mul_left_cancel₀ (hu x) (by rw [h2]; ring)
      obtain ⟨s, hs1, hs2⟩ := (common_d_iff z (y - x)).mp
        ⟨d, hd, (zeta_pow_eq_neg_one_iff d z hd).mp h1, (zeta_pow_eq_neg_one_iff d _ hd).mp e2⟩
      exact ⟨s, Or.inr (Or.inr ⟨hs1, hs2⟩)⟩
  · rintro ⟨s, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨d, hd, hd1, hd2⟩ := (common_d_iff x (z - y)).mpr ⟨s, h1, h2⟩
      refine ⟨d, hd, ?_⟩
      have e1 := (zeta_pow_eq_neg_one_iff d x hd).mpr hd1
      have e2 := (zeta_pow_eq_neg_one_iff d _ hd).mpr hd2
      rw [zeta_pow_sub d y z hyz.le, e1, e2]; ring
    · obtain ⟨d, hd, hd1, hd2⟩ := (common_d_iff y (z - x)).mpr ⟨s, h1, h2⟩
      refine ⟨d, hd, ?_⟩
      have e1 := (zeta_pow_eq_neg_one_iff d y hd).mpr hd1
      have e2 := (zeta_pow_eq_neg_one_iff d _ hd).mpr hd2
      rw [zeta_pow_sub d x z (hxy.trans hyz).le, e1, e2]; ring
    · obtain ⟨d, hd, hd1, hd2⟩ := (common_d_iff z (y - x)).mpr ⟨s, h1, h2⟩
      refine ⟨d, hd, ?_⟩
      have e1 := (zeta_pow_eq_neg_one_iff d z hd).mpr hd1
      have e2 := (zeta_pow_eq_neg_one_iff d _ hd).mpr hd2
      rw [zeta_pow_sub d x y hxy.le, e1, e2]; ring

/-! ### the 2-adic pattern form -/

lemma Ex_odd (j m s : ℕ) (hm : m % 2 = 1) : Ex s (2 ^ j * m) ↔ s = j := by
  rw [Ex_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2 ((Nat.pow_dvd_pow 2 (by omega : s + 1 ≤ j)).trans (Dvd.intro _ rfl))
    · -- 2^s ∣ 2^j m with s > j forces 2 ∣ m
      have : 2 ^ (j + 1) ∣ 2 ^ j * m := (Nat.pow_dvd_pow 2 (by omega : j + 1 ≤ s)).trans h1
      rw [pow_succ] at this
      have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) this
      omega
  · rintro rfl
    refine ⟨Dvd.intro _ rfl, fun h => ?_⟩
    rw [pow_succ] at h
    have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
    omega

lemma Ex_even (j m s : ℕ) (hm : m % 2 = 0) (h : Ex s (2 ^ j * m)) : j < s := by
  rw [Ex_iff] at h
  by_contra hle; push_neg at hle
  apply h.2
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hm
  rw [hr]
  exact (Nat.pow_dvd_pow 2 (by omega : s + 1 ≤ j + 1)).trans ⟨r, by rw [pow_succ]; ring⟩

lemma mod_scaled (j m : ℕ) : (2 ^ j * m) % 2 ^ (j + 1) = 2 ^ j * (m % 2) := by
  rw [pow_succ, Nat.mul_mod_mul_left]

/-- the three `2+2` patterns at level `j` -/
def Pat (j x y z : ℕ) : Prop :=
  (x % 2 ^ (j + 1) = 2 ^ j ∧ y % 2 ^ (j + 1) = 2 ^ j ∧ z % 2 ^ (j + 1) = 0) ∨
  (x % 2 ^ (j + 1) = 2 ^ j ∧ y % 2 ^ (j + 1) = 0 ∧ z % 2 ^ (j + 1) = 2 ^ j) ∨
  (x % 2 ^ (j + 1) = 0 ∧ y % 2 ^ (j + 1) = 2 ^ j ∧ z % 2 ^ (j + 1) = 2 ^ j)

/-- the matching condition -/
def CovQ (x y z : ℕ) : Prop := ∃ s, (Ex s x ∧ Ex s (z - y)) ∨ (Ex s y ∧ Ex s (z - x)) ∨ (Ex s z ∧ Ex s (y - x))

/-- scaled form: at a level where `x, y, z` are all divisible by `2^j` -/
lemma scaled_rel (j x' y' z' : ℕ) (hx : 0 < x') (hxy : x' < y') (hyz : y' < z') (hodd : ¬ (x' % 2 = 0 ∧ y' % 2 = 0 ∧ z' % 2 = 0)) :
    CovQ (2 ^ j * x') (2 ^ j * y') (2 ^ j * z') ↔ Pat j (2 ^ j * x') (2 ^ j * y') (2 ^ j * z') := by
  have hP : 0 < 2 ^ j := by positivity
  have e1 : 2 ^ j * z' - 2 ^ j * y' = 2 ^ j * (z' - y') := by rw [Nat.mul_sub]
  have e2 : 2 ^ j * z' - 2 ^ j * x' = 2 ^ j * (z' - x') := by rw [Nat.mul_sub]
  have e3 : 2 ^ j * y' - 2 ^ j * x' = 2 ^ j * (y' - x') := by rw [Nat.mul_sub]
  unfold CovQ Pat
  simp only [mod_scaled, e1, e2, e3]
  have hPne : 2 ^ j ≠ 0 := hP.ne'
  -- parities
  have px := Nat.mod_two_eq_zero_or_one x'
  have py := Nat.mod_two_eq_zero_or_one y'
  have pz := Nat.mod_two_eq_zero_or_one z'
  -- reduce `2^j * b = 2^j` and `2^j * b = 0` to `b = 1`, `b = 0`
  have hone : ∀ b : ℕ, 2 ^ j * b = 2 ^ j ↔ b = 1 := fun b => by
    constructor
    · intro h; exact Nat.eq_of_mul_eq_mul_left hP (by rw [h, mul_one])
    · rintro rfl; ring
  have hzero : ∀ b : ℕ, 2 ^ j * b = 0 ↔ b = 0 := fun b => by simp [hPne]
  simp only [hone, hzero]
  constructor
  · rintro ⟨s, h⟩
    -- a 3+1 split contradicts every matching
    by_contra hcon
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Nat.mod_two_eq_zero_or_one x' with hx0 | hx1
      · have hzy : (z' - y') % 2 = 1 := by omega
        have := Ex_even j x' s hx0 h1; have := (Ex_odd j _ s hzy).mp h2; omega
      · have hzy : (z' - y') % 2 = 0 := by omega
        have := (Ex_odd j x' s hx1).mp h1; have := Ex_even j _ s hzy h2; omega
    · rcases Nat.mod_two_eq_zero_or_one y' with hy0 | hy1
      · have hzx : (z' - x') % 2 = 1 := by omega
        have := Ex_even j y' s hy0 h1; have := (Ex_odd j _ s hzx).mp h2; omega
      · have hzx : (z' - x') % 2 = 0 := by omega
        have := (Ex_odd j y' s hy1).mp h1; have := Ex_even j _ s hzx h2; omega
    · rcases Nat.mod_two_eq_zero_or_one z' with hz0 | hz1
      · have hyx : (y' - x') % 2 = 1 := by omega
        have := Ex_even j z' s hz0 h1; have := (Ex_odd j _ s hyx).mp h2; omega
      · have hyx : (y' - x') % 2 = 0 := by omega
        have := (Ex_odd j z' s hz1).mp h1; have := Ex_even j _ s hyx h2; omega
  · intro h
    refine ⟨j, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨(Ex_odd j x' j h1).mpr rfl, (Ex_odd j _ j (by omega)).mpr rfl⟩
    · left; exact ⟨(Ex_odd j x' j h1).mpr rfl, (Ex_odd j _ j (by omega)).mpr rfl⟩
    · right; left; exact ⟨(Ex_odd j y' j h2).mpr rfl, (Ex_odd j _ j (by omega)).mpr rfl⟩

lemma level_rep (j x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hdiv : 2 ^ j ∣ x ∧ 2 ^ j ∣ y ∧ 2 ^ j ∣ z) (hnot : ¬ (2 ^ (j + 1) ∣ x ∧ 2 ^ (j + 1) ∣ y ∧ 2 ^ (j + 1) ∣ z)) :
    CovQ x y z ↔ Pat j x y z := by
  obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ := hdiv
  have hP : 0 < 2 ^ j := by positivity
  subst hx' hy' hz'
  have h1 : 0 < x' := Nat.pos_of_mul_pos_left hx
  have h2 : x' < y' := Nat.lt_of_mul_lt_mul_left hxy
  have h3 : y' < z' := Nat.lt_of_mul_lt_mul_left hyz
  have hodd : ¬ (x' % 2 = 0 ∧ y' % 2 = 0 ∧ z' % 2 = 0) := by
    rintro ⟨a1, a2, a3⟩
    apply hnot
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pow_succ]
      first
      | (obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero a1; exact ⟨r, by rw [hr]; ring⟩)
      | (obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero a2; exact ⟨r, by rw [hr]; ring⟩)
      | (obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero a3; exact ⟨r, by rw [hr]; ring⟩)
  exact scaled_rel j x' y' z' h1 h2 h3 hodd

lemma dvd_of_mod_cases (j x : ℕ) (h : x % 2 ^ (j + 1) = 2 ^ j ∨ x % 2 ^ (j + 1) = 0) : 2 ^ j ∣ x := by
  rw [← Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.le_succ j))]
  rcases h with h | h <;> rw [h]
  exact dvd_zero _

lemma not_dvd_of_mod (j x : ℕ) (h : x % 2 ^ (j + 1) = 2 ^ j) : ¬ 2 ^ (j + 1) ∣ x := by
  intro hd; rw [Nat.mod_eq_zero_of_dvd hd] at h; exact absurd h.symm (by positivity)

/-- **`k = 4`, 2-adic form**: covered iff the first 2-adic split of the gaps is `2+2` -/
theorem covQ_iff_pat (x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    CovQ x y z ↔ ∃ j, Pat j x y z := by
  constructor
  · intro hc
    have hex : ∃ j, ¬ (2 ^ (j + 1) ∣ x ∧ 2 ^ (j + 1) ∣ y ∧ 2 ^ (j + 1) ∣ z) :=
      ⟨x, fun h => absurd (Nat.le_of_dvd hx h.1) (by
        have := Nat.lt_two_pow_self (n := x); rw [pow_succ]; omega)⟩
    classical
    set j := Nat.find hex
    have hj : ¬ (2 ^ (j + 1) ∣ x ∧ 2 ^ (j + 1) ∣ y ∧ 2 ^ (j + 1) ∣ z) := Nat.find_spec hex
    have hdiv : 2 ^ j ∣ x ∧ 2 ^ j ∣ y ∧ 2 ^ j ∣ z := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, pow_zero]; exact ⟨one_dvd _, one_dvd _, one_dvd _⟩
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push_neg at this
        rw [Nat.sub_add_cancel hpos] at this
        exact this
    exact ⟨j, (level_rep j x y z hx hxy hyz hdiv hj).mp hc⟩
  · rintro ⟨j, hp⟩
    have hdiv : 2 ^ j ∣ x ∧ 2 ^ j ∣ y ∧ 2 ^ j ∣ z := by
      unfold Pat at hp
      rcases hp with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
        exact ⟨dvd_of_mod_cases j x (by tauto), dvd_of_mod_cases j y (by tauto), dvd_of_mod_cases j z (by tauto)⟩
    have hnot : ¬ (2 ^ (j + 1) ∣ x ∧ 2 ^ (j + 1) ∣ y ∧ 2 ^ (j + 1) ∣ z) := by
      unfold Pat at hp
      rcases hp with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact fun h => not_dvd_of_mod j x a1 h.1
      · exact fun h => not_dvd_of_mod j x a1 h.1
      · exact fun h => not_dvd_of_mod j y a2 h.2.1
    exact (level_rep j x y z hx hxy hyz hdiv hnot).mpr hp

/-- **Theorem 10.4, `k = 4`**: `{a, a+x, a+y, a+z}` is covered iff some 2-adic level shows a `2+2` split -/
theorem covered_quad_iff_pat (a x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    covered {a, a + x, a + y, a + z} ↔ ∃ j, Pat j x y z := by
  rw [covered_quad_iff a x y z hx hxy hyz, ← covQ_iff_pat x y z hx hxy hyz]; rfl

end E7.Cyclo4
