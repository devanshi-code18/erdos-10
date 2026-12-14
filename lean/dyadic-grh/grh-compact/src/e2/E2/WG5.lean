import E2.WG4

/-!
# Proposition 6.16(ii), part 5: characters modulo `2^K` of conductor `2^J`

For `χ` a Dirichlet character modulo `2^K`, `Per χ J` says `χ(x)` depends only on `x mod 2^J`.
If `Per χ J` with `r + s = J`, `s ≤ r`, then `h ↦ χ(1 + 2^r h)` is an additive character modulo
`2^s`: `χ(1 + 2^r h) = e(k h / 2^s)` with `k < 2^s` (`add_char`); `k` is odd when `¬ Per χ (J − 1)`
(`k_odd`). For odd `c`, `χ(c − 2^r v) = χ(c) e(ℓ_c v / 2^s)` with `ℓ_c = (−k c⁻¹) mod 2^s` (`twist`),
and `ℓ_c = ℓ_{c'}` forces `c ≡ c' (mod 2^s)` (`freq_inj`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks

variable {K : ℕ}

/-- `χ(x)` depends only on `x mod 2^J`. -/
def Per (χ : DirichletCharacter ℂ (2 ^ K)) (J : ℕ) : Prop :=
  ∀ x y : ℤ, (2 ^ J : ℤ) ∣ x - y → χ (x : ZMod (2 ^ K)) = χ (y : ZMod (2 ^ K))

theorem per_K (χ : DirichletCharacter ℂ (2 ^ K)) : Per χ K := by
  intro x y h
  congr 1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have : ((2 ^ K : ℕ) : ℤ) = 2 ^ K := by push_cast; ring
  rw [this]; exact (dvd_neg.mpr h).trans (by rw [neg_sub])

theorem per_mono (χ : DirichletCharacter ℂ (2 ^ K)) {J J' : ℕ} (h : J ≤ J') (hJ : Per χ J) : Per χ J' :=
  fun x y hxy => hJ x y ((pow_dvd_pow 2 h).trans hxy)

theorem chi_even (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (x : ℤ) (hx : 2 ∣ x) :
    χ (x : ZMod (2 ^ K)) = 0 := by
  apply MulChar.map_nonunit
  intro hu
  have hρ := hu.map (ZMod.castHom (dvd_pow_self 2 (by omega : K ≠ 0)) (ZMod 2))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mpr (by exact_mod_cast hx)] at hρ
  exact not_isUnit_zero hρ

theorem isUnit_odd (x : ℤ) (hx : ¬ 2 ∣ x) : IsUnit (x : ZMod (2 ^ K)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
  have h := Int.gcd_dvd_right x 2
  rcases (Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast h) with h1 | h1
  · exact h1
  · exfalso; apply hx; have := Int.gcd_dvd_left x 2; rw [h1] at this; exact_mod_cast this

theorem norm_chi_odd (χ : DirichletCharacter ℂ (2 ^ K)) (x : ℤ) (hx : ¬ 2 ∣ x) :
    ‖χ (x : ZMod (2 ^ K))‖ = 1 := by
  obtain ⟨u, hu⟩ := isUnit_odd (K := K) x hx
  rw [← hu]; exact χ.unit_norm_eq_one u

theorem norm_chi_le (χ : DirichletCharacter ℂ (2 ^ K)) (x : ZMod (2 ^ K)) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx; rw [χ.unit_norm_eq_one u]
  · rw [MulChar.map_nonunit χ hx, norm_zero]; norm_num

/-! ## Primitivity and the additive character -/

theorem prim_ne_one (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (J : ℕ) (hJ2 : 2 ≤ J)
    (hJ : Per χ J) (hJ' : ¬ Per χ (J - 1)) : χ ((1 + 2 ^ (J - 1) : ℤ) : ZMod (2 ^ K)) ≠ 1 := by
  obtain ⟨J₀, rfl⟩ : ∃ J₀, J = J₀ + 1 := ⟨J - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hJ' ⊢
  intro h1
  apply hJ'
  intro x y hxy
  by_cases h2 : (2 ^ (J₀ + 1) : ℤ) ∣ x - y
  · exact hJ x y h2
  by_cases hx : 2 ∣ x
  · have hy : 2 ∣ y := by
      have : (2 : ℤ) ∣ x - y := (dvd_pow_self 2 (by omega : J₀ ≠ 0)).trans hxy
      have := dvd_sub hx this; simpa using this
    rw [chi_even χ hK x hx, chi_even χ hK y hy]
  · obtain ⟨m, hm⟩ := hxy
    have hmodd : ¬ 2 ∣ m := by
      rintro ⟨m', rfl⟩; apply h2
      exact ⟨m', by rw [hm, pow_succ]; ring⟩
    have hdiv : (2 ^ (J₀ + 1) : ℤ) ∣ x * (1 + 2 ^ J₀) - y := by
      have e : x * (1 + 2 ^ J₀) - y = 2 ^ J₀ * (m + x) := by linear_combination hm
      obtain ⟨t, ht⟩ : 2 ∣ m + x := by omega
      rw [e, ht, pow_succ]; exact ⟨t, by ring⟩
    rw [← hJ _ _ hdiv]
    push_cast
    rw [map_mul]
    have : ((1 + 2 ^ J₀ : ℤ) : ZMod (2 ^ K)) = 1 + 2 ^ J₀ := by push_cast; ring
    rw [← this, h1, mul_one]

theorem ee_int_mul (x : ℝ) (n : ℤ) : ee (n * x) = ee x ^ n := by
  unfold ee
  rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem add_char (χ : DirichletCharacter ℂ (2 ^ K)) (r s : ℕ) (hJ : Per χ (r + s)) (hsr : s ≤ r) :
    ∃ k : ℕ, k < 2 ^ s ∧ ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s) := by
  set g : ℤ → ℂ := fun h => χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) with hg
  have gmul : ∀ h h', g (h + h') = g h * g h' := by
    intro h h'
    simp only [hg]
    rw [← map_mul, ← Int.cast_mul]
    apply hJ
    refine ⟨-(2 ^ (r - s) * h * h'), ?_⟩
    have : (2 : ℤ) ^ r * 2 ^ r = 2 ^ (r + s) * 2 ^ (r - s) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (-(h * h')) * this
  have g0 : g 0 = 1 := by simp [hg]
  have gper : ∀ h, g (h + 2 ^ s) = g h := by
    intro h; simp only [hg]; apply hJ; refine ⟨1, ?_⟩; rw [pow_add]; ring
  set ζ := g 1 with hζ
  have gnat : ∀ n : ℕ, g n = ζ ^ n := by
    intro n; induction n with
    | zero => simp [g0]
    | succ n ih => rw [Nat.cast_succ, gmul, ih, pow_succ]
  have hζs : ζ ^ (2 ^ s) = 1 := by
    rw [← gnat]; have := gper 0; rw [zero_add, g0] at this; exact_mod_cast this
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, zero_pow (by positivity)] at hζs; exact zero_ne_one hζs
  have gint : ∀ h : ℤ, g h = ζ ^ h := by
    intro h
    rcases Int.eq_nat_or_neg h with ⟨n, rfl | rfl⟩
    · rw [gnat, zpow_natCast]
    · have := gmul (-(n : ℤ)) n
      rw [neg_add_cancel, g0, gnat] at this
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left this.symm
  have hroot : Units.mk0 ζ hζ0 ∈ rootsOfUnity (2 ^ s) ℂ := by
    rw [_root_.mem_rootsOfUnity]; ext; simp [hζs]
  obtain ⟨k, hk, hke⟩ := (Complex.mem_rootsOfUnity (2 ^ s) _).mp hroot
  refine ⟨k, hk, fun h => ?_⟩
  change g h = _
  rw [gint h]
  have hee : ee ((k : ℝ) / 2 ^ s) = ζ := by
    rw [← show ((Units.mk0 ζ hζ0 : ℂˣ) : ℂ) = ζ from rfl, ← hke]
    unfold ee; congr 1; push_cast; ring
  rw [← hee, ← ee_int_mul]; congr 1; ring

theorem k_odd (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (r s k : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hJ' : ¬ Per χ (r + s - 1)) (hJ : Per χ (r + s))
    (hk : ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s)) : ¬ 2 ∣ k := by
  rintro ⟨k', rfl⟩
  apply prim_ne_one χ hK (r + s) (by omega) hJ hJ'
  have e : (1 + 2 ^ (r + s - 1) : ℤ) = 1 + 2 ^ r * (2 ^ (s - 1) : ℤ) := by
    rw [← pow_add]; congr 2; omega
  rw [e, hk]
  have : ((2 * k' : ℕ) : ℝ) * ((2 ^ (s - 1) : ℤ) : ℝ) / 2 ^ s = ((k' : ℤ) : ℝ) := by
    push_cast
    rw [show (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) by rw [← pow_succ']; congr 1; omega]
    field_simp
  rw [this]
  have := ee_add_int 0 k'; simp only [zero_add] at this; rw [this]; simp [ee]

/-! ## The twist by an odd shift -/

/-- An inverse of `c` modulo `2^J`. -/
noncomputable def cinv (J : ℕ) (c : ℤ) : ℤ := (((c : ZMod (2 ^ J))⁻¹).val : ℤ)

theorem cinv_spec (J : ℕ) (c : ℤ) (hc : ¬ 2 ∣ c) : (2 ^ J : ℤ) ∣ c * cinv J c - 1 := by
  have hu := isUnit_odd (K := J) c hc
  have h1 : (c : ZMod (2 ^ J)) * ((c : ZMod (2 ^ J))⁻¹) = 1 := ZMod.mul_inv_of_unit _ hu
  have h2 : ((c * cinv J c : ℤ) : ZMod (2 ^ J)) = ((1 : ℤ) : ZMod (2 ^ J)) := by
    push_cast; rw [cinv, Int.cast_natCast, ZMod.natCast_zmod_val, h1]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  push_cast at h2
  rw [← dvd_neg, neg_sub]; exact h2

/-- `ℓ_c = (−k c⁻¹) mod 2^s`. -/
noncomputable def freq (J s k : ℕ) (c : ℤ) : ℕ := ((-(k : ℤ) * cinv J c) % 2 ^ s).toNat

theorem freq_lt (J s k : ℕ) (c : ℤ) : freq J s k c < 2 ^ s := by
  unfold freq
  have h0 : 0 ≤ (-(k : ℤ) * cinv J c) % 2 ^ s := Int.emod_nonneg _ (by positivity)
  have h1 : (-(k : ℤ) * cinv J c) % 2 ^ s < ((2 ^ s : ℕ) : ℤ) := by
    push_cast; exact Int.emod_lt_of_pos _ (by positivity)
  omega

theorem twist (χ : DirichletCharacter ℂ (2 ^ K)) (r s k : ℕ) (hJ : Per χ (r + s))
    (hk : ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s))
    (c : ℤ) (hc : ¬ 2 ∣ c) (v : ℤ) :
    χ ((c - 2 ^ r * v : ℤ) : ZMod (2 ^ K)) =
      χ (c : ZMod (2 ^ K)) * ee ((freq (r + s) s k c : ℝ) * v / 2 ^ s) := by
  set c' := cinv (r + s) c
  have hcc := cinv_spec (r + s) c hc
  have h1 : χ ((c - 2 ^ r * v : ℤ) : ZMod (2 ^ K)) = χ ((c * (1 + 2 ^ r * (-(v * c'))) : ℤ) : ZMod (2 ^ K)) := by
    apply hJ
    obtain ⟨t, ht⟩ := hcc
    refine ⟨2 ^ r * v * t, ?_⟩
    rw [pow_add]; linear_combination (2 ^ r * v) * ht
  rw [h1, Int.cast_mul, map_mul, hk]
  congr 1
  -- `ℓ ≡ −k c'` modulo `2^s`
  have hmod : (freq (r + s) s k c : ℤ) = (-(k : ℤ) * c') % 2 ^ s := by
    unfold freq; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  obtain ⟨q, hq⟩ : (2 ^ s : ℤ) ∣ (-(k : ℤ) * c') - freq (r + s) s k c := by
    rw [hmod]; exact ⟨(-(k : ℤ) * c') / 2 ^ s, by rw [Int.emod_def]; ring⟩
  have : (k : ℝ) * ((-(v * c') : ℤ) : ℝ) / 2 ^ s = (freq (r + s) s k c : ℝ) * v / 2 ^ s + ((q * v : ℤ) : ℝ) := by
    have hq' : (-(k : ℝ) * (c' : ℝ)) - (freq (r + s) s k c : ℝ) = 2 ^ s * (q : ℝ) := by exact_mod_cast hq
    push_cast; field_simp; linear_combination (v : ℝ) * hq'
  rw [this, ee_add_int]

theorem freq_inj (r s k : ℕ) (hkodd : ¬ 2 ∣ k) (c₁ c₂ : ℤ) (h₁ : ¬ 2 ∣ c₁) (h₂ : ¬ 2 ∣ c₂)
    (he : freq (r + s) s k c₁ = freq (r + s) s k c₂) : (2 ^ s : ℤ) ∣ c₁ - c₂ := by
  set a := cinv (r + s) c₁
  set b := cinv (r + s) c₂
  have hs : (2 ^ s : ℤ) ∣ 2 ^ (r + s) := pow_dvd_pow 2 (by omega)
  have ha := hs.trans (cinv_spec (r + s) c₁ h₁)
  have hb := hs.trans (cinv_spec (r + s) c₂ h₂)
  have hab : (2 ^ s : ℤ) ∣ (k : ℤ) * (a - b) := by
    have e1 : ((freq (r + s) s k c₁ : ℕ) : ℤ) = ((freq (r + s) s k c₂ : ℕ) : ℤ) := by rw [he]
    unfold freq at e1
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))] at e1
    have h3 := Int.ModEq.dvd e1
    have : (k : ℤ) * (a - b) = -(k : ℤ) * b - (-(k : ℤ) * a) := by ring
    rw [this]; exact h3
  have hcop : IsCoprime (2 ^ s : ℤ) (k : ℤ) := by
    apply IsCoprime.pow_left
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    exact ⟨-(m : ℤ), 1, by rw [hm]; push_cast; ring⟩
  have hba : (2 ^ s : ℤ) ∣ a - b := hcop.dvd_of_dvd_mul_left hab
  have e : c₁ - c₂ = -(c₁ * (c₂ * b - 1)) + c₂ * (c₁ * a - 1) + c₁ * c₂ * (b - a) := by ring
  have hba' : (2 ^ s : ℤ) ∣ b - a := by rw [← neg_sub]; exact dvd_neg.mpr hba
  rw [e]
  exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hb _)) (dvd_mul_of_dvd_right ha _))
    (dvd_mul_of_dvd_right hba' _)

end Erdos10.E2.WG
