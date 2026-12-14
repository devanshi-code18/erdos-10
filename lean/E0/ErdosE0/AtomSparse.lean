import ErdosE0.FlattenCore

/-!
# Lemma 9.1 (subgroup atom lemma), modulo BGK and polynomial BSG

* `μ = d⁻¹ 1_H` and its iterated self-convolutions `ν_j = μ^{*2^j}`; Parseval:
  `‖ν_j‖₂² = p⁻¹ ∑_t |μ̂(t)|^{2^{j+1}}`.
* `flattening`: for `d ≥ d₀(A)`, `‖ν * ν‖₂ < d^{-δ} ‖ν‖₂` whenever `‖ν‖₂^{-2} ≤ d^A` and
  `p ≥ d^{2A+2}` (`flatten_contra` with `e = d^δ`).
* `sparse_moment`: `p⁻¹ ∑_t |μ̂(t)|^{K} ≤ d^{-A}` for `K ≥ K_A`, `d ≥ d₀`, `p ≥ d^{2A+2}`.
* `atom_lemma`: Lemma 9.1.
-/

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- `H` as a subset of `ZMod p`. -/
noncomputable def Hset (H : Subgroup (ZMod p)ˣ) : Finset (ZMod p) :=
  (subFinset H).image (fun h : (ZMod p)ˣ => (h : ZMod p))

theorem card_Hset (H : Subgroup (ZMod p)ˣ) : (Hset H).card = Nat.card H := by
  rw [Hset, Finset.card_image_of_injective _ (fun a b h => Units.ext h), card_subFinset]

theorem mem_Hset {H : Subgroup (ZMod p)ˣ} {x : ZMod p} :
    x ∈ Hset H ↔ ∃ h : (ZMod p)ˣ, h ∈ H ∧ (h : ZMod p) = x := by
  simp only [Hset, Finset.mem_image, mem_subFinset]

/-- The uniform probability measure on `H`. -/
noncomputable def muH (H : Subgroup (ZMod p)ˣ) (x : ZMod p) : ℝ :=
  (Nat.card H : ℝ)⁻¹ * ind (Hset H) x

theorem muH_nonneg (H : Subgroup (ZMod p)ˣ) (x : ZMod p) : 0 ≤ muH H x := by
  unfold muH ind; split_ifs <;> positivity

theorem muH_sum (H : Subgroup (ZMod p)ˣ) : ∑ x, muH H x = 1 := by
  unfold muH ind
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    card_Hset]
  have : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  field_simp

theorem muH_le (H : Subgroup (ZMod p)ˣ) (x : ZMod p) : muH H x ≤ 1 / (Nat.card H : ℝ) := by
  unfold muH ind
  have : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  split_ifs <;> simp [this.le]

theorem muH_inv (H : Subgroup (ZMod p)ˣ) (h : (ZMod p)ˣ) (hh : h ∈ H) (x : ZMod p) :
    muH H ((h : ZMod p) * x) = muH H x := by
  unfold muH ind
  congr 1
  have : (h : ZMod p) * x ∈ Hset H ↔ x ∈ Hset H := by
    rw [mem_Hset, mem_Hset]
    constructor
    · rintro ⟨g, hg, e⟩
      refine ⟨h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, ?_⟩
      rw [Units.val_mul, e, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rintro ⟨g, hg, e⟩
      exact ⟨h * g, H.mul_mem hh hg, by rw [Units.val_mul, e]⟩
  simp only [this]

theorem fhat_muH (H : Subgroup (ZMod p)ˣ) (t : ZMod p) :
    fhat (muH H) t = expSum H t / (Nat.card H : ℂ) := by
  unfold fhat muH expSum ind
  have hsum : ∑ x : ZMod p, ((((Nat.card H : ℝ)⁻¹ * (if x ∈ Hset H then 1 else 0) : ℝ)) : ℂ) *
      ZMod.stdAddChar (t * x) = (Nat.card H : ℂ)⁻¹ * ∑ x ∈ Hset H, ZMod.stdAddChar (t * x) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Hset H)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun x => x ∉ Hset H)) (fun x hx => by
      simp only [Finset.mem_filter] at hx; simp [hx.2]), add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx]
  rw [hsum, div_eq_inv_mul]
  congr 1
  rw [Hset, Finset.sum_image (fun a _ b _ h => Units.ext h)]

theorem norm_fhat_muH (H : Subgroup (ZMod p)ˣ) (t : ZMod p) : ‖fhat (muH H) t‖ = muHat H t := by
  rw [fhat_muH, norm_div, Complex.norm_natCast, muHat]

/-- Properties of `ν_j = μ^{*2^j}`. -/
theorem selfConv_props (H : Subgroup (ZMod p)ˣ) (j : ℕ) :
    (∀ x, 0 ≤ selfConv (muH H) j x) ∧ (∑ x, selfConv (muH H) j x = 1) ∧
      (∀ x, selfConv (muH H) j x ≤ 1 / (Nat.card H : ℝ)) ∧
      (∀ h ∈ H, ∀ x, selfConv (muH H) j ((h : ZMod p) * x) = selfConv (muH H) j x) := by
  induction j with
  | zero => exact ⟨muH_nonneg H, muH_sum H, muH_le H, fun h hh x => muH_inv H h hh x⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨conv_nonneg h0 h0, by rw [selfConv, sum_conv, h1, mul_one], fun x => ?_, ?_⟩
    · have := conv_le_of_le h0 h2 x
      rw [h1, one_mul] at this
      exact this
    · intro h hh x
      simp only [selfConv, conv]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ ((h : (ZMod p)ˣ) : ZMod p) (Units.ne_zero h)) _ _
        (fun y => ?_)).symm
      change _ = selfConv (muH H) j ((h : ZMod p) * y) *
        selfConv (muH H) j ((h : ZMod p) * x - (h : ZMod p) * y)
      rw [h3 h hh, show (h : ZMod p) * x - (h : ZMod p) * y = (h : ZMod p) * (x - y) by ring,
        h3 h hh]

/-- **Parseval for the convolution powers**: `‖ν_j‖₂² = p⁻¹ ∑_t |μ̂(t)|^{2^{j+1}}`. -/
theorem l2sq_selfConv (H : Subgroup (ZMod p)ˣ) (j : ℕ) :
    l2sq (selfConv (muH H) j) = (1 / p) * ∑ t, muHat H t ^ (2 ^ (j + 1)) := by
  have hP := sum_norm_fhat_sq (selfConv (muH H) j)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [fhat_selfConv, norm_pow, norm_fhat_muH] at hP
  rw [show ∑ t, (muHat H t ^ 2 ^ j) ^ 2 = ∑ t, muHat H t ^ 2 ^ (j + 1) from
    Finset.sum_congr rfl fun t _ => by rw [← pow_mul, pow_succ]] at hP
  rw [hP]; field_simp

end Erdos10.E0

namespace Erdos10.E0

open Finset
open scoped Pointwise

theorem bsg_mono {C C' : ℕ} (hCC : C ≤ C') {K' : ℝ} (hK : 1 ≤ K') (x : ℝ) (hx : 0 ≤ x) :
    (C : ℝ) * K' ^ C * x ≤ C' * K' ^ C' * x := by
  have h1 : (C : ℝ) ≤ C' := by exact_mod_cast hCC
  have h2 : K' ^ C ≤ K' ^ C' := pow_le_pow_right₀ hK hCC
  gcongr

theorem rpow_nat_mul (d δ : ℝ) (hd : 0 ≤ d) (k : ℕ) : (d ^ δ) ^ k = d ^ (δ * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd]

set_option maxHeartbeats 2000000 in
/-- **Flattening** (`‖ν * ν‖₂ < d^{-δ} ‖ν‖₂`) for the convolution powers, for `d ≥ d₀`. -/
theorem flattening (hBSG : PolyBSG) (A : ℝ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ),
      d₀ ≤ (Nat.card H : ℝ) → (Nat.card H : ℝ) ^ (2 * A + 2) ≤ p →
      ∀ j : ℕ, 1 / l2sq (selfConv (muH H) j) ≤ (Nat.card H : ℝ) ^ A →
        l2 (conv (selfConv (muH H) j) (selfConv (muH H) j)) <
          (Nat.card H : ℝ) ^ (-δ) * l2 (selfConv (muH H) j) := by
  obtain ⟨C₀, hC₀⟩ := hBSG
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (4 * A + 4) (by norm_num : (1 : ℝ) < 2)
  set m := 14 * 1372 ^ J
  set N : ℕ := 6 + 30 * C + 90 * C * m
  set K0 : ℝ := 8 * C * 4 ^ C * (2 * (C : ℝ) ^ 3 * 4 ^ (3 * C)) ^ m
  set δ : ℝ := 1 / (4 * N + 8)
  have hδ : 0 < δ := by positivity
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hK0 : 1 ≤ K0 := by
    have h1 : (1 : ℝ) ≤ 2 * (C : ℝ) ^ 3 * 4 ^ (3 * C) := by
      have := one_le_pow₀ (n := 3) hCR
      have := one_le_pow₀ (n := 3 * C) (show (1 : ℝ) ≤ 4 by norm_num)
      nlinarith
    have h2 := one_le_pow₀ (n := m) h1
    have h3 := one_le_pow₀ (n := C) (show (1 : ℝ) ≤ 4 by norm_num)
    have : (1 : ℝ) ≤ 8 * C * 4 ^ C := by nlinarith
    nlinarith
  set d₀ : ℝ := max (K0 ^ 2 + 1) (max ((2 * C * 4 ^ C) ^ 4) ((8 : ℝ) ^ (4 * N + 8)))
  refine ⟨δ, hδ, d₀, ?_, ?_⟩
  · exact le_trans (by nlinarith) (le_max_left _ _)
  intro p _ H hd0 hp j hL
  set d : ℝ := ((Nat.card H : ℕ) : ℝ) with hd
  have hd1 : 1 ≤ d := le_trans (le_trans (by nlinarith) (le_max_left _ _)) hd0
  have hdpos : 0 < d := by linarith
  set e : ℝ := d ^ δ with he_def
  have hepos : 0 < e := Real.rpow_pos_of_pos hdpos _
  obtain ⟨h0, h1, h2, h3⟩ := selfConv_props H j
  by_contra hcon
  push_neg at hcon
  have hneg : l2 (selfConv (muH H) j) / e ≤ l2 (conv (selfConv (muH H) j) (selfConv (muH H) j)) := by
    rw [Real.rpow_neg hdpos.le, ← he_def] at hcon
    rw [div_eq_inv_mul]; exact hcon
  -- the parameter conditions
  have hNδ : (N : ℝ) * δ ≤ 1 / 4 := by
    rw [show δ = 1 / (4 * N + 8) from rfl, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have heN : e ^ N ≤ d ^ (1 / 4 : ℝ) := by
    rw [he_def, rpow_nat_mul d δ hdpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have he1 : 1 ≤ e := Real.one_le_rpow hd1 hδ.le
  have he8 : 8 ≤ e := by
    have : (8 : ℝ) ^ (4 * N + 8) ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd0
    have h := Real.rpow_le_rpow (by positivity) this hδ.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    have : ((4 * N + 8 : ℕ) : ℝ) * δ = 1 := by
      rw [show δ = 1 / (4 * N + 8) from rfl]; push_cast; field_simp
    rw [this, Real.rpow_one] at h
    exact h
  have hd14 : 2 * C * 4 ^ C ≤ d ^ (1 / 4 : ℝ) := by
    have : (2 * C * 4 ^ C : ℝ) ^ 4 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd0
    have h := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h
  have hsplit : d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) = d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hdpos]; norm_num
  have hDc_eq : (C : ℝ) * (4 * e ^ 30) ^ C = C * 4 ^ C * e ^ (30 * C) := by
    rw [mul_pow, ← pow_mul]; ring
  have he30 : e ^ (30 * C) ≤ e ^ N := pow_le_pow_right₀ he1 (by simp only [N]; omega)
  have hc2 : 2 * ((C : ℝ) * (4 * e ^ 30) ^ C) ≤ d ^ (1 / 2 : ℝ) := by
    rw [hDc_eq, ← hsplit]
    calc 2 * ((C : ℝ) * 4 ^ C * e ^ (30 * C)) = (2 * C * 4 ^ C) * e ^ (30 * C) := by ring
      _ ≤ d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
          gcongr
          exact he30.trans heN
  have hc3 : e ^ 4 < d := by
    rw [he_def, rpow_nat_mul d δ hdpos.le]
    have h4 : δ * (4 : ℕ) < 1 := by
      rw [show δ = 1 / (4 * N + 8) from rfl]; push_cast
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    have hd2 : 1 < d := by
      have : (K0 ^ 2 + 1 : ℝ) ≤ d := le_trans (le_max_left _ _) hd0
      nlinarith
    calc d ^ (δ * (4 : ℕ)) < d ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hd2 h4
      _ = d := Real.rpow_one d
  have hc4 : 8 * e ^ 6 * ((C : ℝ) * (4 * e ^ 30) ^ C) *
      (2 * ((C : ℝ) * (4 * e ^ 30) ^ C) ^ 3) ^ (14 * 1372 ^ J) < d := by
    have heq : 8 * e ^ 6 * ((C : ℝ) * (4 * e ^ 30) ^ C) *
        (2 * ((C : ℝ) * (4 * e ^ 30) ^ C) ^ 3) ^ (14 * 1372 ^ J) = K0 * e ^ N := by
      rw [hDc_eq]
      simp only [K0, N, m]
      ring
    rw [heq]
    have hK0d : K0 < d ^ (3 / 4 : ℝ) := by
      have hdK : K0 ^ 2 < d := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hd0)
      have : K0 < d ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.lt_sqrt (by linarith)).2 hdK
      exact this.trans_le (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
    calc K0 * e ^ N ≤ K0 * d ^ (1 / 4 : ℝ) := by gcongr
      _ < d ^ (3 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
          gcongr
      _ = d := by rw [← Real.rpow_add hdpos]; norm_num
  have hBSGp : ∀ (U : Finset (ZMod p)) (K' : ℝ), 1 ≤ K' → U.Nonempty →
      (U.card : ℝ) ^ 3 ≤ K' * (Finset.addEnergy U U : ℝ) →
        ∃ B ⊆ U, B.Nonempty ∧ (U.card : ℝ) ≤ C * K' ^ C * B.card ∧
          ((B - B).card : ℝ) ≤ C * K' ^ C * B.card := by
    intro U K' hK' hU hE
    obtain ⟨B, hBU, hB, h1, h2⟩ := hC₀ p U K' hK' hU hE
    exact ⟨B, hBU, hB, h1.trans (bsg_mono (le_max_left _ _) hK' _ (by positivity)),
      h2.trans (bsg_mono (le_max_left _ _) hK' _ (by positivity))⟩
  exact flatten_contra C hC1 hBSGp H (selfConv (muH H) j) h0 h1 h2 h3 A hA hL hp J
    (by exact_mod_cast hJ.le) e he8 hc2 hc3 hc4 hneg

end Erdos10.E0

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- Iterating the flattening: `‖μ^{*2^{J'}}‖₂² ≤ d^{-A}`, i.e.
`p⁻¹ ∑_t |μ̂(t)|^{2^{J'+1}} ≤ d^{-A}`, for `d ≥ d₀` and `p ≥ d^{2A+2}`. -/
theorem sparse_moment (hBSG : PolyBSG) (A : ℝ) (hA : 0 < A) :
    ∃ J' : ℕ, ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ),
      d₀ ≤ (Nat.card H : ℝ) → (Nat.card H : ℝ) ^ (2 * A + 2) ≤ p →
        (1 / p) * ∑ t, muHat H t ^ (2 ^ (J' + 1)) ≤ (Nat.card H : ℝ) ^ (-A) := by
  obtain ⟨δ, hδ, d₀, hd₀, hflat⟩ := flattening hBSG A hA
  refine ⟨⌈A / (2 * δ)⌉₊, d₀, hd₀, ?_⟩
  intro p _ H hd hp
  set d : ℝ := ((Nat.card H : ℕ) : ℝ) with hd_def
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hdpos : 0 < d := by linarith
  set ν := selfConv (muH H)
  -- monotonicity and contraction
  have hmono : ∀ j, l2sq (ν (j + 1)) ≤ l2sq (ν j) := by
    intro j
    obtain ⟨h0, h1, -, -⟩ := selfConv_props H j
    have := l2_conv_le (ν j) (ν j)
    rw [l1_eq_sum_of_nonneg h0, h1, one_mul] at this
    rw [← l2_sq, ← l2_sq]
    exact pow_le_pow_left₀ (l2_nonneg _) this 2
  have hcontr : ∀ j, 1 / l2sq (ν j) ≤ d ^ A → l2sq (ν (j + 1)) ≤ d ^ (-(2 * δ)) * l2sq (ν j) := by
    intro j hL
    have h := hflat p H hd hp j hL
    rw [← l2_sq, ← l2_sq]
    calc l2 (ν (j + 1)) ^ 2 = l2 (conv (ν j) (ν j)) ^ 2 := rfl
      _ ≤ (d ^ (-δ) * l2 (ν j)) ^ 2 := pow_le_pow_left₀ (l2_nonneg _) h.le 2
      _ = d ^ (-(2 * δ)) * l2 (ν j) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (d ^ (-δ)), ← Real.rpow_mul hdpos.le]; ring_nf
  have hl0 : l2sq (ν 0) ≤ 1 / d := by
    obtain ⟨h0, h1, h2, -⟩ := selfConv_props H 0
    exact l2sq_le_inv _ h0 h1 h2
  -- induction: l2sq ν_j ≤ max (d^{-A}) (d^{-1} d^{-2δ j})
  have hind : ∀ j : ℕ, l2sq (ν j) ≤ max (d ^ (-A)) (d ^ (-(1 + 2 * δ * j))) := by
    intro j
    induction j with
    | zero =>
      refine le_max_of_le_right ?_
      simp only [Nat.cast_zero, mul_zero, add_zero, Real.rpow_neg_one]
      rw [← one_div]; exact hl0
    | succ j ih =>
      have hpos := l2sq_pos (ν j) (selfConv_props H j).1 (selfConv_props H j).2.1
      by_cases hsmall : l2sq (ν j) < d ^ (-A)
      · exact le_max_of_le_left ((hmono j).trans hsmall.le)
      · push_neg at hsmall
        have hL : 1 / l2sq (ν j) ≤ d ^ A := by
          rw [div_le_iff₀ hpos]
          calc (1 : ℝ) = d ^ A * d ^ (-A) := by
                rw [← Real.rpow_add hdpos]; simp
            _ ≤ d ^ A * l2sq (ν j) := by gcongr
        refine (hcontr j hL).trans ?_
        have hd2δ : 0 ≤ d ^ (-(2 * δ)) := by positivity
        rcases le_max_iff.1 ih with h | h
        · calc d ^ (-(2 * δ)) * l2sq (ν j) ≤ d ^ (-(2 * δ)) * d ^ (-A) := by gcongr
            _ ≤ 1 * d ^ (-A) := by
                gcongr
                exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
        · refine le_max_of_le_right ?_
          calc d ^ (-(2 * δ)) * l2sq (ν j) ≤ d ^ (-(2 * δ)) * d ^ (-(1 + 2 * δ * j)) := by gcongr
            _ = d ^ (-(1 + 2 * δ * ((j + 1 : ℕ) : ℝ))) := by
                rw [← Real.rpow_add hdpos]; push_cast; ring_nf
  set J' := ⌈A / (2 * δ)⌉₊
  have hfinal : l2sq (ν J') ≤ d ^ (-A) := by
    refine (hind J').trans (max_le le_rfl ?_)
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have : A / (2 * δ) ≤ J' := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  rw [← l2sq_selfConv]
  exact hfinal

/-- `Pr ≤ 1`. -/
theorem prob_le_one (H : Subgroup (ZMod p)ˣ) {K : ℕ} (x : Fin K → ZMod p) (c : ZMod p) :
    (cnt H x c : ℝ) / (Nat.card H : ℝ) ^ K ≤ 1 := by
  have hd : (0 : ℝ) < (Nat.card H : ℝ) ^ K := by
    have : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    positivity
  rw [div_le_one hd]
  unfold cnt
  have h1 := Finset.card_filter_le (Fintype.piFinset fun _ : Fin K => subFinset H)
    (fun h => ∑ i, x i * ((h i : (ZMod p)ˣ) : ZMod p) = c)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_subFinset] at h1
  exact_mod_cast h1

/-- `1/p + p⁻¹ ∑_{t ≠ 0} |μ̂(t)|^K = p⁻¹ ∑_t |μ̂(t)|^K`. -/
theorem moment_full (H : Subgroup (ZMod p)ˣ) (K : ℕ) :
    1 / p + (1 / p) * ∑ t ∈ (Finset.univ.erase (0 : ZMod p)), muHat H t ^ K =
      (1 / p) * ∑ t, muHat H t ^ K := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), muHat_zero, one_pow]
  ring

omit [Fact p.Prime] in
/-- **Lemma 9.1** (subgroup atom lemma), modulo BGK (dense case) and polynomial BSG (sparse
case): for every `A > 2` there are an even `K_A` and `C_A` such that for every odd prime `p`,
every subgroup `H ≤ 𝔽_p^*` with `d = |H| ≥ 2`, every even `K ≥ K_A`, all cosets `x_i H` and
every `c`: `Pr(X_1 + ⋯ + X_K = c) ≤ 1/p + C_A d^{-A}`, and `≤ C_A d^{-A}` if `p ≥ d^{2A+2}`.
(The proof works for every `A > 0`, any `K ≥ K_A`, and any prime `p`.) -/
theorem atom_lemma (hBGK : BGK) (hBSG : PolyBSG) : AtomLemma := by
  intro A hA2
  have hA : 0 < A := by linarith
  obtain ⟨K₀, hK₀, C₀, hC₀, hdense⟩ := atom_dense hBGK A hA
  obtain ⟨J', d₀, hd₀, hsparse⟩ := sparse_moment hBSG A hA
  refine ⟨2 * max K₀ (2 ^ J'), even_two_mul _, max C₀ (max (d₀ ^ A) 1), ?_⟩
  intro p _ hp hp2 H hH2 K hK hKeven x c
  have : Fact p.Prime := ⟨hp⟩
  set d : ℝ := ((Nat.card H : ℕ) : ℝ) with hd_def
  have hd1 : 1 ≤ d := by rw [hd_def]; exact_mod_cast Nat.card_pos
  have hdpos : 0 < d := by linarith
  set Pr := (cnt H (fun i => (x i : ZMod p)) c : ℝ) / d ^ K
  have hdA : 0 < d ^ (-A) := Real.rpow_pos_of_pos hdpos _
  set CA := max C₀ (max (d₀ ^ A) 1)
  have hCA1 : 1 ≤ CA := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp0 : (0 : ℝ) < 1 / p := by positivity
  -- sparse-case bound
  have hsp : (d : ℝ) ^ (2 * A + 2) ≤ p → Pr ≤ CA * d ^ (-A) := by
    intro hpd
    by_cases hdd : d₀ ≤ d
    · have hm := hsparse p H hdd hpd
      have hK' : 2 ^ (J' + 1) ≤ K := by
        have : 2 ^ (J' + 1) = 2 * 2 ^ J' := by ring
        rw [this]; exact le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hK
      have h1 := prob_le_moment H (by have := Nat.one_le_two_pow (n := J' + 1); omega) x c
      rw [moment_full] at h1
      have h2 : (1 / p) * ∑ t, muHat H t ^ K ≤ (1 / p) * ∑ t, muHat H t ^ (2 ^ (J' + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => muHat_pow_antitone H t hK') hp0.le
      calc Pr ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ d ^ (-A) := hm
        _ ≤ CA * d ^ (-A) := le_mul_of_one_le_left hdA.le hCA1
    · push_neg at hdd
      have h1 : 1 ≤ d₀ ^ A * d ^ (-A) := by
        rw [Real.rpow_neg hdpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hdpos _)]
        exact Real.rpow_le_rpow hdpos.le hdd.le hA.le
      calc Pr ≤ 1 := prob_le_one H _ c
        _ ≤ d₀ ^ A * d ^ (-A) := h1
        _ ≤ CA * d ^ (-A) := by
            gcongr
            exact le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases hpd : (d : ℝ) ^ (2 * A + 2) ≤ p
  · have h := hsp hpd
    exact ⟨h.trans (by linarith), fun _ => h⟩
  · push_neg at hpd
    have hKK : K₀ ≤ K := le_trans (le_trans (le_max_left K₀ (2 ^ J')) (by omega)) hK
    have h := hdense p hp H hpd K hKK x c
    refine ⟨h.trans ?_, fun h' => absurd h' (not_le.2 hpd)⟩
    gcongr 1 / p + ?_ * _
    exact le_max_left _ _

end Erdos10.E0
