import ErdosE0.AtomSparse
import ErdosE0.Distort

/-!
# Theorem 9.4 set-up: exponents, the map `a ↦ 2^a`, and block counting

* `pushforward_pi`: a map with equal fibres pushes the uniform law on `s^K` to the uniform law on
  `(φ s)^K`.
* `pow2`: `ZMod M → (ZMod p)ˣ`, `a ↦ 2^a`, a homomorphism when `d(p) ∣ M`.
* `count_block`: the number of `v ∈ I^K` (`I` an additive subgroup of `ZMod M`) with
  `∑ x_k 2^{v_k} = c` is `|I|^K cnt(2^I, x, c) / |2^I|^K`.
-/

namespace Erdos10.E0

open Finset

/-- **Equal fibres push uniform to uniform**, coordinatewise. -/
theorem pushforward_pi {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (φ : α → β)
    (m : ℕ) (hφ : ∀ b ∈ s.image φ, (s.filter (fun a => φ a = b)).card = m) (K : ℕ)
    (F : (Fin K → β) → ℝ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin K => s), F (fun k => φ (a k)) =
      (m : ℝ) ^ K * ∑ b ∈ Fintype.piFinset (fun _ : Fin K => s.image φ), F b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a k => φ (a k))
    (t := Fintype.piFinset (fun _ : Fin K => s.image φ))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F b) (fun a ha => by rw [(Finset.mem_filter.1 ha).2])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have : (Fintype.piFinset (fun _ : Fin K => s)).filter (fun a => (fun k => φ (a k)) = b) =
        Fintype.piFinset (fun k : Fin K => s.filter (fun a => φ a = b k)) := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
      constructor
      · rintro ⟨h1, h2⟩ k; exact ⟨h1 k, h2 k⟩
      · intro h; exact ⟨fun k => (h k).1, fun k => (h k).2⟩
    rw [this, Fintype.card_piFinset]
    rw [Fintype.mem_piFinset] at hb
    rw [Finset.prod_congr rfl (fun k _ => hφ (b k) (hb k)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast; ring
  · intro a ha
    rw [Fintype.mem_piFinset] at ha ⊢
    exact fun k => Finset.mem_image_of_mem φ (ha k)

theorem card_eq_fiber_mul {α β : Type*} [DecidableEq β] (s : Finset α) (φ : α → β) (m : ℕ)
    (hφ : ∀ b ∈ s.image φ, (s.filter (fun a => φ a = b)).card = m) :
    s.card = m * (s.image φ).card := by
  rw [Finset.card_eq_sum_card_image φ s, Finset.sum_congr rfl hφ, Finset.sum_const, smul_eq_mul,
    mul_comm]

open Classical in
/-- **Hom pushforward**: for a homomorphism `φ` on a finite additive group and an additive subgroup
`J`, averaging `F(φ v_1, …, φ v_K)` over `v ∈ J^K` is averaging `F` over `(φ J)^K`. -/
theorem avg_hom_pi {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [CommGroup B]
    [Fintype B] [DecidableEq B] (φ : Multiplicative A →* B) (J : AddSubgroup A) (K : ℕ)
    (F : (Fin K → B) → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin K => Finset.univ.filter (· ∈ J)),
        F (fun k => φ (Multiplicative.ofAdd (v k)))) / ((Finset.univ.filter (· ∈ J)).card : ℝ) ^ K =
      (∑ h ∈ Fintype.piFinset (fun _ : Fin K =>
          Finset.univ.filter (· ∈ (AddSubgroup.toSubgroup J).map φ)), F h) /
        ((Finset.univ.filter (· ∈ (AddSubgroup.toSubgroup J).map φ)).card : ℝ) ^ K := by
  classical
  set s := Finset.univ.filter (· ∈ J)
  set ψ : A → B := fun a => φ (Multiplicative.ofAdd a)
  have himg : s.image ψ = Finset.univ.filter (· ∈ (AddSubgroup.toSubgroup J).map φ) := by
    ext b
    simp only [s, ψ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subgroup.mem_map, AddSubgroup.toSubgroup]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨Multiplicative.ofAdd a, ha, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.toAdd, hy, rfl⟩
  set m := (s.filter (fun a => ψ a = 1)).card
  have hfib : ∀ b ∈ s.image ψ, (s.filter (fun a => ψ a = b)).card = m := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have haJ : a ∈ J := by simpa [s] using ha
    symm
    apply Finset.card_nbij' (fun x => a + x) (fun y => -a + y)
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      simp only [s, ψ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨J.add_mem haJ hx.1, ?_⟩
      rw [ofAdd_add, map_mul, hx.2, mul_one]
    · intro y hy
      rw [Finset.mem_coe] at hy ⊢
      simp only [s, ψ, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨J.add_mem (J.neg_mem haJ) hy.1, ?_⟩
      rw [ofAdd_add, map_mul, hy.2, ofAdd_neg, map_inv, inv_mul_cancel]
    · intro x _; simp
    · intro y _; simp
  have hcard : s.card = m * (s.image ψ).card := by
    rw [Finset.card_eq_sum_card_image ψ s, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hpush := pushforward_pi s ψ m hfib K F
  rw [himg] at hpush hcard
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : s.card = 0 := by rw [hcard, h, zero_mul]
      have h0 : (0 : A) ∈ s := by simp [s]
      rw [Finset.card_eq_zero] at this
      rw [this] at h0; simp at h0
    · exact_mod_cast h
  change (∑ v ∈ Fintype.piFinset (fun _ : Fin K => s), F (fun k => ψ (v k))) / (s.card : ℝ) ^ K = _
  rw [hpush, hcard, Nat.cast_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero K hm.ne')]

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have hp := (Fact.out : p.Prime)
  rcases (Nat.dvd_prime Nat.prime_two).1 this with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact hp2 h1

/-- `2` as a unit modulo an odd prime. -/
noncomputable def u2 (hp2 : p ≠ 2) : (ZMod p)ˣ := Units.mk0 2 (two_ne_zero_zmod hp2)

theorem orderOf_u2 (hp2 : p ≠ 2) : orderOf (u2 hp2) = ordTwo p := by
  rw [ordTwo, ← orderOf_units]; rfl

/-- `a ↦ 2^a` on `ZMod M`. -/
noncomputable def pow2 (hp2 : p ≠ 2) {M : ℕ} (a : ZMod M) : (ZMod p)ˣ := u2 hp2 ^ a.val

theorem pow_mod_of_orderOf_dvd {G : Type*} [Monoid G] {g : G} {M : ℕ} (h : orderOf g ∣ M) (n : ℕ) :
    g ^ (n % M) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n M, pow_add, pow_mul]
  rw [orderOf_dvd_iff_pow_eq_one.1 h, one_pow, mul_one]

theorem pow2_add (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (a b : ZMod M) :
    pow2 hp2 (a + b) = pow2 hp2 a * pow2 hp2 b := by
  unfold pow2
  rw [ZMod.val_add, pow_mod_of_orderOf_dvd (by rw [orderOf_u2]; exact hM), pow_add]

theorem pow2_zero (hp2 : p ≠ 2) {M : ℕ} : pow2 hp2 (0 : ZMod M) = 1 := by
  simp [pow2]

theorem pow2_neg (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (a : ZMod M) :
    pow2 hp2 (-a) = (pow2 hp2 a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow2_add hp2 hM, neg_add_cancel, pow2_zero]

theorem pow2_natCast (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (n : ℕ) :
    pow2 hp2 (n : ZMod M) = u2 hp2 ^ n := by
  unfold pow2
  rw [ZMod.val_natCast, pow_mod_of_orderOf_dvd (by rw [orderOf_u2]; exact hM)]

/-- `2^a` as a monoid hom. -/
noncomputable def pow2Hom (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) :
    Multiplicative (ZMod M) →* (ZMod p)ˣ where
  toFun a := pow2 hp2 a.toAdd
  map_one' := pow2_zero hp2
  map_mul' a b := pow2_add hp2 hM a.toAdd b.toAdd

@[simp] theorem pow2Hom_apply (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (a : ZMod M) :
    pow2Hom hp2 hM (Multiplicative.ofAdd a) = pow2 hp2 a := rfl

/-- The subgroup `2^I` for an additive subgroup `I ≤ ZMod M`. -/
noncomputable def imgSub (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M)
    (I : AddSubgroup (ZMod M)) : Subgroup (ZMod p)ˣ :=
  (AddSubgroup.toSubgroup I).map (pow2Hom hp2 hM)

theorem mem_imgSub (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M) (I : AddSubgroup (ZMod M))
    (h : (ZMod p)ˣ) : h ∈ imgSub hp2 hM I ↔ ∃ x ∈ I, pow2 hp2 x = h := by
  simp only [imgSub, Subgroup.mem_map, AddSubgroup.toSubgroup]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.toAdd, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨Multiplicative.ofAdd x, hx, rfl⟩

open Classical in
/-- `I` as a finset. -/
noncomputable def finI {M : ℕ} [NeZero M] (I : AddSubgroup (ZMod M)) : Finset (ZMod M) :=
  Finset.univ.filter (· ∈ I)

theorem image_pow2_finI (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M)
    (I : AddSubgroup (ZMod M)) : (finI I).image (pow2 hp2) = subFinset (imgSub hp2 hM I) := by
  classical
  ext h
  simp [finI, mem_subFinset, mem_imgSub]

theorem fiber_pow2_finI (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M)
    (I : AddSubgroup (ZMod M)) :
    ∀ b ∈ (finI I).image (pow2 hp2), ((finI I).filter (fun a => pow2 hp2 a = b)).card =
      ((finI I).filter (fun a => pow2 hp2 a = 1)).card := by
  classical
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  have haI : a ∈ I := by simpa [finI] using ha
  symm
  apply Finset.card_nbij' (fun x => a + x) (fun y => -a + y)
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    simp only [finI, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨I.add_mem haI hx.1, by rw [pow2_add hp2 hM, hx.2, mul_one]⟩
  · intro y hy
    rw [Finset.mem_coe] at hy ⊢
    simp only [finI, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨I.add_mem (I.neg_mem haI) hy.1, by rw [pow2_add hp2 hM, hy.2, pow2_neg hp2 hM,
      inv_mul_cancel]⟩
  · intro x _; simp
  · intro y _; simp

/-- **Block counting**: `Pr_{v ∈ I^K}(∑ x_k 2^{v_k} = c) = cnt(2^I, x, c) / |2^I|^K`. -/
theorem count_block (hp2 : p ≠ 2) {M : ℕ} [NeZero M] (hM : ordTwo p ∣ M)
    (I : AddSubgroup (ZMod M)) {K : ℕ} (x : Fin K → ZMod p) (c : ZMod p) :
    (((Fintype.piFinset fun _ : Fin K => finI I).filter
        (fun v => ∑ k, x k * (pow2 hp2 (v k) : ZMod p) = c)).card : ℝ) / ((finI I).card : ℝ) ^ K =
      (cnt (imgSub hp2 hM I) x c : ℝ) / (Nat.card (imgSub hp2 hM I) : ℝ) ^ K := by
  have h := avg_hom_pi (pow2Hom hp2 hM) I K (fun b => if ∑ k, x k * (b k : ZMod p) = c then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at h
  simp only [pow2Hom_apply] at h
  rw [← card_subFinset, cnt]
  convert h using 4
  all_goals first
    | (unfold finI; congr; done)
    | (unfold subFinset imgSub; congr; done)

end Erdos10.E0
