import ErdosE0.Fourier

/-!
# Lemma 9.3 (two primes), modulo BGK and Bourgain–Chang (two prime factors)

Paper v22, Lemma 9.3 (`lem:cong-twoprime`): let `p ≠ p'` be odd primes, `N = p p'`,
`H ≤ (𝔽_p × 𝔽_{p'})^*` a subgroup with `|π₁ H| ≥ p^{1/10}` and `|π₂ H| ≥ p'^{1/10}`. There is an
absolute `η > 0` with `|μ̂_H(t)| ≪ N^{-η}` for every additive character `t` nonzero in both
components.

Proof as in the paper: if one prime is at most the other to the power `1/20` (unbalanced case),
average over the kernel of the projection to the small prime; it maps injectively into the
units modulo the large prime with size at least (large prime)`^{1/20}`, and BGK bounds each fibre
sum (`fibre_bound`). Otherwise both primes exceed `N^{1/21}` and both projections exceed
`N^{1/210}`: Bourgain–Chang (`BourgainChangTwoPrime`).
-/

namespace Erdos10.E0

open Finset

/-- Averaging over the kernel of `φ₁`: if `φ₂` is injective on `ker φ₁` and every fibre sum
`∑_{k ∈ ker φ₁} e(t₂ y φ₂(k))` is at most `B |ker φ₁|`, then the full sum is at most `B |G|`. -/
theorem fibre_bound {G M : Type*} [Group G] [Group M] [Fintype G] [DecidableEq G] {p' : ℕ} [NeZero p']
    (φ₁ : G →* M) (φ₂ : G →* (ZMod p')ˣ) (hinj : ∀ g, φ₁ g = 1 → φ₂ g = 1 → g = 1)
    (f : M → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) (t₂ : ZMod p') (B : ℝ)
    (hB : ∀ y : (ZMod p')ˣ, ‖expSum (φ₁.ker.map φ₂) (t₂ * (y : ZMod p'))‖ ≤ B * Nat.card φ₁.ker) :
    ‖∑ g : G, f (φ₁ g) * ZMod.stdAddChar (t₂ * (φ₂ g : ZMod p'))‖ ≤ B * Fintype.card G := by
  classical
  set Kr := φ₁.ker
  have hKpos : (0 : ℝ) < Nat.card Kr := by exact_mod_cast Nat.card_pos
  -- φ₂ restricted to the kernel is injective
  have hinjK : Set.InjOn φ₂ (Kr : Set G) := by
    intro a ha b hb hab
    have h1 : φ₁ (a * b⁻¹) = 1 := by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker] at ha hb
      rw [map_mul, map_inv, ha, hb]; simp
    have h2 : φ₂ (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab]; simp
    have := hinj _ h1 h2
    exact mul_inv_eq_one.1 this
  set F : G → ℂ := fun g => f (φ₁ g) * ZMod.stdAddChar (t₂ * (φ₂ g : ZMod p'))
  set kset : Finset G := Finset.univ.filter (· ∈ Kr)
  have hkcard : (kset.card : ℝ) = Nat.card Kr := by
    rw [show Nat.card Kr = Nat.card (Kr : Set G) from rfl, Nat.card_eq_card_toFinset]
    congr 2; ext x; simp [kset]
  -- averaging: ∑_g F g = |K|⁻¹ ∑_g ∑_{k ∈ K} F (g k)
  have havg : ∑ g : G, F g = (kset.card : ℂ)⁻¹ * ∑ g : G, ∑ k ∈ kset, F (g * k) := by
    rw [Finset.sum_comm]
    have : ∀ k ∈ kset, ∑ g : G, F (g * k) = ∑ g : G, F g := fun k _ =>
      Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun g => rfl)
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : (kset.card : ℂ) ≠ 0 := by
      have : (0 : ℝ) < kset.card := hkcard ▸ hKpos
      exact_mod_cast this.ne'
    field_simp
  -- each inner sum is f(φ₁ g) times a fibre exponential sum
  have hinner : ∀ g : G, ‖∑ k ∈ kset, F (g * k)‖ ≤ B * Nat.card Kr := by
    intro g
    have e : ∑ k ∈ kset, F (g * k) =
        f (φ₁ g) * expSum (Kr.map φ₂) (t₂ * (φ₂ g : ZMod p')) := by
      unfold expSum subFinset
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_nbij' (fun u => (Function.invFunOn φ₂ (Kr : Set G) u)) (fun k => φ₂ k)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_map] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        have := Function.invFunOn_mem (f := φ₂) (s := (Kr : Set G)) ⟨k, hk, rfl⟩
        simpa [kset] using this
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_map, kset] at hk ⊢
        exact ⟨k, hk, rfl⟩
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Subgroup.mem_map] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        exact Function.invFunOn_eq ⟨k, hk, rfl⟩
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, kset] at hk
        exact hinjK (Function.invFunOn_mem ⟨k, hk, rfl⟩) hk (Function.invFunOn_eq ⟨k, hk, rfl⟩)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_map] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        have hk' := Function.invFunOn_mem (f := φ₂) (s := (Kr : Set G)) ⟨k, hk, rfl⟩
        have heq := Function.invFunOn_eq (f := φ₂) (s := (Kr : Set G)) ⟨k, hk, rfl⟩
        simp only [F, map_mul, MonoidHom.mem_ker.1 hk', mul_one, Units.val_mul]
        rw [heq]
        congr 2
        ring
    rw [e, norm_mul]
    calc ‖f (φ₁ g)‖ * ‖expSum (Kr.map φ₂) (t₂ * (φ₂ g : ZMod p'))‖
        ≤ 1 * (B * Nat.card Kr) := by
          gcongr
          · exact hf _
          · exact hB (φ₂ g)
      _ = B * Nat.card Kr := one_mul _
  rw [havg, norm_mul, norm_inv, Complex.norm_natCast, hkcard]
  calc (Nat.card Kr : ℝ)⁻¹ * ‖∑ g : G, ∑ k ∈ kset, F (g * k)‖
      ≤ (Nat.card Kr : ℝ)⁻¹ * ∑ g : G, B * Nat.card Kr := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hinner g)
    _ = B * Fintype.card G := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end Erdos10.E0

namespace Erdos10.E0

open Finset

section TwoPrimeMain

variable {p p' : ℕ} [NeZero p] [NeZero p']

/-- First coordinate on `H`. -/
noncomputable def φfst (H : Subgroup (ZMod p × ZMod p')ˣ) : H →* (ZMod p)ˣ :=
  (Units.map (RingHom.fst (ZMod p) (ZMod p')).toMonoidHom).comp H.subtype

/-- Second coordinate on `H`. -/
noncomputable def φsnd (H : Subgroup (ZMod p × ZMod p')ˣ) : H →* (ZMod p')ˣ :=
  (Units.map (RingHom.snd (ZMod p) (ZMod p')).toMonoidHom).comp H.subtype

theorem range_φfst (H : Subgroup (ZMod p × ZMod p')ˣ) : (φfst H).range = proj₁ H := by
  rw [φfst, MonoidHom.range_comp, Subgroup.range_subtype]; rfl

theorem range_φsnd (H : Subgroup (ZMod p × ZMod p')ˣ) : (φsnd H).range = proj₂ H := by
  rw [φsnd, MonoidHom.range_comp, Subgroup.range_subtype]; rfl

theorem φ_inj (H : Subgroup (ZMod p × ZMod p')ˣ) (g : H) (h1 : φfst H g = 1) (h2 : φsnd H g = 1) :
    g = 1 := by
  apply Subtype.ext
  apply Units.ext
  have e1 := congrArg Units.val h1
  have e2 := congrArg Units.val h2
  simp only [φfst, φsnd, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coe_map,
    MonoidHom.coe_coe, RingHom.coe_fst, RingHom.coe_snd, Units.val_one] at e1 e2
  simp only [OneMemClass.coe_one, Units.val_one]
  exact Prod.ext e1 e2

open Classical in
theorem expSum2_eq_sum (H : Subgroup (ZMod p × ZMod p')ˣ) (t₁ : ZMod p) (t₂ : ZMod p') :
    expSum2 H t₁ t₂ = ∑ g : H, ZMod.stdAddChar (t₁ * ((φfst H g : (ZMod p)ˣ) : ZMod p)) *
      ZMod.stdAddChar (t₂ * ((φsnd H g : (ZMod p')ˣ) : ZMod p')) := by
  classical
  unfold expSum2
  rw [Finset.sum_subtype (p := (· ∈ H)) _ (fun x => by simp)]
  rfl

theorem card_units_lt (q : ℕ) [NeZero q] (hq : q.Prime) : Nat.card (ZMod q)ˣ < q := by
  have := Fact.mk hq
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  exact Nat.sub_lt hq.pos one_pos

theorem card_le_of_subgroup {M : Type*} [Group M] [Finite M] (K : Subgroup M) :
    Nat.card K ≤ Nat.card M := Subgroup.card_le_card_group K

/-- The kernel size bound used in the unbalanced case:
`|ker φ₁| ≥ |range φ₂| / |range φ₁|`, so `≥ p'^{1/10}/p`. -/
theorem card_ker_fst_ge (H : Subgroup (ZMod p × ZMod p')ˣ) (hp : p.Prime) :
    (Nat.card (proj₂ H) : ℝ) / p ≤ Nat.card (φfst H).ker := by
  have h1 := Subgroup.card_ker_mul_card_range (φfst H)
  rw [range_φfst] at h1
  have h2 : Nat.card (proj₂ H) ≤ Nat.card H := by
    rw [← range_φsnd]
    exact Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have h3 : Nat.card (proj₁ H) < p :=
    lt_of_le_of_lt (card_le_of_subgroup _) (card_units_lt p hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [div_le_iff₀ hp0]
  have : (Nat.card (proj₂ H) : ℝ) ≤ Nat.card (φfst H).ker * Nat.card (proj₁ H) := by
    exact_mod_cast h2.trans h1.symm.le
  calc (Nat.card (proj₂ H) : ℝ) ≤ Nat.card (φfst H).ker * Nat.card (proj₁ H) := this
    _ ≤ Nat.card (φfst H).ker * p := by gcongr

theorem card_ker_snd_ge (H : Subgroup (ZMod p × ZMod p')ˣ) (hp' : p'.Prime) :
    (Nat.card (proj₁ H) : ℝ) / p' ≤ Nat.card (φsnd H).ker := by
  have h1 := Subgroup.card_ker_mul_card_range (φsnd H)
  rw [range_φsnd] at h1
  have h2 : Nat.card (proj₁ H) ≤ Nat.card H := by
    rw [← range_φfst]
    exact Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have h3 : Nat.card (proj₂ H) < p' :=
    lt_of_le_of_lt (card_le_of_subgroup _) (card_units_lt p' hp')
  have hp0 : (0 : ℝ) < p' := by exact_mod_cast hp'.pos
  rw [div_le_iff₀ hp0]
  have : (Nat.card (proj₁ H) : ℝ) ≤ Nat.card (φsnd H).ker * Nat.card (proj₂ H) := by
    exact_mod_cast h2.trans h1.symm.le
  calc (Nat.card (proj₁ H) : ℝ) ≤ Nat.card (φsnd H).ker * Nat.card (proj₂ H) := this
    _ ≤ Nat.card (φsnd H).ker * p' := by gcongr

theorem card_map_ker (H : Subgroup (ZMod p × ZMod p')ˣ) :
    Nat.card ((φfst H).ker.map (φsnd H)) = Nat.card (φfst H).ker := by
  have hinj : Set.InjOn (φsnd H) ((φfst H).ker : Set H) := by
    intro a ha b hb hab
    have h1 : φfst H (a * b⁻¹) = 1 := by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker] at ha hb
      rw [map_mul, map_inv, ha, hb]; simp
    have h2 : φsnd H (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab]; simp
    exact mul_inv_eq_one.1 (φ_inj H _ h1 h2)
  rw [show Nat.card ((φfst H).ker.map (φsnd H)) = Nat.card ((φsnd H) '' ((φfst H).ker : Set H))
    from by rw [← Subgroup.coe_map]; rfl]
  exact Nat.card_image_of_injOn hinj

theorem card_map_ker' (H : Subgroup (ZMod p × ZMod p')ˣ) :
    Nat.card ((φsnd H).ker.map (φfst H)) = Nat.card (φsnd H).ker := by
  have hinj : Set.InjOn (φfst H) ((φsnd H).ker : Set H) := by
    intro a ha b hb hab
    have h2 : φsnd H (a * b⁻¹) = 1 := by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker] at ha hb
      rw [map_mul, map_inv, ha, hb]; simp
    have h1 : φfst H (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab]; simp
    exact mul_inv_eq_one.1 (φ_inj H _ h1 h2)
  rw [show Nat.card ((φsnd H).ker.map (φfst H)) = Nat.card ((φfst H) '' ((φsnd H).ker : Set H))
    from by rw [← Subgroup.coe_map]; rfl]
  exact Nat.card_image_of_injOn hinj

end TwoPrimeMain

end Erdos10.E0

namespace Erdos10.E0

open Finset

/-- `x^a ≤ x^b` for `x ≥ 1` and `a ≤ b`, and positivity helpers. -/
theorem rpow_le_rpow_of_one_le {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

/-- Unbalanced case, first prime small: if `p ≤ p'^{1/20}`, then
`|expSum2| ≤ C₁ |H| p'^{-η₁}` with BGK's constants for `ε = 1/20`. -/
theorem unbalanced_fst {p p' : ℕ} [NeZero p] [NeZero p'] (hp : p.Prime) (hp' : p'.Prime)
    {η₁ C₁ : ℝ}
    (hBGK : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ K : Subgroup (ZMod q)ˣ,
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ (Nat.card K : ℝ) →
        ∀ t : ZMod q, t ≠ 0 → ‖expSum K t‖ ≤ C₁ * (Nat.card K : ℝ) * (q : ℝ) ^ (-η₁))
    (hsmall : (p : ℝ) ≤ (p' : ℝ) ^ (1 / 20 : ℝ))
    (H : Subgroup (ZMod p × ZMod p')ˣ) (h₂ : (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H))
    (t₁ : ZMod p) (t₂ : ZMod p') (ht₂ : t₂ ≠ 0) :
    ‖expSum2 H t₁ t₂‖ ≤ C₁ * (p' : ℝ) ^ (-η₁) * Nat.card H := by
  classical
  have := Fact.mk hp'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp'1 : (1 : ℝ) ≤ p' := by exact_mod_cast hp'.one_lt.le
  -- kernel size ≥ p'^{1/20}
  have hker : (p' : ℝ) ^ (1 / 20 : ℝ) ≤ Nat.card (φfst H).ker := by
    have h1 := card_ker_fst_ge H hp
    calc (p' : ℝ) ^ (1 / 20 : ℝ) = (p' : ℝ) ^ (1 / 10 : ℝ) / (p' : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_sub (by linarith)]; norm_num
      _ ≤ (Nat.card (proj₂ H) : ℝ) / p := by
          apply div_le_div₀ (by positivity) h₂ hp0 hsmall
      _ ≤ _ := h1
  rw [expSum2_eq_sum]
  have hfb := fibre_bound (G := H) (φfst H) (φsnd H) (φ_inj H)
    (fun m => (ZMod.stdAddChar (t₁ * (m : ZMod p)) : ℂ))
    (fun m => by rw [ZMod.stdAddChar_apply, Circle.norm_coe]) t₂ (C₁ * (p' : ℝ) ^ (-η₁))
    (fun y => by
      have hK : (p' : ℝ) ^ (1 / 20 : ℝ) ≤ Nat.card ((φfst H).ker.map (φsnd H)) := by
        rw [card_map_ker]; exact hker
      have hne : t₂ * (y : ZMod p') ≠ 0 := mul_ne_zero ht₂ (Units.ne_zero y)
      have := hBGK p' hp' _ hK _ hne
      rw [card_map_ker] at this
      linarith)
  rw [Nat.card_eq_fintype_card]
  exact hfb

/-- Unbalanced case, second prime small. -/
theorem unbalanced_snd {p p' : ℕ} [NeZero p] [NeZero p'] (hp : p.Prime) (hp' : p'.Prime)
    {η₁ C₁ : ℝ}
    (hBGK : ∀ (q : ℕ) [NeZero q], q.Prime → ∀ K : Subgroup (ZMod q)ˣ,
      (q : ℝ) ^ (1 / 20 : ℝ) ≤ (Nat.card K : ℝ) →
        ∀ t : ZMod q, t ≠ 0 → ‖expSum K t‖ ≤ C₁ * (Nat.card K : ℝ) * (q : ℝ) ^ (-η₁))
    (hsmall : (p' : ℝ) ≤ (p : ℝ) ^ (1 / 20 : ℝ))
    (H : Subgroup (ZMod p × ZMod p')ˣ) (h₁ : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H))
    (t₁ : ZMod p) (t₂ : ZMod p') (ht₁ : t₁ ≠ 0) :
    ‖expSum2 H t₁ t₂‖ ≤ C₁ * (p : ℝ) ^ (-η₁) * Nat.card H := by
  classical
  have := Fact.mk hp
  have hp0 : (0 : ℝ) < p' := by exact_mod_cast hp'.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hker : (p : ℝ) ^ (1 / 20 : ℝ) ≤ Nat.card (φsnd H).ker := by
    have h1 := card_ker_snd_ge H hp'
    calc (p : ℝ) ^ (1 / 20 : ℝ) = (p : ℝ) ^ (1 / 10 : ℝ) / (p : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_sub (by linarith)]; norm_num
      _ ≤ (Nat.card (proj₁ H) : ℝ) / p' := by
          apply div_le_div₀ (by positivity) h₁ hp0 hsmall
      _ ≤ _ := h1
  rw [expSum2_eq_sum]
  have hfb := fibre_bound (G := H) (φsnd H) (φfst H) (fun g h2 h1 => φ_inj H g h1 h2)
    (fun m => (ZMod.stdAddChar (t₂ * (m : ZMod p')) : ℂ))
    (fun m => by rw [ZMod.stdAddChar_apply, Circle.norm_coe]) t₁ (C₁ * (p : ℝ) ^ (-η₁))
    (fun y => by
      have hK : (p : ℝ) ^ (1 / 20 : ℝ) ≤ Nat.card ((φsnd H).ker.map (φfst H)) := by
        rw [card_map_ker']; exact hker
      have hne : t₁ * (y : ZMod p) ≠ 0 := mul_ne_zero ht₁ (Units.ne_zero y)
      have := hBGK p hp _ hK _ hne
      rw [card_map_ker'] at this
      linarith)
  rw [Nat.card_eq_fintype_card]
  have e : ∑ g : H, ZMod.stdAddChar (t₁ * ((φfst H g : (ZMod p)ˣ) : ZMod p)) *
        ZMod.stdAddChar (t₂ * ((φsnd H g : (ZMod p')ˣ) : ZMod p')) =
      ∑ g : H, ZMod.stdAddChar (t₂ * ((φsnd H g : (ZMod p')ˣ) : ZMod p')) *
        ZMod.stdAddChar (t₁ * ((φfst H g : (ZMod p)ˣ) : ZMod p)) :=
    Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [e]
  exact hfb

/-- **Lemma 9.3** (`lem:cong-twoprime`), modulo BGK and Bourgain–Chang for two prime factors:
there are absolute `η > 0` and `C` such that for distinct primes `p, p'`, `N = p p'`, every
subgroup `H ≤ (ZMod p × ZMod p')ˣ` with `|π₁ H| ≥ p^{1/10}` and `|π₂ H| ≥ p'^{1/10}`, and every
`t = (t₁, t₂)` with `t₁ ≠ 0`, `t₂ ≠ 0`: `|∑_{h ∈ H} e(t₁h₁/p + t₂h₂/p')| ≤ C |H| N^{-η}`,
i.e. `|μ̂_H(t)| ≪ N^{-η}`. (The paper assumes `p, p'` odd; the proof does not need it.) -/
theorem two_prime (hBGK : BGK) (hBC : BourgainChangTwoPrime) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∀ (p p' : ℕ) [NeZero p] [NeZero p'], p.Prime → p'.Prime →
      p ≠ p' → ∀ H : Subgroup (ZMod p × ZMod p')ˣ,
        (p : ℝ) ^ (1 / 10 : ℝ) ≤ (Nat.card (proj₁ H) : ℝ) →
        (p' : ℝ) ^ (1 / 10 : ℝ) ≤ (Nat.card (proj₂ H) : ℝ) →
        ∀ (t₁ : ZMod p) (t₂ : ZMod p'), t₁ ≠ 0 → t₂ ≠ 0 →
          ‖expSum2 H t₁ t₂‖ ≤ C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) := by
  obtain ⟨η₁, hη₁, C₁, hC₁⟩ := hBGK (1 / 20) (by norm_num)
  obtain ⟨ηb, hηb, Cb, hCb⟩ := hBC (1 / 21) (1 / 210) (by norm_num) (by norm_num)
  refine ⟨min (20 / 21 * η₁) ηb, lt_min (by positivity) hηb, max (max C₁ Cb) 0, ?_⟩
  intro p p' _ _ hp hp' hpp' H h₁ h₂ t₁ t₂ ht₁ ht₂
  set η := min (20 / 21 * η₁) ηb
  set C := max (max C₁ Cb) 0
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp'1 : (1 : ℝ) ≤ p' := by exact_mod_cast hp'.one_lt.le
  have hN : ((p * p' : ℕ) : ℝ) = (p : ℝ) * p' := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((p * p' : ℕ) : ℝ) := by rw [hN]; nlinarith
  have hHnn : (0 : ℝ) ≤ Nat.card H := by positivity
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC₁le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCble : Cb ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hηle : η ≤ 20 / 21 * η₁ := min_le_left _ _
  have hηpos : 0 < η := lt_min (by positivity) hηb
  -- N^{-η} ≥ q^{-η₁} whenever N ≤ q^{21/20}
  have key : ∀ q : ℝ, 1 ≤ q → ((p * p' : ℕ) : ℝ) ≤ q ^ (21 / 20 : ℝ) →
      q ^ (-η₁) ≤ ((p * p' : ℕ) : ℝ) ^ (-η) := by
    intro q hq hNq
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    apply inv_anti₀ (by positivity)
    calc ((p * p' : ℕ) : ℝ) ^ η ≤ (q ^ (21 / 20 : ℝ)) ^ η :=
          Real.rpow_le_rpow (by linarith) hNq hηpos.le
      _ = q ^ (21 / 20 * η) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ q ^ η₁ := rpow_le_rpow_of_one_le hq (by linarith)
  by_cases hs1 : (p : ℝ) ≤ (p' : ℝ) ^ (1 / 20 : ℝ)
  · -- unbalanced, p small
    have hb := unbalanced_fst hp hp' (fun q _ hq K hK t ht => hC₁ q hq K hK t ht) hs1 H h₂ t₁ t₂ ht₂
    have hNq : ((p * p' : ℕ) : ℝ) ≤ (p' : ℝ) ^ (21 / 20 : ℝ) := by
      rw [hN, show (21 / 20 : ℝ) = 1 / 20 + 1 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one]
      gcongr
    have hk := key p' hp'1 hNq
    calc ‖expSum2 H t₁ t₂‖ ≤ C₁ * (p' : ℝ) ^ (-η₁) * Nat.card H := hb
      _ ≤ C * ((p * p' : ℕ) : ℝ) ^ (-η) * Nat.card H := by
          rcases le_or_gt 0 C₁ with h | h
          · gcongr
          · have : C₁ * (p' : ℝ) ^ (-η₁) * Nat.card H ≤ 0 := by
              apply mul_nonpos_of_nonpos_of_nonneg _ hHnn
              exact mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
            exact this.trans (by positivity)
      _ = C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) := by ring
  by_cases hs2 : (p' : ℝ) ≤ (p : ℝ) ^ (1 / 20 : ℝ)
  · have hb := unbalanced_snd hp hp' (fun q _ hq K hK t ht => hC₁ q hq K hK t ht) hs2 H h₁ t₁ t₂ ht₁
    have hNq : ((p * p' : ℕ) : ℝ) ≤ (p : ℝ) ^ (21 / 20 : ℝ) := by
      rw [hN, show (21 / 20 : ℝ) = 1 + 1 / 20 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one]
      gcongr
    have hk := key p hp1 hNq
    calc ‖expSum2 H t₁ t₂‖ ≤ C₁ * (p : ℝ) ^ (-η₁) * Nat.card H := hb
      _ ≤ C * ((p * p' : ℕ) : ℝ) ^ (-η) * Nat.card H := by
          rcases le_or_gt 0 C₁ with h | h
          · gcongr
          · have : C₁ * (p : ℝ) ^ (-η₁) * Nat.card H ≤ 0 := by
              apply mul_nonpos_of_nonpos_of_nonneg _ hHnn
              exact mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
            exact this.trans (by positivity)
      _ = C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) := by ring
  · -- balanced: both primes exceed N^{1/21}
    push_neg at hs1 hs2
    have hbig : ∀ (a b : ℝ), 1 ≤ a → 1 ≤ b → b ^ (1 / 20 : ℝ) < a → (a * b) ^ (1 / 21 : ℝ) ≤ a := by
      intro a b ha hb hab
      have hb20 : b ≤ a ^ (20 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hab.le (show (0 : ℝ) ≤ 20 by norm_num)
        rwa [← Real.rpow_mul (by linarith), show (1 / 20 : ℝ) * 20 = 1 by norm_num,
          Real.rpow_one] at this
      have : a * b ≤ a ^ (21 : ℝ) := by
        rw [show (21 : ℝ) = 1 + 20 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
        gcongr
      calc (a * b) ^ (1 / 21 : ℝ) ≤ (a ^ (21 : ℝ)) ^ (1 / 21 : ℝ) :=
            Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = a := by rw [← Real.rpow_mul (by linarith)]; norm_num
    have hpN : ((p * p' : ℕ) : ℝ) ^ (1 / 21 : ℝ) ≤ p := by rw [hN]; exact hbig _ _ hp1 hp'1 hs1
    have hp'N : ((p * p' : ℕ) : ℝ) ^ (1 / 21 : ℝ) ≤ p' := by
      rw [hN, mul_comm]; exact hbig _ _ hp'1 hp1 hs2
    have hproj : ∀ q : ℝ, 0 ≤ q → ((p * p' : ℕ) : ℝ) ^ (1 / 21 : ℝ) ≤ q →
        ((p * p' : ℕ) : ℝ) ^ (1 / 210 : ℝ) ≤ q ^ (1 / 10 : ℝ) := by
      intro q hq hqN
      calc ((p * p' : ℕ) : ℝ) ^ (1 / 210 : ℝ) = (((p * p' : ℕ) : ℝ) ^ (1 / 21 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ q ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hqN (by norm_num)
    have hb := hCb p p' hp hp' hpp' hpN hp'N H ((hproj p (by linarith) hpN).trans h₁)
      ((hproj p' (by linarith) hp'N).trans h₂) t₁ t₂ ht₁ ht₂
    have hmono : ((p * p' : ℕ) : ℝ) ^ (-ηb) ≤ ((p * p' : ℕ) : ℝ) ^ (-η) :=
      rpow_le_rpow_of_one_le hN1 (by have := min_le_right (20 / 21 * η₁) ηb; linarith)
    calc ‖expSum2 H t₁ t₂‖ ≤ Cb * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-ηb) := hb
      _ ≤ C * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-η) := by
          rcases le_or_gt 0 Cb with h | h
          · gcongr
          · have : Cb * (Nat.card H : ℝ) * ((p * p' : ℕ) : ℝ) ^ (-ηb) ≤ 0 := by
              apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
              exact mul_nonpos_of_nonpos_of_nonneg h.le hHnn
            exact this.trans (by positivity)

end Erdos10.E0
