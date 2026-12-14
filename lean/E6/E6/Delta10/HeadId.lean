import E6.Delta10.BinBound

/-!
# Identities for the head of `Δ_K`

For odd `d`, with `P(d) = ∑_{m unit} |φ_d(m)|^{2K}` (the primitive sum) and
`E_K(d) = #{(a, a') ∈ ([0,T_d)^K)² : ∑ 2^{a_i} ≡ ∑ 2^{a'_i} (mod d)}`:
* `∑_{ξ mod d} |φ_d(ξ)|^{2K} = d E_K(d) / T_d^{2K}` (orthogonality);
* `∑_{ξ mod d} |φ_d(ξ)|^{2K} = ∑_{d' ∣ d} P(d')` (sorting `ξ` by `gcd(ξ, d)`);
* `c_e = φ(e)^{-2}` for squarefree `e`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- The cyclic energy. -/
noncomputable def Ecyc (K d : ℕ) : ℕ :=
  (univ.filter (fun p : (Fin K → Fin (ordTwo d)) × (Fin K → Fin (ordTwo d)) =>
    shift d p.1 = shift d p.2)).card

/-- The primitive sum `P(d)`. -/
noncomputable def Pprim (K d : ℕ) : ℝ :=
  ∑ m ∈ (range d).filter (fun m => Nat.Coprime m d), ‖phi d (m : ZMod d)‖ ^ (2 * K)

theorem sum_phi_pow_eq {d : ℕ} [NeZero d] (hd : Odd d) (K : ℕ) :
    ∑ ξ : ZMod d, ‖phi d ξ‖ ^ (2 * K) = (d : ℝ) * Ecyc K d / (ordTwo d : ℝ) ^ (2 * K) := by
  have hT := ordTwo_pos hd
  have h2 : (2 : ZMod d) ^ ordTwo d = 1 := pow_orderOf_eq_one _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← inner_avg K (ordTwo d) hT h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_comm (s := (univ : Finset (ZMod d)))
    (t := (univ : Finset (Fin K → Fin (ordTwo d))))]
  simp only [sum_ee_mul]
  have hE : (∑ a : Fin K → Fin (ordTwo d), ∑ a' : Fin K → Fin (ordTwo d),
      if shift d a - shift d a' = 0 then (d : ℂ) else 0) = (d : ℂ) * (Ecyc K d : ℂ) := by
    unfold Ecyc
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun a' _ => ?_))
    simp only [sub_eq_zero]
    split_ifs <;> simp
  rw [hE]
  have : (ordTwo d : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  push_cast
  field_simp
  ring

/-- Scaling: `φ_{g d'}(g m) = φ_{d'}(m)`. -/
lemma phi_scale {g d' : ℕ} (hd : Odd (g * d')) (m : ℕ) :
    phi (g * d') ((g * m : ℕ) : ZMod (g * d')) = phi d' (m : ZMod d') := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hd
  have hd0 : d' ≠ 0 := by rintro rfl; simp at hd
  have : NeZero (g * d') := ⟨Nat.mul_ne_zero hg0 hd0⟩
  have : NeZero d' := ⟨hd0⟩
  have hT : 0 < ordTwo (g * d') := ordTwo_pos hd
  have h2 : (2 : ZMod (g * d')) ^ ordTwo (g * d') = 1 := pow_orderOf_eq_one _
  have h2' : (2 : ZMod d') ^ ordTwo (g * d') = 1 := by
    have hdvd : d' ∣ g * d' := Dvd.intro_left g rfl
    have := congrArg (ZMod.castHom hdvd (ZMod d')) h2
    rwa [map_pow, map_ofNat, map_one] at this
  rw [← avg_eq_phi (ordTwo (g * d')) hT h2' (m : ZMod d'), phi]
  refine congrArg (fun z => (ordTwo (g * d') : ℂ)⁻¹ * z) (sum_congr rfl (fun j _ => ?_))
  have e1 : ((g * m : ℕ) : ZMod (g * d')) * 2 ^ j = ((g * m * 2 ^ j : ℕ) : ZMod (g * d')) := by
    push_cast; ring
  have e2 : (m : ZMod d') * 2 ^ j = ((m * 2 ^ j : ℕ) : ZMod d') := by push_cast; ring
  rw [e1, e2, ee_natCast, ee_natCast]
  congr 1
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
  push_cast
  field_simp

/-- Sums over `ℤ/dℤ` are sums over `range d`. -/
lemma sum_zmod_eq_sum_range (d : ℕ) [NeZero d] (f : ZMod d → ℝ) :
    ∑ ξ : ZMod d, f ξ = ∑ n ∈ range d, f (n : ZMod d) := by
  refine Eq.symm (Finset.sum_bij (s := range d) (t := (univ : Finset (ZMod d)))
    (f := fun n => f (n : ZMod d)) (g := f) (fun n _ => (n : ZMod d)) ?_ ?_ ?_ ?_)
  · intro n _; exact mem_univ _
  · intro n hn n' hn' h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn),
      Nat.mod_eq_of_lt (mem_range.mp hn')] at this
  · intro ξ _
    exact ⟨ξ.val, mem_range.mpr (ZMod.val_lt ξ), ZMod.natCast_zmod_val ξ⟩
  · intro n _; rfl

/-- **Sorting by the gcd.** For odd `d`, `∑_{ξ mod d} |φ_d(ξ)|^{2K} = ∑_{d' ∣ d} P(d')`. -/
theorem sum_phi_pow_eq_sum_Pprim {d : ℕ} [NeZero d] (hd : Odd d) (K : ℕ) :
    ∑ ξ : ZMod d, ‖phi d ξ‖ ^ (2 * K) = ∑ d' ∈ d.divisors, Pprim K d' := by
  have hd0 : d ≠ 0 := NeZero.ne d
  rw [sum_zmod_eq_sum_range]
  set f : ℕ → ℝ := fun n => ‖phi d (n : ZMod d)‖ ^ (2 * K)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => Nat.gcd n d) (t := d.divisors)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n d, hd0⟩)]
  rw [← Nat.sum_div_divisors d (Pprim K)]
  refine sum_congr rfl (fun g hg => ?_)
  obtain ⟨hgd, _⟩ := Nat.mem_divisors.mp hg
  obtain ⟨d', hd'⟩ := hgd
  have hg0 : g ≠ 0 := by rintro rfl; simp at hd'; exact hd0 hd'
  have hdg : d / g = d' := by rw [hd']; exact Nat.mul_div_cancel_left d' (Nat.pos_of_ne_zero hg0)
  rw [hdg]
  unfold Pprim
  refine Finset.sum_nbij' (fun n => n / g) (fun m => g * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    obtain ⟨hnd, hgcd⟩ := hn
    have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n d
    obtain ⟨k, rfl⟩ := hgn
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hg0)]
    rw [hd'] at hnd hgcd
    refine ⟨by nlinarith [Nat.pos_of_ne_zero hg0], ?_⟩
    rw [Nat.gcd_mul_left] at hgcd
    have : Nat.gcd k d' = 1 := by
      have := hgcd; nlinarith [Nat.pos_of_ne_zero hg0, Nat.gcd_pos_of_pos_left d' (Nat.pos_of_ne_zero hg0)]
    exact this
  · intro m hm
    simp only [mem_filter, mem_range] at hm ⊢
    obtain ⟨hmd, hcop⟩ := hm
    rw [hd']
    refine ⟨by nlinarith [Nat.pos_of_ne_zero hg0], ?_⟩
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one]
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    have hgn : g ∣ n := hn.2 ▸ Nat.gcd_dvd_left n d
    exact Nat.mul_div_cancel' hgn
  · intro m _
    exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hg0)
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    have hgn : g ∣ n := hn.2 ▸ Nat.gcd_dvd_left n d
    obtain ⟨k, rfl⟩ := hgn
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hg0)]
    subst hd'
    exact congrArg (· ^ (2 * K)) (congrArg norm (phi_scale hd k))

/-- `c_e = φ(e)^{-2}` for squarefree `e`. -/
lemma cc_eq_totient {e : ℕ} (hsq : Squarefree e) : cc e = ((Nat.totient e : ℝ) ^ 2)⁻¹ := by
  have he0 : e ≠ 0 := Squarefree.ne_zero hsq
  have h := Nat.totient_mul_prod_primeFactors e
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h
  have hphi : Nat.totient e = ∏ p ∈ e.primeFactors, (p - 1) := by
    have hpos : 0 < e := Nat.pos_of_ne_zero he0
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h, mul_comm])
  unfold cc
  rw [hphi, Nat.cast_prod, ← prod_pow, ← prod_inv_distrib]
  refine prod_congr rfl (fun p hp => ?_)
  have := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Nat.cast_sub this, Nat.cast_one, inv_pow]

end Erdos10.Delta10
