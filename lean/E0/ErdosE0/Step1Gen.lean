import ErdosE0.PairProb

/-!
# Theorem 9.4, Step 1: powers of a unit modulo a composite, and the Fourier lower bound

Generalises the block counting of `Blocks.lean` from `2 ∈ (ZMod p)ˣ` to any unit `g ∈ (ZMod N)ˣ`,
and proves the two-sided Fourier estimate `|cnt(H,1,y)/|H|^K − 1/N| ≤ N⁻¹ ∑_{t≠0} μ̂(t)^K`.
-/

namespace Erdos10.E0

open Finset

variable {N : ℕ} [NeZero N]

/-- `a ↦ g^a` on `ZMod M`. -/
def powg (g : (ZMod N)ˣ) {M : ℕ} (a : ZMod M) : (ZMod N)ˣ := g ^ a.val

theorem powg_add (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) (a b : ZMod M) :
    powg g (a + b) = powg g a * powg g b := by
  unfold powg
  rw [ZMod.val_add, pow_mod_of_orderOf_dvd hM, pow_add]

theorem powg_natCast (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) (n : ℕ) :
    powg g (n : ZMod M) = g ^ n := by
  unfold powg
  rw [ZMod.val_natCast, pow_mod_of_orderOf_dvd hM]

/-- `g^a` as a monoid hom. -/
def powgHom (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) :
    Multiplicative (ZMod M) →* (ZMod N)ˣ where
  toFun a := powg g a.toAdd
  map_one' := by simp [powg]
  map_mul' a b := powg_add g hM a.toAdd b.toAdd

@[simp] theorem powgHom_apply (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) (a : ZMod M) :
    powgHom g hM (Multiplicative.ofAdd a) = powg g a := rfl

/-- The subgroup `g^I`. -/
def imgSubG (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) (I : AddSubgroup (ZMod M)) :
    Subgroup (ZMod N)ˣ :=
  (AddSubgroup.toSubgroup I).map (powgHom g hM)

theorem mem_imgSubG (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M) (I : AddSubgroup (ZMod M))
    (h : (ZMod N)ˣ) : h ∈ imgSubG g hM I ↔ ∃ x ∈ I, powg g x = h := by
  simp only [imgSubG, Subgroup.mem_map, AddSubgroup.toSubgroup]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.toAdd, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨Multiplicative.ofAdd x, hx, rfl⟩

/-- Block counting for `g^v`. -/
theorem count_blockG (g : (ZMod N)ˣ) {M : ℕ} [NeZero M] (hM : orderOf g ∣ M)
    (I : AddSubgroup (ZMod M)) {K : ℕ} (x : Fin K → ZMod N) (c : ZMod N) :
    (((Fintype.piFinset fun _ : Fin K => finI I).filter
        (fun v => ∑ k, x k * (powg g (v k) : ZMod N) = c)).card : ℝ) / ((finI I).card : ℝ) ^ K =
      (cnt (imgSubG g hM I) x c : ℝ) / (Nat.card (imgSubG g hM I) : ℝ) ^ K := by
  have h := avg_hom_pi (powgHom g hM) I K (fun b => if ∑ k, x k * (b k : ZMod N) = c then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at h
  simp only [powgHom_apply] at h
  rw [← card_subFinset, cnt]
  convert h using 4
  all_goals first
    | (unfold finI; congr; done)
    | (unfold subFinset imgSubG; congr; done)

/-- Two-sided Fourier estimate (lower half). -/
theorem prob_ge_fourier (H : Subgroup (ZMod N)ˣ) {K : ℕ} (c : ZMod N) :
    1 / N - (1 / N) * ∑ t ∈ (Finset.univ.erase (0 : ZMod N)), muHat H t ^ K ≤
      (cnt H (fun _ : Fin K => (1 : ZMod N)) c : ℝ) / (Nat.card H : ℝ) ^ K := by
  classical
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hF := cnt_fourier H (fun _ : Fin K => (1 : ZMod N)) c
  simp only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hF
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))] at hF
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, expSum_zero] at hF
  set E := ∑ t ∈ univ.erase (0 : ZMod N), ZMod.stdAddChar (-(t * c)) * expSum H t ^ K
  have hE : ‖E‖ ≤ ∑ t ∈ univ.erase (0 : ZMod N), ‖expSum H t‖ ^ K := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_pow]
  have hre : (cnt H (fun _ : Fin K => (1 : ZMod N)) c : ℝ) =
      (N : ℝ)⁻¹ * ((Nat.card H : ℝ) ^ K + E.re) := by
    have h1 : ((cnt H (fun _ : Fin K => (1 : ZMod N)) c : ℕ) : ℂ) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ((((Nat.card H : ℝ) ^ K : ℝ) : ℂ) + E) := by
      rw [hF]; push_cast; ring
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re] at h2
    simpa using h2
  have hEre : -(∑ t ∈ univ.erase (0 : ZMod N), ‖expSum H t‖ ^ K) ≤ E.re := by
    have := Complex.abs_re_le_norm E
    have := neg_abs_le E.re
    linarith
  rw [hre, le_div_iff₀ (by positivity)]
  have hmu : ∑ t ∈ univ.erase (0 : ZMod N), muHat H t ^ K * (Nat.card H : ℝ) ^ K =
      ∑ t ∈ univ.erase (0 : ZMod N), ‖expSum H t‖ ^ K := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold muHat
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have : (1 / (N : ℝ) - 1 / N * ∑ t ∈ univ.erase 0, muHat H t ^ K) * (Nat.card H : ℝ) ^ K =
      (N : ℝ)⁻¹ * ((Nat.card H : ℝ) ^ K - ∑ t ∈ univ.erase (0 : ZMod N), ‖expSum H t‖ ^ K) := by
    rw [← hmu, ← Finset.sum_mul]; ring
  rw [this]
  gcongr
  linarith

end Erdos10.E0

namespace Erdos10.E0.Avoid

open Finset

variable {P : Finset ℕ} {Q : ℕ} {N : ℕ} [NeZero N]

theorem orderOf_powg_dvd (g : (ZMod N)ˣ) {M : ℕ} (a : ZMod M) : orderOf (powg g a) ∣ orderOf g := by
  unfold powg; exact orderOf_pow_dvd _

theorem exists_powg_order (hP : OddPrimes P) (g : (ZMod N)ˣ) (hgM : orderOf g ∣ bigM P) {q : ℕ}
    (hq : q.Prime) (hqd : q ∣ orderOf g) : ∃ y ∈ Iblk P Q (blockOf P Q q),
      q ^ (orderOf g).factorization q ∣ orderOf (powg g y) := by
  have hM0 := bigM_ne_zero hP
  haveI : NeZero (bigM P) := ⟨hM0⟩
  have hqM : q ∣ bigM P := hqd.trans hgM
  obtain ⟨hqb, -⟩ := blockOf_spec (Q := Q) hP hq hqM
  set v := (bigM P).factorization q
  set y : ZMod (bigM P) := ((bigM P / q ^ v : ℕ) : ZMod (bigM P))
  refine ⟨y, ?_, ?_⟩
  · rw [mem_Iblk]
    obtain ⟨c, hc⟩ := pow_factorization_dvd_modulus hqb
    have e : modulus P Q (blockOf P Q q) * (bigM P / q ^ v) = c * bigM P := by
      rw [hc, mul_comm (q ^ v) c, mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
    have : ((modulus P Q (blockOf P Q q) * (bigM P / q ^ v) : ℕ) : ZMod (bigM P)) = 0 := by
      rw [e, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    simpa [y] using this
  · rw [show powg g y = g ^ (bigM P / q ^ v) from powg_natCast g hgM _]
    have hn0 : bigM P / q ^ v ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (Nat.ordProj_dvd _ _))
        (pow_pos hq.pos _)).ne'
    rw [orderOf_pow' _ hn0]
    set g' := Nat.gcd (orderOf g) (bigM P / q ^ v)
    have hnd : ¬ q ∣ bigM P / q ^ v := Nat.not_dvd_ordCompl hq hM0
    have hcop : Nat.Coprime (q ^ (orderOf g).factorization q) g' := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      exact fun h => hnd (h.trans (Nat.gcd_dvd_right _ _))
    have hdvd : q ^ (orderOf g).factorization q ∣ g' * (orderOf g / g') := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact Nat.ordProj_dvd _ _
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem le_card_of_containsG (hP : OddPrimes P) (g : (ZMod N)ˣ) (hgM : orderOf g ∣ bigM P)
    (H : Subgroup (ZMod N)ˣ)
    (hH : ∀ q, q.Prime → q ∣ orderOf g → ∀ y ∈ Iblk P Q (blockOf P Q q), powg g y ∈ H) :
    orderOf g ≤ Nat.card H := by
  have hd0 : 0 < orderOf g := orderOf_pos g
  have hH0 : Nat.card H ≠ 0 := Nat.card_pos.ne'
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hH0)
  rw [← Nat.factorization_prime_le_iff_dvd hd0.ne' hH0]
  intro q hq
  by_cases hqd : q ∣ orderOf g
  · obtain ⟨y, hy, hyo⟩ := exists_powg_order (Q := Q) hP g hgM hq hqd
    have h1 := hyo.trans (Subgroup.orderOf_dvd_natCard H (hH q hq hqd y hy))
    exact (Nat.Prime.pow_dvd_iff_le_factorization hq hH0).1 h1
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]; exact Nat.zero_le _

/-- If every prime of `ord(g)` lies in block `0`, then `g^{I_0} = ⟨g⟩`. -/
theorem imgSubG_block0 (hP : OddPrimes P) (g : (ZMod N)ˣ) (hgM : orderOf g ∣ bigM P)
    (hsmall : ∀ q, q.Prime → q ∣ orderOf g → q ≤ Q) :
    haveI : NeZero (bigM P) := ⟨bigM_ne_zero hP⟩
    imgSubG g hgM (Iblk P Q 0) = Subgroup.zpowers g := by
  haveI : NeZero (bigM P) := ⟨bigM_ne_zero hP⟩
  have hle : imgSubG g hgM (Iblk P Q 0) ≤ Subgroup.zpowers g := by
    rintro _ ⟨x, -, rfl⟩
    refine ⟨((x.toAdd).val : ℤ), ?_⟩
    show g ^ ((x.toAdd.val : ℕ) : ℤ) = powg g x.toAdd
    rw [zpow_natCast]; rfl
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [Nat.card_zpowers]
  apply le_card_of_containsG (Q := Q) hP g hgM
  intro q hq hqd y hy
  have hb : blockOf P Q q = 0 := by simp [blockOf, hsmall q hq hqd]
  rw [hb] at hy
  exact (mem_imgSubG g hgM _ _).2 ⟨y, hy, rfl⟩

end Erdos10.E0.Avoid
