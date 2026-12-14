import E5.Lower2

/-!
# Section 4: Proposition 4.8 — the construction
-/

namespace E5.Lower

open Finset Real

/-- **Named input: Dirichlet's theorem with divergent reciprocal sum.** For `(a, q) = 1` the primes
`ℓ ≡ a (mod q)` have divergent reciprocal sum (Dirichlet 1837). -/
def DirichletRecip : Prop :=
  ∀ q a : ℕ, 0 < q → Nat.Coprime a q → ∀ (M : ℝ) (N : ℕ), ∃ T : Finset ℕ,
    (∀ ℓ ∈ T, ℓ.Prime ∧ ℓ % q = a % q ∧ N < ℓ) ∧ M ≤ ∑ ℓ ∈ T, (1 / (ℓ : ℝ))

/-- the data of the construction -/
structure Setup48 where
  b : ℕ
  j : ℕ
  L : Finset ℕ
  hb : 4 ≤ b
  hL : ∀ ℓ ∈ L, GoodPrime b ℓ
  hj : (∏ ℓ ∈ L, Nat.totient (orderOf (2 : ZMod ℓ))) ∣ j
  hj1 : 1 ≤ j

namespace Setup48

variable (S : Setup48)

def D : ℕ := 2 ^ S.j
def X : ℕ := 2 ^ (S.b * S.D)
def W0 : ℕ := 2 ^ S.D - 1
def Wp : ℕ := ∏ ℓ ∈ S.L, ℓ
def W : ℕ := 32 * S.W0 * S.Wp
def B : ℕ := S.b * S.D + 1

lemma D_two : 2 ≤ S.D := by
  unfold D
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ S.j := Nat.pow_le_pow_right (by norm_num) S.hj1

lemma W0_three : 3 ≤ S.W0 := by
  unfold W0
  have : 4 ≤ 2 ^ S.D := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S.D := Nat.pow_le_pow_right (by norm_num) S.D_two
  omega

lemma W0_odd : Odd S.W0 := by
  unfold W0
  have : 1 ≤ 2 ^ S.D := Nat.one_le_two_pow
  have he : Even (2 ^ S.D) := Nat.even_pow.2 ⟨even_two, by have := S.D_two; omega⟩
  obtain ⟨k, hk⟩ := he
  exact ⟨k - 1, by omega⟩

lemma ell_prime (ℓ : ℕ) (h : ℓ ∈ S.L) : ℓ.Prime := (S.hL ℓ h).1

lemma ell_ge (ℓ : ℕ) (h : ℓ ∈ S.L) : 3 ≤ ℓ := by
  have := (S.ell_prime ℓ h).two_le
  have := good_ne_two S.b ℓ (S.hL ℓ h)
  omega

/-- `2^D ≡ 2 (mod ℓ)` -/
lemma two_pow_D (ℓ : ℕ) (h : ℓ ∈ S.L) : (2 : ZMod ℓ) ^ S.D = 2 := by
  haveI : Fact ℓ.Prime := ⟨S.ell_prime ℓ h⟩
  set d := orderOf (2 : ZMod ℓ)
  have hodd := good_order_odd S.b ℓ (S.hL ℓ h)
  have h20 := good_two_ne_zero S.b ℓ (S.hL ℓ h)
  have hd0 : 0 < d := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨ℓ - 1, by have := (S.ell_prime ℓ h).two_le; omega, ZMod.pow_card_sub_one_eq_one h20⟩)
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have := pow_orderOf_eq_one (2 : ZMod ℓ)
    rw [show orderOf (2 : ZMod ℓ) = d from rfl, hd1, pow_one] at this
    have h1 : ((1 : ℕ) : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) := by push_cast; exact this.symm
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have := S.ell_ge ℓ h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hcop : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd.not_two_dvd_nat
  have hφ : 2 ^ Nat.totient d ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop
  have hφj : Nat.totient d ∣ S.j :=
    dvd_trans (dvd_prod_of_mem (fun ℓ : ℕ => Nat.totient (orderOf (2 : ZMod ℓ))) h) S.hj
  obtain ⟨k, hk⟩ := hφj
  have hD : S.D ≡ 1 [MOD d] := by
    unfold D; rw [hk, pow_mul]
    have := hφ.pow k; rwa [one_pow] at this
  have hDmod : S.D % d = 1 := by
    rw [hD]; exact Nat.mod_eq_of_lt (by omega)
  rw [← pow_mod_orderOf, show orderOf (2 : ZMod ℓ) = d from rfl, hDmod, pow_one]

/-- `W₀ ≡ 1 (mod ℓ)`, so `ℓ ∤ W₀` -/
lemma W0_mod_ell (ℓ : ℕ) (h : ℓ ∈ S.L) : ((S.W0 : ℕ) : ZMod ℓ) = 1 := by
  unfold W0
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, S.two_pow_D ℓ h]; norm_num

lemma ell_not_dvd_W0 (ℓ : ℕ) (h : ℓ ∈ S.L) : ¬ ℓ ∣ S.W0 := by
  intro hd
  have h1 := S.W0_mod_ell ℓ h
  rw [(ZMod.natCast_eq_zero_iff _ ℓ).2 hd] at h1
  haveI : Fact ℓ.Prime := ⟨S.ell_prime ℓ h⟩
  exact zero_ne_one h1

lemma coprime_ell_W0 (ℓ : ℕ) (h : ℓ ∈ S.L) : Nat.Coprime ℓ S.W0 :=
  (Nat.Prime.coprime_iff_not_dvd (S.ell_prime ℓ h)).2 (S.ell_not_dvd_W0 ℓ h)

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

/-- the nonzero quadratic residues mod `ℓ`, as representatives in `[0, ℓ)` -/
noncomputable def QR (ℓ : ℕ) : Finset ℕ := by classical exact (range ℓ).filter (fun r => r ≠ 0 ∧ IsSquare ((r : ℕ) : ZMod ℓ))

lemma QR_card_le (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : (QR ℓ).card ≤ (ℓ - 1) / 2 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hsub : QR ℓ ⊆ (Icc 1 ((ℓ - 1) / 2)).image (fun a => a ^ 2 % ℓ) := by
    intro r hr
    simp only [QR, mem_filter, mem_range] at hr
    obtain ⟨hrl, hr0, ⟨y, hy⟩⟩ := hr
    set v := y.val
    have hv : (v : ZMod ℓ) = y := ZMod.natCast_zmod_val y
    have hvl : v < ℓ := ZMod.val_lt y
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hy
      exact hr0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff r ℓ).1 hy) hrl)
    have hv0 : v ≠ 0 := by intro h0; apply hy0; rw [← hv, h0, Nat.cast_zero]
    have hsq : ∀ a : ℕ, ((a : ZMod ℓ) = y ∨ (a : ZMod ℓ) = -y) → a ^ 2 % ℓ = r := by
      intro a ha
      have : ((a ^ 2 : ℕ) : ZMod ℓ) = (r : ZMod ℓ) := by
        push_cast; rw [hy, sq]; rcases ha with ha | ha <;> rw [ha]; ring
      rw [ZMod.natCast_eq_natCast_iff'] at this
      rw [this, Nat.mod_eq_of_lt hrl]
    have hodd : ℓ % 2 = 1 := Nat.odd_iff.1 (hℓ.eq_two_or_odd'.resolve_left h2)
    rcases Nat.lt_or_ge ((ℓ - 1) / 2) v with hbig | hsmall
    · refine mem_image.2 ⟨ℓ - v, mem_Icc.2 ⟨by omega, by omega⟩, hsq _ (Or.inr ?_)⟩
      rw [Nat.cast_sub hvl.le, ZMod.natCast_self, zero_sub, hv]
    · exact mem_image.2 ⟨v, mem_Icc.2 ⟨by omega, hsmall⟩, hsq _ (Or.inl hv)⟩
  calc (QR ℓ).card ≤ ((Icc 1 ((ℓ - 1) / 2)).image (fun a => a ^ 2 % ℓ)).card := card_le_card hsub
    _ ≤ (Icc 1 ((ℓ - 1) / 2)).card := card_image_le
    _ = (ℓ - 1) / 2 := by simp

lemma one_mem_QR (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : 1 ∈ QR ℓ := by
  simp only [QR, mem_filter, mem_range]
  exact ⟨by omega, by omega, ⟨1, by push_cast; ring⟩⟩

lemma mod_mem_QR (ℓ s : ℕ) (hℓ : ℓ.Prime) (hs : IsSquare ((s : ℕ) : ZMod ℓ)) (h0 : ((s : ℕ) : ZMod ℓ) ≠ 0) :
    s % ℓ ∈ QR ℓ := by
  simp only [QR, mem_filter, mem_range]
  refine ⟨Nat.mod_lt _ hℓ.pos, ?_, ?_⟩
  · intro h; apply h0; rw [← ZMod.natCast_mod, h, Nat.cast_zero]
  · rw [ZMod.natCast_mod]; exact hs

namespace Setup48

variable (S : Setup48)

/-- the shifts that survive the Fermat filter -/
def Rem : Finset ℕ :=
  ((Icc 1 (S.B + 1)).image (fun a => 2 ^ a)) ∪
    (((Icc 1 S.B) ×ˢ (Icc 1 S.b)).image (fun x => 2 ^ x.1 * (1 + 2 ^ (x.2 * S.D))))

lemma Rem_card : (S.Rem).card ≤ (S.b + 1) * (S.B + 1) := by
  unfold Rem
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := Icc 1 (S.B + 1)) (f := fun a => 2 ^ a)
  have h2 := card_image_le (s := (Icc 1 S.B) ×ˢ (Icc 1 S.b)) (f := fun x => 2 ^ x.1 * (1 + 2 ^ (x.2 * S.D)))
  simp only [Nat.card_Icc, card_product] at h1 h2
  have : (S.B + 1 + 1 - 1) + (S.B + 1 - 1) * (S.b + 1 - 1) ≤ (S.b + 1) * (S.B + 1) := by
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]; nlinarith
  omega

/-- every surviving shift is a nonzero square mod every `ℓ ∈ 𝓛` -/
lemma Rem_QR (s : ℕ) (hs : s ∈ S.Rem) (ℓ : ℕ) (h : ℓ ∈ S.L) : s % ℓ ∈ QR ℓ := by
  have hg := S.hL ℓ h
  haveI : Fact ℓ.Prime := ⟨hg.1⟩
  have h2 := good_two_sq S.b ℓ hg
  have h20 := good_two_ne_zero S.b ℓ hg
  apply mod_mem_QR ℓ s hg.1
  · unfold Rem at hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hs
      push_cast; exact h2.pow a
    · obtain ⟨⟨a, t⟩, hat, rfl⟩ := mem_image.1 hs
      simp only [mem_product] at hat
      have hu := good_u_sq S.b ℓ t hg hat.2
      push_cast
      rw [mul_comm t, pow_mul, S.two_pow_D ℓ h]
      apply (h2.pow a).mul
      simpa using hu.1
  · unfold Rem at hs
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hs
      push_cast; exact pow_ne_zero a h20
    · obtain ⟨⟨a, t⟩, hat, rfl⟩ := mem_image.1 hs
      simp only [mem_product] at hat
      have hu := good_u_sq S.b ℓ t hg hat.2
      push_cast
      rw [mul_comm t, pow_mul, S.two_pow_D ℓ h]
      exact mul_ne_zero (pow_ne_zero a h20) (by simpa using hu.2)

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

lemma ell_ne_32 (ℓ : ℕ) (h : ℓ ∈ S.L) : ℓ ≠ 32 := by
  intro h32; have := S.ell_prime ℓ h; rw [h32] at this; norm_num at this

lemma W0_ne_32 : S.W0 ≠ 32 := by
  intro h; have := S.W0_odd; rw [h] at this; exact (by decide : ¬ Odd 32) this

lemma W0_notMem_L : S.W0 ∉ S.L := fun h => S.ell_not_dvd_W0 _ h dvd_rfl

/-- the moduli -/
def T : Finset ℕ := insert 32 (insert S.W0 S.L)

lemma T_prod : ∏ m ∈ S.T, m = S.W := by
  unfold T W Wp
  rw [prod_insert (by
    simp only [mem_insert, not_or]
    exact ⟨fun h => S.W0_ne_32 h.symm, fun h => S.ell_ne_32 32 h rfl⟩),
    prod_insert S.W0_notMem_L, mul_assoc]

lemma coprime_32_W0 : Nat.Coprime 32 S.W0 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact Nat.Coprime.pow_left 5 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 S.W0_odd.not_two_dvd_nat)

lemma coprime_32_ell (ℓ : ℕ) (h : ℓ ∈ S.L) : Nat.Coprime 32 ℓ := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
  apply Nat.Coprime.pow_left 5
  rw [Nat.coprime_primes Nat.prime_two (S.ell_prime ℓ h)]
  exact fun h2 => good_ne_two S.b ℓ (S.hL ℓ h) h2.symm

lemma T_pairwise : Set.Pairwise (S.T : Set ℕ) (Function.onFun Nat.Coprime id) := by
  have h32W0 := S.coprime_32_W0
  have h32ℓ := S.coprime_32_ell
  intro x hx y hy hxy
  simp only [T, coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
  simp only [Function.onFun, id]
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
  · exact absurd rfl hxy
  · exact h32W0
  · exact h32ℓ y hy
  · exact h32W0.symm
  · exact absurd rfl hxy
  · exact (S.coprime_ell_W0 y hy).symm
  · exact (h32ℓ x hx).symm
  · exact S.coprime_ell_W0 x hx
  · exact (Nat.coprime_primes (S.ell_prime x hx) (S.ell_prime y hy)).2 hxy

/-- the residue data -/
def resid (r : S.L → ℕ) (m : ℕ) : ℕ :=
  if m = 32 then 31 else if m = S.W0 then 0 else if h : m ∈ S.L then r ⟨m, h⟩ else 0

/-- the class `β mod W` (Chinese remainder theorem) -/
noncomputable def beta (r : S.L → ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset (S.resid r) id S.T
    (fun m hm => by
      simp only [T, mem_insert] at hm
      rcases hm with rfl | rfl | hm
      · norm_num
      · have := S.W0_three; simp only [id]; omega
      · simp only [id]; exact (S.ell_prime m hm).ne_zero) S.T_pairwise).1

lemma resid_32 (r : S.L → ℕ) : S.resid r 32 = 31 := by simp [resid]
lemma resid_W0 (r : S.L → ℕ) : S.resid r S.W0 = 0 := by simp [resid, S.W0_ne_32]
lemma resid_ell (r : S.L → ℕ) (ℓ : ℕ) (h : ℓ ∈ S.L) : S.resid r ℓ = r ⟨ℓ, h⟩ := by
  have hne : ℓ ≠ S.W0 := fun e => S.W0_notMem_L (by rw [← e]; exact h)
  simp [resid, S.ell_ne_32 ℓ h, hne, h]

lemma beta_spec (r : S.L → ℕ) : ∀ m ∈ S.T, S.beta r ≡ S.resid r m [MOD m] :=
  (Nat.chineseRemainderOfFinset (S.resid r) id S.T _ S.T_pairwise).2

/-- the class in `[X, 2X]` -/
noncomputable def cls (r : S.L → ℕ) : Finset ℕ := (Icc S.X (2 * S.X)).filter (fun n => n ≡ S.beta r [MOD S.W])

lemma dvd_W (m : ℕ) (hm : m ∈ S.T) : m ∣ S.W := by
  rw [← S.T_prod]; exact dvd_prod_of_mem _ hm

lemma cls_props (r : S.L → ℕ) (hr : ∀ ℓ : S.L, r ℓ < ℓ.1) (n : ℕ) (hn : n ∈ S.cls r) :
    n % 32 = 31 ∧ S.W0 ∣ n ∧ ∀ ℓ (h : ℓ ∈ S.L), n % ℓ = r ⟨ℓ, h⟩ := by
  simp only [cls, mem_filter] at hn
  have hmod : ∀ m ∈ S.T, n ≡ S.resid r m [MOD m] := fun m hm =>
    (Nat.ModEq.of_dvd (S.dvd_W m hm) hn.2).trans (S.beta_spec r m hm)
  refine ⟨?_, ?_, ?_⟩
  · have := hmod 32 (by simp [T])
    rw [S.resid_32] at this
    exact this
  · have := hmod S.W0 (by simp [T])
    rw [S.resid_W0] at this
    exact Nat.modEq_zero_iff_dvd.1 this
  · intro ℓ h
    have := hmod ℓ (by simp [T, h])
    rw [S.resid_ell r ℓ h] at this
    rw [this]; exact Nat.mod_eq_of_lt (hr ⟨ℓ, h⟩)

lemma W_pos : 0 < S.W := by
  unfold W Wp
  have := S.W0_three
  have : 0 < ∏ ℓ ∈ S.L, ℓ := prod_pos fun ℓ h => (S.ell_prime ℓ h).pos
  positivity

/-- `|class| ≥ X/W − 1` -/
lemma cls_card (r : S.L → ℕ) : S.X / S.W - 1 ≤ (S.cls r).card := by
  set W := S.W
  have hW : 0 < W := S.W_pos
  set δ := (S.beta r % W + W - S.X % W) % W
  have hδ : δ < W := Nat.mod_lt _ hW
  set f : ℕ → ℕ := fun k => S.X + δ + k * W
  have hinj : Set.InjOn f (range (S.X / W - 1)) := by
    intro k _ k' _ h
    simp only [f] at h
    have : k * W = k' * W := by omega
    exact Nat.eq_of_mul_eq_mul_right hW this
  have hmaps : ∀ k ∈ range (S.X / W - 1), f k ∈ S.cls r := by
    intro k hk
    rw [mem_range] at hk
    simp only [cls, mem_filter, mem_Icc, f]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (k + 1) * W ≤ S.X / W * W := Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self S.X W
      nlinarith
    · -- `X + δ + kW ≡ β`
      apply (ZMod.natCast_eq_natCast_iff _ _ W).1
      have hXm : S.X % W ≤ S.beta r % W + W := by have := Nat.mod_lt S.X hW; omega
      push_cast
      simp only [δ]
      rw [ZMod.natCast_mod, Nat.cast_sub hXm, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
        ZMod.natCast_self]
      ring
  have := card_le_card_of_injOn f hmaps hinj
  simpa using this

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

/-- all shifts of weight at most two with exponents `≤ B` -/
def Sh : Finset ℕ :=
  {0} ∪ (range (S.B + 1)).image (fun a => 2 ^ a) ∪
    ((range (S.B + 1)) ×ˢ (range (S.B + 1))).image (fun x => 2 ^ x.1 + 2 ^ x.2)

/-- the primes `2` and those dividing `W` -/
def PW : Finset ℕ := insert 2 S.W.primeFactors

/-- the discarded inputs: a prime of `PW` plus a shift of weight `≤ 2` -/
def Disc : Finset ℕ := (S.PW ×ˢ S.Sh).image (fun x => x.1 + x.2)

/-- the residue choice `r` passes the checks for the shift `s` -/
def passes (r : S.L → ℕ) (s : ℕ) : Prop := ∀ ℓ : S.L, s % ℓ.1 ≠ r ℓ

lemma X2 : 2 * S.X = 2 ^ S.B := by unfold X B; rw [pow_succ]; ring

lemma W0_dvd_W : S.W0 ∣ S.W := ⟨32 * S.Wp, by unfold W; ring⟩

lemma ell_dvd_W (ℓ : ℕ) (h : ℓ ∈ S.L) : ℓ ∣ S.W := by
  unfold W Wp; exact Dvd.dvd.mul_left (dvd_prod_of_mem _ h) _

lemma fermat_dvd_W0 (ν : ℕ) (hν : ν < S.j) : Nat.fermatNumber ν ∣ S.W0 := by
  unfold W0 D; rw [← prod_fermat]; exact dvd_prod_of_mem _ (mem_range.2 hν)

lemma exp_le_B (n e : ℕ) (hn : n ≤ 2 * S.X) (he : 2 ^ e ≤ n) : e ≤ S.B := by
  rw [S.X2] at hn
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (he.trans hn)

/-- the two-power shift case -/
lemma two_term (p n a c : ℕ) (hp : p.Prime) (hpW : ¬ p ∣ S.W) (hac : a ≤ c) (hc : c ≤ S.B)
    (heven : Even (2 ^ a + 2 ^ c)) (hW0n : S.W0 ∣ n) (hs : n = p + (2 ^ a + 2 ^ c)) :
    2 ^ a + 2 ^ c ∈ S.Rem := by
  unfold Rem
  rcases eq_or_lt_of_le hac with rfl | hlt
  · refine mem_union_left _ (mem_image.2 ⟨a + 1, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩)
  · have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        exfalso
        have : Even (2 ^ c) := Nat.even_pow.2 ⟨even_two, by omega⟩
        rw [pow_zero] at heven
        exact (Nat.not_even_iff_odd.2 this.one_add) heven
      · exact h0
    obtain ⟨ν, v, hv, hh⟩ := Nat.exists_eq_two_pow_mul_odd (n := c - a) (by omega)
    rcases Nat.lt_or_ge ν S.j with hν | hν
    · exfalso
      have hF : Nat.fermatNumber ν ∣ 2 ^ a + 2 ^ c := by
        have := fermat_dvd ν a v hv
        rwa [← hh, Nat.add_sub_cancel' hac] at this
      have hFn : Nat.fermatNumber ν ∣ n := dvd_trans (S.fermat_dvd_W0 ν hν) hW0n
      have hFp : Nat.fermatNumber ν ∣ p := by
        have := Nat.dvd_sub hFn hF
        rwa [hs, Nat.add_sub_cancel] at this
      rcases (Nat.dvd_prime hp).1 hFp with h1 | h1
      · exact Nat.fermatNumber_ne_one ν h1
      · apply hpW; rw [← h1]; exact dvd_trans (S.fermat_dvd_W0 ν hν) S.W0_dvd_W
    · -- `D ∣ c − a`
      have hD : S.D ∣ c - a := by
        rw [hh]; unfold D; exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hν) _
      obtain ⟨t, ht⟩ := hD
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, mul_zero] at ht; omega
        · exact h0
      have hD2 := S.D_two
      have htb : t ≤ S.b := by
        have : S.D * t ≤ S.b * S.D := by unfold B at hc; omega
        rw [mul_comm] at this
        exact Nat.le_of_mul_le_mul_right this (by omega)
      refine mem_union_right _ (mem_image.2 ⟨(a, t), mem_product.2 ⟨mem_Icc.2 ⟨ha1, by omega⟩,
        mem_Icc.2 ⟨ht1, htb⟩⟩, ?_⟩)
      simp only
      rw [show c = a + t * S.D by rw [mul_comm]; omega, pow_add]; ring

lemma covering_core (r : S.L → ℕ) (hr : ∀ ℓ : S.L, r ℓ < ℓ.1) (n : ℕ) (hn : n ∈ S.cls r)
    (p s : ℕ) (hp : p.Prime) (he : n = p + s) (hsSh : s ∈ S.Sh)
    (hRem : p ≠ 2 → ¬ p ∣ S.W → s ∈ S.Rem) :
    n ∈ S.Disc ∨ ∃ s ∈ S.Rem, S.passes r s ∧ s ≤ n ∧ (n - s).Prime := by
  obtain ⟨h31, hW0n, hℓ⟩ := S.cls_props r hr n hn
  by_cases hpW : p ∈ S.PW
  · left; exact mem_image.2 ⟨(p, s), mem_product.2 ⟨hpW, hsSh⟩, he.symm⟩
  · right
    have hp2 : p ≠ 2 := fun h => hpW (by rw [h]; exact mem_insert_self _ _)
    have hpW' : ¬ p ∣ S.W := fun h => hpW (mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hp, h, S.W_pos.ne'⟩))
    refine ⟨s, hRem hp2 hpW', ?_, by omega, by rw [show n - s = p by omega]; exact hp⟩
    intro ℓ hsℓ
    have hnℓ := hℓ ℓ.1 ℓ.2
    have hdvd : ℓ.1 ∣ n - s := by
      apply Nat.dvd_of_mod_eq_zero
      exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hnℓ, hsℓ])
    rw [show n - s = p by omega] at hdvd
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
    · have := S.ell_ge ℓ.1 ℓ.2; omega
    · exact hpW' (h1 ▸ S.ell_dvd_W ℓ.1 ℓ.2)

/-- **Covering.** A represented input of the class is discarded, or its shift survives the filters,
passes the residue checks, and leaves a prime. -/
lemma covering (r : S.L → ℕ) (hr : ∀ ℓ : S.L, r ℓ < ℓ.1) (n : ℕ) (hn : n ∈ S.cls r) (hrep : Rep 2 n) :
    n ∈ S.Disc ∨ ∃ s ∈ S.Rem, S.passes r s ∧ s ≤ n ∧ (n - s).Prime := by
  obtain ⟨h31, hW0n, hℓ⟩ := S.cls_props r hr n hn
  have hn2 : n ≤ 2 * S.X := (mem_Icc.1 (mem_filter.1 hn).1).2
  obtain ⟨p, hp, l, hl, he⟩ := hrep
  have hparity : p ≠ 2 → ∀ s, n = p + s → Even s := by
    intro hp2 s hs
    have hpodd : p % 2 = 1 := Nat.odd_iff.1 (hp.eq_two_or_odd'.resolve_left hp2)
    rw [Nat.even_iff]; omega
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
  · simp only [List.map_nil, List.sum_nil, add_zero] at he
    refine S.covering_core r hr n hn p 0 hp (by omega) (by simp [Sh]) (fun hp2 hpW' => ?_)
    exfalso
    rw [he] at hW0n
    rcases (Nat.dvd_prime hp).1 hW0n with h1 | h1
    · have := S.W0_three; omega
    · exact hpW' (h1 ▸ S.W0_dvd_W)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    have ha : a ≤ S.B := S.exp_le_B n a hn2 (by rw [he]; exact Nat.le_add_left _ _)
    refine S.covering_core r hr n hn p (2 ^ a) hp he
      (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a, mem_range.2 (by omega), rfl⟩)))
      (fun hp2 hpW' => ?_)
    have hev := hparity hp2 _ he
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp at hev
      · exact h0
    exact mem_union_left _ (mem_image.2 ⟨a, mem_Icc.2 ⟨ha1, by omega⟩, rfl⟩)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    have ha : a ≤ S.B := S.exp_le_B n a hn2
      (by rw [he]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    have hc : c ≤ S.B := S.exp_le_B n c hn2
      (by rw [he]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    refine S.covering_core r hr n hn p (2 ^ a + 2 ^ c) hp he
      (mem_union_right _ (mem_image.2 ⟨(a, c), mem_product.2 ⟨mem_range.2 (by omega),
        mem_range.2 (by omega)⟩, rfl⟩)) (fun hp2 hpW' => ?_)
    have hev := hparity hp2 _ he
    rcases le_total a c with hac | hca
    · exact S.two_term p n a c hp hpW' hac hc hev hW0n he
    · rw [add_comm (2 ^ a) (2 ^ c)] at hev he ⊢
      exact S.two_term p n c a hp hpW' hca ha hev hW0n he
  · simp at hl

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

lemma Rem_even (s : ℕ) (hs : s ∈ S.Rem) : Even s := by
  unfold Rem at hs
  rcases mem_union.1 hs with hs | hs
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
    exact Nat.even_pow.2 ⟨even_two, by have := (mem_Icc.1 ha).1; omega⟩
  · obtain ⟨⟨a, t⟩, hat, rfl⟩ := mem_image.1 hs
    simp only [mem_product, mem_Icc] at hat
    exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _

lemma Rem_W0 (s : ℕ) (hs : s ∈ S.Rem) (q : ℕ) (hq : q.Prime) (hqW : q ∣ S.W0) : ¬ q ∣ s := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro h; rw [h] at hqW; exact S.W0_odd.not_two_dvd_nat hqW
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    have := hq.two_le
    exact hq2 (by omega)
  have hD : (2 : ZMod q) ^ S.D = 1 := by
    have h0 : ((S.W0 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hqW
    unfold W0 at h0
    rw [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h0
    simpa using h0
  intro hdvd
  have h0 : ((s : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
  unfold Rem at hs
  rcases mem_union.1 hs with hs | hs
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hs
    push_cast at h0; exact pow_ne_zero a h20 h0
  · obtain ⟨⟨a, t⟩, -, rfl⟩ := mem_image.1 hs
    push_cast at h0
    rw [mul_comm t, pow_mul, hD, one_pow] at h0
    have : (2 : ZMod q) ^ a * (1 + 1) = 2 ^ (a + 1) := by ring
    rw [this] at h0
    exact pow_ne_zero _ h20 h0

/-- **Brun–Titchmarsh for one surviving shift.** -/
lemma bt_shift (hBT : Erdos10.BrunTitchmarsh) (r : S.L → ℕ) (hr : ∀ ℓ : S.L, r ℓ < ℓ.1)
    (s : ℕ) (hs : s ∈ S.Rem) (hpass : S.passes r s) (hWX : (S.W : ℝ) < 2 * S.X) :
    (((S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)).card : ℝ) ≤
      2 * (2 * S.X) / ((Nat.totient S.W : ℝ) * Real.log (2 * S.X / S.W)) := by
  set W := S.W
  have hW : 0 < W := S.W_pos
  set a := (S.beta r % W + W - s % W) % W
  -- `a + s ≡ β`
  have has : a + s ≡ S.beta r [MOD W] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ W).1
    have hsm : s % W ≤ S.beta r % W + W := by have := Nat.mod_lt s hW; omega
    push_cast
    simp only [a]
    rw [ZMod.natCast_mod, Nat.cast_sub hsm, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    ring
  have hmodT : ∀ m ∈ S.T, a + s ≡ S.resid r m [MOD m] := fun m hm =>
    (Nat.ModEq.of_dvd (S.dvd_W m hm) has).trans (S.beta_spec r m hm)
  -- coprimality
  have hcop : Nat.Coprime a W := by
    have h32 := hmodT 32 (by simp [T])
    rw [S.resid_32] at h32
    have hW0 := hmodT S.W0 (by simp [T])
    rw [S.resid_W0] at hW0
    have hsev := S.Rem_even s hs
    have c1 : Nat.Coprime a 32 := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2
      have : (a + s) % 2 = 1 := by
        have := Nat.ModEq.of_dvd (show 2 ∣ 32 by norm_num) h32
        unfold Nat.ModEq at this; rw [this]
      obtain ⟨k, hk⟩ := hsev
      obtain ⟨m, hm⟩ := h2
      omega
    have c2 : Nat.Coprime a S.W0 := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqW
      have hqs : q ∣ a + s := by
        have := Nat.ModEq.of_dvd hqW hW0
        exact (Nat.modEq_zero_iff_dvd).1 this
      exact S.Rem_W0 s hs q hq hqW ((Nat.dvd_add_right hqa).1 hqs)
    have c3 : Nat.Coprime a S.Wp := by
      unfold Wp
      apply Nat.Coprime.prod_right
      intro ℓ h
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (S.ell_prime ℓ h)]
      intro hℓa
      have := hmodT ℓ (by simp [T, h])
      rw [S.resid_ell r ℓ h] at this
      apply hpass ⟨ℓ, h⟩
      have h1 : (a + s) % ℓ = r ⟨ℓ, h⟩ := by rw [this]; exact Nat.mod_eq_of_lt (hr ⟨ℓ, h⟩)
      have ha0 : a % ℓ = 0 := Nat.mod_eq_zero_of_dvd hℓa
      rw [Nat.add_mod, ha0, zero_add, Nat.mod_mod] at h1
      exact h1
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c1 c2) c3
  -- the injection into primes `≡ a (mod W)`
  set P := (range (⌊(0 : ℝ) + 2 * S.X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (0 : ℝ) < (p : ℝ) ∧ p ≡ a [MOD W])
  have hmaps : ∀ n ∈ (S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime), n - s ∈ P := by
    intro n hn
    simp only [mem_filter, cls, mem_Icc] at hn
    obtain ⟨⟨⟨hX, hn2⟩, hβ⟩, hsn, hpr⟩ := hn
    simp only [P, mem_filter, mem_range]
    refine ⟨?_, hpr, by exact_mod_cast hpr.pos, ?_⟩
    · rw [zero_add, show (2 : ℝ) * S.X = ((2 * S.X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]; omega
    · have h1 : n - s + s ≡ a + s [MOD W] := by rw [Nat.sub_add_cancel hsn]; exact hβ.trans has.symm
      exact Nat.ModEq.add_right_cancel' s h1
  have hinj : Set.InjOn (fun n => n - s) ((S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)) := by
    intro n hn n' hn' h
    simp only [coe_filter, Set.mem_setOf_eq] at hn hn'
    simp only at h
    omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  have hbt := hBT 0 (2 * S.X) W a (by omega) hcop le_rfl hWX
  rw [zero_add] at hbt
  calc (((S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)).card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by simpa [P] using hbt

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

/-- the residue choices -/
noncomputable def R : Finset (S.L → ℕ) := Fintype.piFinset (fun ℓ : S.L => QR ℓ.1)

lemma R_lt (r : S.L → ℕ) (hr : r ∈ S.R) : ∀ ℓ : S.L, r ℓ < ℓ.1 := by
  intro ℓ
  have := Fintype.mem_piFinset.1 hr ℓ
  simp only [QR, mem_filter, mem_range] at this
  exact this.1

lemma R_nonempty : S.R.Nonempty :=
  ⟨fun _ => 1, Fintype.mem_piFinset.2 fun ℓ => one_mem_QR ℓ.1 (S.ell_prime ℓ.1 ℓ.2).two_le⟩

lemma R_card : (S.R.card : ℝ) = ∏ ℓ : S.L, ((QR ℓ.1).card : ℝ) := by
  unfold R; rw [Fintype.card_piFinset]; push_cast; rfl

open Classical in
/-- the number of residue choices passing the checks for a surviving shift -/
lemma passes_card (s : ℕ) (hs : s ∈ S.Rem) :
    (((S.R).filter (fun r => S.passes r s)).card : ℝ) ≤
      S.R.card * ∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1)) := by
  have e : (S.R).filter (fun r => S.passes r s) =
      Fintype.piFinset (fun ℓ : S.L => (QR ℓ.1).erase (s % ℓ.1)) := by
    ext r
    rw [mem_filter, Fintype.mem_piFinset, R, Fintype.mem_piFinset]
    simp only [passes, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩ ℓ; exact ⟨fun h => h2 ℓ h.symm, h1 ℓ⟩
    · intro h; exact ⟨fun ℓ => (h ℓ).2, fun ℓ he => (h ℓ).1 he.symm⟩
  rw [e, Fintype.card_piFinset, S.R_card]
  push_cast
  rw [← prod_coe_sort S.L, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro ℓ _; exact Nat.cast_nonneg _
  · intro ℓ _
    have hmem := S.Rem_QR s hs ℓ.1 ℓ.2
    rw [card_erase_of_mem hmem]
    have hq1 : 1 ≤ (QR ℓ.1).card := card_pos.2 ⟨_, hmem⟩
    have hqle := QR_card_le ℓ.1 (S.ell_prime ℓ.1 ℓ.2) (good_ne_two S.b ℓ.1 (S.hL ℓ.1 ℓ.2))
    have hℓ3 := S.ell_ge ℓ.1 ℓ.2
    have h2q : 2 * (QR ℓ.1).card ≤ ℓ.1 - 1 := by
      have := Nat.div_mul_le_self (ℓ.1 - 1) 2; omega
    rw [Nat.cast_sub hq1]
    have h2q' : 2 * ((QR ℓ.1).card : ℝ) ≤ (ℓ.1 : ℝ) - 1 := by
      have : ((2 * (QR ℓ.1).card : ℕ) : ℝ) ≤ ((ℓ.1 - 1 : ℕ) : ℝ) := by exact_mod_cast h2q
      push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ.1)] at this; exact this
    have hl : (3 : ℝ) ≤ ℓ.1 := by exact_mod_cast hℓ3
    have hpos : (0 : ℝ) < (ℓ.1 : ℝ) - 1 := by linarith
    rw [mul_sub, mul_one, Nat.cast_one]
    have : ((QR ℓ.1).card : ℝ) * (2 / ((ℓ.1 : ℝ) - 1)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hpos]; linarith
    linarith

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

open Classical in
/-- the represented inputs of the class -/
noncomputable def E (r : S.L → ℕ) : ℕ := ((S.cls r).filter (fun n => Rep 2 n)).card

/-- the Brun–Titchmarsh bound for one shift -/
noncomputable def BTb : ℝ := 2 * (2 * S.X) / ((Nat.totient S.W : ℝ) * Real.log (2 * S.X / S.W))

lemma BTb_nonneg (hWX : (S.W : ℝ) < 2 * S.X) : 0 ≤ S.BTb := by
  unfold BTb
  have hW : (0 : ℝ) < S.W := by exact_mod_cast S.W_pos
  have h1 : 1 < 2 * (S.X : ℝ) / S.W := by rw [one_lt_div hW]; exact hWX
  have := Real.log_pos h1
  have : (0 : ℝ) ≤ Nat.totient S.W := Nat.cast_nonneg _
  positivity

open Classical in
lemma E_le (hBT : Erdos10.BrunTitchmarsh) (r : S.L → ℕ) (hr : r ∈ S.R) (hWX : (S.W : ℝ) < 2 * S.X) :
    (S.E r : ℝ) ≤ S.Disc.card + ((S.Rem).filter (fun s => S.passes r s)).card * S.BTb := by
  have hlt := S.R_lt r hr
  have hsub : (S.cls r).filter (fun n => Rep 2 n) ⊆ S.Disc ∪
      ((S.Rem).filter (fun s => S.passes r s)).biUnion
        (fun s => (S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)) := by
    intro n hn
    rw [mem_filter] at hn
    rcases S.covering r hlt n hn.1 hn.2 with h | ⟨s, hs, hp, hsn, hpr⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨s, mem_filter.2 ⟨hs, hp⟩, mem_filter.2 ⟨hn.1, hsn, hpr⟩⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le S.Disc (((S.Rem).filter (fun s => S.passes r s)).biUnion
        (fun s => (S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)))
  have h3 := card_biUnion_le (s := (S.Rem).filter (fun s => S.passes r s))
    (t := fun s => (S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime))
  have h4 : (∑ s ∈ (S.Rem).filter (fun s => S.passes r s),
      (((S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)).card : ℝ)) ≤
      ((S.Rem).filter (fun s => S.passes r s)).card * S.BTb := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro s hs
    rw [mem_filter] at hs
    exact S.bt_shift hBT r hlt s hs.1 hs.2 hWX
  unfold E
  have : (((S.cls r).filter (fun n => Rep 2 n)).card : ℝ) ≤ S.Disc.card +
      ∑ s ∈ (S.Rem).filter (fun s => S.passes r s),
        (((S.cls r).filter (fun n => s ≤ n ∧ (n - s).Prime)).card : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  linarith

open Classical in
/-- **Averaging over the residue choices.** -/
lemma exists_good (hBT : Erdos10.BrunTitchmarsh) (hWX : (S.W : ℝ) < 2 * S.X) :
    ∃ r ∈ S.R, (S.E r : ℝ) ≤ S.Disc.card + S.Rem.card * (∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1))) * S.BTb := by
  set P := ∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1))
  have hB0 := S.BTb_nonneg hWX
  have hsum : ∑ r ∈ S.R, (S.E r : ℝ) ≤ ∑ r ∈ S.R, ((S.Disc.card : ℝ) + S.Rem.card * P * S.BTb) := by
    calc ∑ r ∈ S.R, (S.E r : ℝ) ≤ ∑ r ∈ S.R, ((S.Disc.card : ℝ) +
          ((S.Rem).filter (fun s => S.passes r s)).card * S.BTb) :=
          sum_le_sum fun r hr => S.E_le hBT r hr hWX
      _ = S.R.card * (S.Disc.card : ℝ) + S.BTb * ∑ r ∈ S.R, (((S.Rem).filter (fun s => S.passes r s)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
          congr 1; apply sum_congr rfl; intro r _; ring
      _ = S.R.card * (S.Disc.card : ℝ) + S.BTb * ∑ s ∈ S.Rem, (((S.R).filter (fun r => S.passes r s)).card : ℝ) := by
          congr 2
          simp only [card_filter]
          push_cast
          exact sum_comm
      _ ≤ S.R.card * (S.Disc.card : ℝ) + S.BTb * ∑ s ∈ S.Rem, (S.R.card * P) := by
          have := mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => S.passes_card s hs) hB0
          linarith
      _ = ∑ r ∈ S.R, ((S.Disc.card : ℝ) + S.Rem.card * P * S.BTb) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  exact exists_le_of_sum_le S.R_nonempty hsum

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

namespace Setup48

variable (S : Setup48)

lemma totient_Wp : (Nat.totient S.Wp : ℝ) = ∏ ℓ ∈ S.L, ((ℓ : ℝ) - 1) := by
  unfold Wp
  have hL := S.hL
  clear hL
  have key : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ) = ∏ ℓ ∈ T, ((ℓ : ℝ) - 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      rw [prod_insert ha, prod_insert ha]
      have hcop : Nat.Coprime a (∏ ℓ ∈ T, ℓ) := by
        apply Nat.Coprime.prod_right; intro ℓ hℓ
        rw [Nat.coprime_primes (hT a (mem_insert_self _ _)) (hT ℓ (mem_insert_of_mem hℓ))]
        intro h; exact ha (h ▸ hℓ)
      rw [Nat.totient_mul hcop, Nat.totient_prime (hT a (mem_insert_self _ _))]
      push_cast [Nat.cast_sub (hT a (mem_insert_self _ _)).one_le]
      rw [ih (fun ℓ hℓ => hT ℓ (mem_insert_of_mem hℓ))]
  exact key S.L (fun ℓ h => S.ell_prime ℓ h)

lemma Wp_pos : 0 < S.Wp := prod_pos fun ℓ h => (S.ell_prime ℓ h).pos

/-- `W/φ(W) ≤ 2 e⁶ Π ℓ/(ℓ−1)` -/
lemma W_ratio : (S.W : ℝ) / Nat.totient S.W ≤ 2 * Real.exp 6 * ∏ ℓ ∈ S.L, ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
  have h32W0 : Nat.Coprime 32 S.W0 := S.coprime_32_W0
  have hcopWp : Nat.Coprime (32 * S.W0) S.Wp := by
    apply Nat.coprime_mul_iff_left.2 ⟨?_, ?_⟩
    · unfold Wp; apply Nat.Coprime.prod_right; intro ℓ h
      exact S.coprime_32_ell ℓ h
    · unfold Wp; apply Nat.Coprime.prod_right; intro ℓ h
      exact (S.coprime_ell_W0 ℓ h).symm
  have hφ : (Nat.totient S.W : ℝ) = 16 * Nat.totient S.W0 * ∏ ℓ ∈ S.L, ((ℓ : ℝ) - 1) := by
    unfold W
    rw [Nat.totient_mul hcopWp, Nat.totient_mul h32W0]
    push_cast
    rw [S.totient_Wp, show Nat.totient 32 = 16 by decide]; push_cast; ring
  have hW0 := W0_ratio S.j
  have hW0' : (S.W0 : ℝ) / Nat.totient S.W0 ≤ Real.exp 6 := hW0
  have hφ0 : (0 : ℝ) < Nat.totient S.W0 := by exact_mod_cast Nat.totient_pos.2 (by have := S.W0_three; omega)
  have hP : (0 : ℝ) < ∏ ℓ ∈ S.L, ((ℓ : ℝ) - 1) :=
    prod_pos fun ℓ h => by have := S.ell_ge ℓ h; have : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
                           linarith
  rw [hφ, prod_div_distrib]
  unfold W Wp
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have : (S.W0 : ℝ) ≤ Real.exp 6 * Nat.totient S.W0 := by rwa [div_le_iff₀ hφ0] at hW0'
  have hpr : (0 : ℝ) < ∏ ℓ ∈ S.L, (ℓ : ℝ) := prod_pos fun ℓ h => by exact_mod_cast (S.ell_prime ℓ h).pos
  calc 32 * (S.W0 : ℝ) * ∏ ℓ ∈ S.L, (ℓ : ℝ) ≤ 32 * (Real.exp 6 * Nat.totient S.W0) * ∏ ℓ ∈ S.L, (ℓ : ℝ) := by
        gcongr
    _ = 2 * Real.exp 6 * ((∏ ℓ ∈ S.L, (ℓ : ℝ)) / ∏ ℓ ∈ S.L, ((ℓ : ℝ) - 1)) *
          (16 * Nat.totient S.W0 * ∏ ℓ ∈ S.L, ((ℓ : ℝ) - 1)) := by field_simp; ring

/-- `Π (1 − 2/(ℓ−1)) · ℓ/(ℓ−1) ≤ exp(−Σ 1/ℓ)` -/
lemma prod_le_exp : (∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1))) * ∏ ℓ ∈ S.L, ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ≤
    Real.exp (-∑ ℓ ∈ S.L, (1 / (ℓ : ℝ))) := by
  rw [← prod_mul_distrib, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro ℓ h
    have := S.ell_ge ℓ h; have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
    have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have : 0 ≤ 1 - 2 / ((ℓ : ℝ) - 1) := by linarith
    positivity
  · intro ℓ h
    have := S.ell_ge ℓ h; have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
    have hne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have e : (1 - 2 / ((ℓ : ℝ) - 1)) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) = ((ℓ : ℝ) - 3) * ℓ / ((ℓ : ℝ) - 1) ^ 2 := by
      field_simp; ring
    rw [e]
    calc ((ℓ : ℝ) - 3) * ℓ / ((ℓ : ℝ) - 1) ^ 2 ≤ 1 - 1 / (ℓ : ℝ) := by
          rw [div_le_iff₀ (by nlinarith)]
          have : (1 - 1 / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) ^ 2 = ((ℓ : ℝ) - 1) ^ 3 / ℓ := by field_simp
          rw [this, le_div_iff₀ (by linarith)]
          nlinarith
      _ ≤ Real.exp (-(1 / (ℓ : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / (ℓ : ℝ))); linarith

end Setup48

end E5.Lower

namespace E5.Lower

open Finset Real

lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

namespace Setup48

variable (S : Setup48)

lemma W_le : (S.W : ℝ) ≤ 32 * 2 ^ S.D * S.Wp := by
  unfold W
  have : S.W0 ≤ 2 ^ S.D := Nat.sub_le _ _
  have : (S.W0 : ℝ) ≤ 2 ^ S.D := by exact_mod_cast this
  push_cast
  have : (0 : ℝ) ≤ S.Wp := Nat.cast_nonneg _
  nlinarith

lemma X_eq : (S.X : ℝ) = (2 ^ S.D) ^ S.b := by unfold X; push_cast; rw [← pow_mul, mul_comm]

lemma omega_W : S.W.primeFactors.card ≤ 5 + S.D + S.Wp := by
  have h2 : 2 ^ S.W.primeFactors.card ≤ S.W := by
    calc 2 ^ S.W.primeFactors.card ≤ ∏ p ∈ S.W.primeFactors, p := by
          rw [← prod_const]; exact prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ S.W := Nat.le_of_dvd S.W_pos (Nat.prod_primeFactors_dvd _)
  have h3 : S.W ≤ 2 ^ (5 + S.D + S.Wp) := by
    unfold W
    rw [pow_add, pow_add]
    have : S.W0 ≤ 2 ^ S.D := Nat.sub_le _ _
    have : S.Wp ≤ 2 ^ S.Wp := (Nat.lt_two_pow_self).le
    calc 32 * S.W0 * S.Wp ≤ 2 ^ 5 * 2 ^ S.D * 2 ^ S.Wp := by gcongr; norm_num
      _ = _ := rfl
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h2.trans h3)

lemma Disc_card : (S.Disc.card : ℝ) ≤ (6 + S.D + S.Wp) * (1 + (S.B + 1) + (S.B + 1) ^ 2) := by
  have h1 : S.Disc.card ≤ S.PW.card * S.Sh.card := by
    unfold Disc; rw [← card_product]; exact card_image_le
  have h2 : S.PW.card ≤ 6 + S.D + S.Wp := by
    unfold PW; have := card_insert_le 2 S.W.primeFactors; have := S.omega_W; omega
  have h3 : S.Sh.card ≤ 1 + (S.B + 1) + (S.B + 1) ^ 2 := by
    unfold Sh
    refine (card_union_le _ _).trans ?_
    have := card_union_le ({0} : Finset ℕ) ((range (S.B + 1)).image (fun a => 2 ^ a))
    have h4 := card_image_le (s := range (S.B + 1)) (f := fun a => 2 ^ a)
    have h5 := card_image_le (s := (range (S.B + 1)) ×ˢ (range (S.B + 1))) (f := fun x => 2 ^ x.1 + 2 ^ x.2)
    rw [card_product, card_range] at h5
    rw [card_range] at h4
    simp only [card_singleton] at this
    nlinarith
  have := Nat.mul_le_mul h2 h3
  exact_mod_cast h1.trans this

end Setup48

lemma aux_xw (Y P Wp W : ℝ) (hY : 0 < Y) (hP : 0 ≤ P) (hWp : 0 < Wp) (hW : W ≤ 32 * Y * Wp)
    (hW0 : 0 < W) : P / (32 * Wp) ≤ Y * P / W := by
  rw [div_le_div_iff₀ (by positivity) hW0]; nlinarith

lemma aux_wx (Y P Wp W : ℝ) (hY : 1 ≤ Y) (h16 : 16 * Wp < P) (hW : W ≤ 32 * Y * Wp) :
    W < 2 * (Y * P) := by nlinarith

lemma aux_log (Y P Wp W : ℝ) (hY : 1 ≤ Y) (h16 : 16 * Wp ≤ Y) (h3 : Y ^ 3 ≤ P) (hW : W ≤ 32 * Y * Wp)
    (hWp : 0 < Wp) : Y * W ≤ 2 * (Y * P) := by
  have h2 : 16 * Wp ≤ Y ^ 2 := by nlinarith
  have h4 : Y * W ≤ 32 * Y ^ 2 * Wp := by nlinarith
  have h5 : 32 * Y ^ 2 * Wp ≤ 2 * Y ^ 4 := by nlinarith
  have h6 : Y ^ 4 = Y * Y ^ 3 := by ring
  nlinarith

lemma aux_rem (b D x : ℝ) (hb : 0 ≤ b) (hD : 2 ≤ D) (hx : x ≤ (b + 1) * (b * D + 1 + 1)) :
    x ≤ (b + 1) * (b + 2) * D := by nlinarith

lemma aux_c1 (b Wp D : ℝ) (hb : 0 ≤ b) (hWp : 0 ≤ Wp) (hD : 1 ≤ D) : 6 + D + Wp ≤ (b + Wp + 7) * (D + 1) := by
  nlinarith

lemma aux_c2 (b Wp D : ℝ) (hb : 0 ≤ b) (hWp : 0 ≤ Wp) (hD : 1 ≤ D) : b * D + 3 ≤ (b + Wp + 7) * (D + 1) := by
  nlinarith

lemma aux_sq (x : ℝ) (hx : 0 ≤ x) : 1 + (x + 2) + (x + 2) ^ 2 ≤ (x + 3) ^ 2 := by nlinarith

lemma aux_md (M D Y : ℝ) (hM : 0 ≤ M) (h2 : 2 * M ≤ D) (hD : 1 ≤ D) (hsq : D ^ 2 ≤ Y) : M * (D + 1) ≤ Y := by
  nlinarith

lemma aux_mc (c Wp : ℝ) (hc : 1 ≤ c) (hWp : 1 ≤ Wp) : 384 * c ^ 3 * Wp ≤ (384 * c ^ 3 * Wp) ^ 3 := by
  have h1 : (1 : ℝ) ≤ 384 * c ^ 3 * Wp := by
    have : (1 : ℝ) ≤ c ^ 3 := one_le_pow₀ hc
    nlinarith
  have h2 : (1 : ℝ) ≤ (384 * c ^ 3 * Wp) ^ 2 := one_le_pow₀ h1
  nlinarith

lemma aux_floor (x w q m : ℝ) (hw : 0 < w) (hx : x = w * q + m) (hm : m < w) : x / w - 1 ≤ q := by
  rw [sub_le_iff_le_add, div_le_iff₀ hw]; nlinarith

noncomputable def KB48 (b : ℕ) : ℝ := 8 * Real.exp 6 * ((b : ℝ) + 1) * ((b : ℝ) + 2) / Real.log 2

namespace Setup48

open Classical in
/-- **The count for one setup**: for `D` large and `Σ_{ℓ∈𝓛} 1/ℓ ≥ log(4 K_b)`, the class has
`≥ X^{1−1/b}/(64 Π ℓ)` exceptions. -/
lemma count (S : Setup48) (hBT : Erdos10.BrunTitchmarsh)
    (hLsum : Real.log (4 * KB48 S.b) ≤ ∑ ℓ ∈ S.L, (1 / (ℓ : ℝ)))
    (hD4 : 4 ≤ S.D) (hD16 : 16 * S.Wp ≤ S.D)
    (hDM : 2 * (384 * (S.b + S.Wp + 7) ^ 3 * S.Wp) ≤ S.D) :
    1 / (64 * (S.Wp : ℝ)) * (S.X : ℝ) ^ (1 - 1 / (S.b : ℝ)) ≤
      (((Icc S.X (2 * S.X)).filter (fun n => n % 32 = 31 ∧ ¬ Rep 2 n)).card : ℝ) := by
  set b := S.b with hbdef
  set Wp := S.Wp with hWpdef
  set Kb := KB48 b
  have hb : 4 ≤ b := S.hb
  have hKb : 0 < Kb := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); simp only [Kb, KB48]; positivity
  have hWp : 1 ≤ Wp := S.Wp_pos
  set c := b + Wp + 7
  set M := 384 * c ^ 3 * Wp
  have hSWp : S.Wp = Wp := rfl
  -- real-number facts
  have hD2 : (2 : ℝ) ^ S.D ≥ S.D := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hWpR : (1 : ℝ) ≤ Wp := by exact_mod_cast hWp
  have hbR : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hXD : (S.X : ℝ) = (2 : ℝ) ^ S.D * ((2 : ℝ) ^ S.D) ^ (b - 1) := by
    rw [S.X_eq, ← pow_succ']; congr 1; omega
  have hpowb : ((2 : ℝ) ^ S.D) ^ 3 ≤ ((2 : ℝ) ^ S.D) ^ (b - 1) :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  have h16 : 16 * (Wp : ℝ) ≤ (2 : ℝ) ^ S.D := by
    have : (16 * Wp : ℕ) ≤ S.D := hD16
    have : ((16 * Wp : ℕ) : ℝ) ≤ S.D := by exact_mod_cast this
    push_cast at this; linarith
  have hW := S.W_le
  rw [hSWp] at hW
  have hWpos : (0 : ℝ) < S.W := by exact_mod_cast S.W_pos
  set Y : ℝ := (2 : ℝ) ^ S.D
  have hY1 : (1 : ℝ) ≤ Y := one_le_pow₀ (by norm_num)
  -- `X/W ≥ Y^{b-1}/(32 Wp)`
  have hXW : ((S.X : ℝ) / S.W) ≥ Y ^ (b - 1) / (32 * Wp) := by
    rw [hXD, ge_iff_le]
    exact aux_xw Y _ Wp _ (by positivity) (by positivity) (by positivity) hW hWpos
  have hWX : (S.W : ℝ) < 2 * S.X := by
    rw [hXD]
    have : 16 * (Wp : ℝ) < Y ^ (b - 1) := by
      have hY16 : 16 ≤ Y := by linarith
      have hY2 : (256 : ℝ) ≤ Y ^ 2 := by
        have := mul_le_mul hY16 hY16 (by norm_num) (by linarith)
        rw [sq]; linarith
      calc 16 * (Wp : ℝ) ≤ Y := h16
        _ < 256 * Y := by linarith
        _ ≤ Y ^ 2 * Y := mul_le_mul_of_nonneg_right hY2 (by linarith)
        _ = Y ^ 3 := by ring
        _ ≤ Y ^ (b - 1) := hpowb
    exact aux_wx Y _ Wp _ hY1 this hW
  -- the good residue choice
  obtain ⟨r, hrR, hEr⟩ := S.exists_good hBT hWX
  -- `log(2X/W) ≥ D log 2`
  have hlog : (S.D : ℝ) * Real.log 2 ≤ Real.log (2 * S.X / S.W) := by
    rw [← Real.log_rpow (by norm_num), Real.rpow_natCast]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hWpos, hXD]
    exact aux_log Y _ Wp _ hY1 h16 hpowb hW (by positivity)
  -- the Brun–Titchmarsh term is `≤ (X/W)/4`
  have hmain : (S.Rem.card : ℝ) * (∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1))) * S.BTb ≤ ((S.X : ℝ) / S.W) / 4 := by
    have hRem : (S.Rem.card : ℝ) ≤ ((b : ℝ) + 1) * ((b : ℝ) + 2) * S.D := by
      have := S.Rem_card
      have : (S.Rem.card : ℝ) ≤ ((S.b + 1) * (S.B + 1) : ℕ) := by exact_mod_cast this
      push_cast at this
      unfold Setup48.B at this; push_cast at this
      have hD2' : (2 : ℝ) ≤ S.D := by exact_mod_cast (by omega : 2 ≤ S.D)
      have hb' : (S.b : ℝ) = b := rfl
      rw [hb'] at this
      exact aux_rem b S.D _ (by positivity) hD2' this
    have hratio := S.W_ratio
    have hpe := S.prod_le_exp
    have hexp : Real.exp (-∑ ℓ ∈ S.L, (1 / (ℓ : ℝ))) ≤ 1 / (4 * Kb) := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      calc 4 * Kb = Real.exp (Real.log (4 * Kb)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (∑ ℓ ∈ S.L, (1 / (ℓ : ℝ))) := Real.exp_le_exp.2 hLsum
    set P := ∏ ℓ ∈ S.L, (1 - 2 / ((ℓ : ℝ) - 1))
    set Q := ∏ ℓ ∈ S.L, ((ℓ : ℝ) / ((ℓ : ℝ) - 1))
    have hP0 : 0 ≤ P := prod_nonneg fun ℓ h => by
      have := S.ell_ge ℓ h; have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast this
      have : 2 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hφpos : (0 : ℝ) < Nat.totient S.W := by exact_mod_cast Nat.totient_pos.2 S.W_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hDpos : (0 : ℝ) < S.D := by exact_mod_cast (by omega : 0 < S.D)
    have hBT' : S.BTb ≤ 4 * S.X / (Nat.totient S.W * (S.D * Real.log 2)) := by
      unfold Setup48.BTb
      rw [show 2 * (2 * (S.X : ℝ)) = 4 * S.X by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlog hφpos.le
    have hXφ : (S.X : ℝ) / Nat.totient S.W ≤ (S.X / S.W) * (2 * Real.exp 6 * Q) := by
      have : (S.X : ℝ) / Nat.totient S.W = (S.X / S.W) * (S.W / Nat.totient S.W) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left hratio (by positivity)
    have hB0 := S.BTb_nonneg hWX
    calc (S.Rem.card : ℝ) * P * S.BTb ≤ ((b : ℝ) + 1) * ((b : ℝ) + 2) * S.D * P *
          (4 * S.X / (Nat.totient S.W * (S.D * Real.log 2))) := by gcongr
      _ = (4 * ((b : ℝ) + 1) * ((b : ℝ) + 2) / Real.log 2) * P * ((S.X : ℝ) / Nat.totient S.W) := by
          field_simp
      _ ≤ (4 * ((b : ℝ) + 1) * ((b : ℝ) + 2) / Real.log 2) * P * ((S.X / S.W) * (2 * Real.exp 6 * Q)) := by
          gcongr
      _ = ((S.X : ℝ) / S.W) * (Kb * (P * Q)) := by simp only [Kb, KB48]; ring
      _ ≤ ((S.X : ℝ) / S.W) * (Kb * (1 / (4 * Kb))) := by
          gcongr; exact hpe.trans hexp
      _ = ((S.X : ℝ) / S.W) / 4 := by field_simp
  -- the discarded inputs are few
  have hdisc : (S.Disc.card : ℝ) + 2 ≤ ((S.X : ℝ) / S.W) / 4 := by
    have hd := S.Disc_card
    rw [hSWp] at hd
    have hcR : (c : ℝ) = b + Wp + 7 := by show ((b + Wp + 7 : ℕ) : ℝ) = _; push_cast; ring
    have hB : (S.B : ℝ) + 1 = b * S.D + 2 := by unfold Setup48.B; push_cast; ring
    rw [hB] at hd
    set Dr := (S.D : ℝ)
    have hD1 : (1 : ℝ) ≤ Dr := by
      have : 1 ≤ S.D := by omega
      show (1 : ℝ) ≤ (S.D : ℝ); exact_mod_cast this
    have hcD : (6 + Dr + Wp) ≤ c * (Dr + 1) := by rw [hcR]; exact aux_c1 _ _ _ (by positivity) (by positivity) hD1
    have hcD2 : (1 + (b * Dr + 2) + (b * Dr + 2) ^ 2) ≤ (c * (Dr + 1)) ^ 2 := by
      have h1 : (b : ℝ) * Dr + 3 ≤ c * (Dr + 1) := by
        rw [hcR]; exact aux_c2 _ _ _ (by positivity) (by positivity) hD1
      have h2 := aux_sq ((b : ℝ) * Dr) (by positivity)
      exact h2.trans (pow_le_pow_left₀ (by positivity) h1 2)
    have hpoly : (S.Disc.card : ℝ) + 2 ≤ 3 * (c : ℝ) ^ 3 * (Dr + 1) ^ 3 := by
      have : (6 + Dr + Wp) * (1 + (b * Dr + 2) + (b * Dr + 2) ^ 2) ≤ (c * (Dr + 1)) * (c * (Dr + 1)) ^ 2 :=
        mul_le_mul hcD hcD2 (by positivity) (by positivity)
      have hc1 : (1 : ℝ) ≤ c := by rw [hcR]; linarith
      have h1 : (1 : ℝ) ≤ (c : ℝ) ^ 3 * (Dr + 1) ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1)
        (one_le_pow₀ (by linarith))
      have e : (c * (Dr + 1)) * (c * (Dr + 1)) ^ 2 = (c : ℝ) ^ 3 * (Dr + 1) ^ 3 := by ring
      linarith
    -- `Y ≥ M (D+1)` from `2^D ≥ D²`
    have hsq : Dr ^ 2 ≤ Y := by
      have h := sq_le_two_pow S.D hD4
      have : ((S.D ^ 2 : ℕ) : ℝ) ≤ ((2 ^ S.D : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; exact this
    have hMD : (M : ℝ) * (Dr + 1) ≤ Y := by
      have hM2 : 2 * (M : ℝ) ≤ Dr := by
        have : ((2 * M : ℕ) : ℝ) ≤ (S.D : ℝ) := by exact_mod_cast hDM
        push_cast at this; exact this
      exact aux_md M Dr Y (Nat.cast_nonneg _) hM2 hD1 hsq
    have hM : (M : ℝ) = 384 * (c : ℝ) ^ 3 * Wp := by show ((384 * c ^ 3 * Wp : ℕ) : ℝ) = _; push_cast; ring
    have hY3 : ((M : ℝ) * (Dr + 1)) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by positivity) hMD 3
    have hMc : (384 : ℝ) * c ^ 3 * Wp ≤ (M : ℝ) ^ 3 := by
      rw [hM]
      exact aux_mc c Wp (by rw [hcR]; linarith) hWpR
    have hgoal : 3 * (c : ℝ) ^ 3 * (Dr + 1) ^ 3 ≤ Y ^ (b - 1) / (32 * Wp) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : 3 * (c : ℝ) ^ 3 * (Dr + 1) ^ 3 * (32 * Wp * 4) = (384 * c ^ 3 * Wp) * (Dr + 1) ^ 3 := by ring
      rw [this]
      calc (384 * (c : ℝ) ^ 3 * Wp) * (Dr + 1) ^ 3 ≤ (M : ℝ) ^ 3 * (Dr + 1) ^ 3 :=
            mul_le_mul_of_nonneg_right hMc (by positivity)
        _ = ((M : ℝ) * (Dr + 1)) ^ 3 := by ring
        _ ≤ Y ^ 3 := hY3
        _ ≤ Y ^ (b - 1) := hpowb
    have : Y ^ (b - 1) / (32 * Wp) / 4 ≤ ((S.X : ℝ) / S.W) / 4 := by
      have := hXW; linarith
    linarith
  -- counting the exceptions
  have hcls := S.cls_card r
  have hsplit := card_filter_add_card_filter_not (s := S.cls r) (fun n => Rep 2 n)
  have hexc : ((S.cls r).filter (fun n => ¬ Rep 2 n)) ⊆
      (Icc S.X (2 * S.X)).filter (fun n => n % 32 = 31 ∧ ¬ Rep 2 n) := by
    intro n hn
    rw [mem_filter] at hn ⊢
    exact ⟨(mem_filter.1 hn.1).1, (S.cls_props r (S.R_lt r hrR) n hn.1).1, hn.2⟩
  have hfloor : ((S.X : ℝ) / S.W) - 1 ≤ ((S.X / S.W : ℕ) : ℝ) := by
    have := Nat.div_add_mod S.X S.W
    have hm := Nat.mod_lt S.X S.W_pos
    have h1 : (S.X : ℝ) = S.W * ((S.X / S.W : ℕ) : ℝ) + ((S.X % S.W : ℕ) : ℝ) := by exact_mod_cast this.symm
    have h2 : ((S.X % S.W : ℕ) : ℝ) < S.W := by exact_mod_cast hm
    exact aux_floor _ _ _ _ hWpos h1 h2
  have hcard1 : ((S.X : ℝ) / S.W) - 2 ≤ ((S.cls r).card : ℝ) := by
    have : ((S.X / S.W - 1 : ℕ) : ℝ) ≥ ((S.X / S.W : ℕ) : ℝ) - 1 := by
      rcases Nat.eq_zero_or_pos (S.X / S.W) with h0 | h0
      · rw [h0]; simp
      · rw [Nat.cast_sub h0]; simp
    have : ((S.X / S.W - 1 : ℕ) : ℝ) ≤ (S.cls r).card := by exact_mod_cast hcls
    linarith
  have hEr' : (S.E r : ℝ) = (((S.cls r).filter (fun n => Rep 2 n)).card : ℝ) := by unfold Setup48.E; rfl
  have hexc_card : ((S.X : ℝ) / S.W) / 2 ≤ (((S.cls r).filter (fun n => ¬ Rep 2 n)).card : ℝ) := by
    have : (((S.cls r).filter (fun n => Rep 2 n)).card : ℝ) + ((S.cls r).filter (fun n => ¬ Rep 2 n)).card =
        (S.cls r).card := by exact_mod_cast hsplit
    linarith
  -- `X/W ≥ X^{1−1/b}/(32 Wp)`
  have hXb : (S.X : ℝ) ^ (1 - 1 / (b : ℝ)) = (S.X : ℝ) / Y := by
    have hX0 : (0 : ℝ) < S.X := by rw [hXD]; positivity
    rw [Real.rpow_sub hX0, Real.rpow_one]
    congr 1
    rw [S.X_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    rw [show ((b : ℕ) : ℝ) * (1 / (b : ℝ)) = 1 by field_simp, Real.rpow_one]
  calc 1 / (64 * (Wp : ℝ)) * (S.X : ℝ) ^ (1 - 1 / (b : ℝ)) = ((S.X : ℝ) / (32 * Y * Wp)) / 2 := by
        rw [hXb]; field_simp; ring
    _ ≤ ((S.X : ℝ) / S.W) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply div_le_div_of_nonneg_left (by positivity) hWpos (by linarith)
    _ ≤ (((S.cls r).filter (fun n => ¬ Rep 2 n)).card : ℝ) := hexc_card
    _ ≤ _ := by exact_mod_cast card_le_card hexc


end Setup48

open Classical in
/-- **Proposition 4.8 (Fermat factors and quadratic residues)**, modulo Brun–Titchmarsh and
Dirichlet's theorem with divergent reciprocal sum. For each fixed `b ≥ 4` there are arbitrarily large
`X` for which `[X, 2X]` contains `≫_b X^{1−1/b}` integers `n ≡ 31 (mod 32)` with no representation as a
prime plus at most two powers of two (and `¬ Rep 3 (n+1)` for each of them, `successor_not_rep`). -/
theorem prop_4_8 (hBT : Erdos10.BrunTitchmarsh) (hDir : DirichletRecip) (b : ℕ) (hb : 4 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      c * (X : ℝ) ^ (1 - 1 / (b : ℝ)) ≤
        (((Icc X (2 * X)).filter (fun n => n % 32 = 31 ∧ ¬ Rep 2 n)).card : ℝ) := by
  have hKb : 0 < KB48 b := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); unfold KB48; positivity
  have hA := Amod_pos b
  have hcop : Nat.Coprime (Amod b - 1) (Amod b) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Amod b from hA)
    rw [show Amod b - 1 = k by omega, hk]
    exact Nat.coprime_add_self_right.2 (Nat.coprime_one_right k)
  obtain ⟨L, hLp, hLsum⟩ := hDir (Amod b) (Amod b - 1) hA hcop (Real.log (4 * KB48 b)) (Amod b)
  have hLgood : ∀ ℓ ∈ L, GoodPrime b ℓ := by
    intro ℓ h
    obtain ⟨h1, h2, h3⟩ := hLp ℓ h
    exact ⟨h1, by rw [h2]; exact Nat.mod_eq_of_lt (by omega), h3⟩
  set K := ∏ ℓ ∈ L, Nat.totient (orderOf (2 : ZMod ℓ))
  have hK : 1 ≤ K := by
    apply Nat.one_le_iff_ne_zero.2
    rw [prod_ne_zero_iff]
    intro ℓ h
    haveI : Fact ℓ.Prime := ⟨(hLgood ℓ h).1⟩
    have h20 := good_two_ne_zero b ℓ (hLgood ℓ h)
    have hd0 : 0 < orderOf (2 : ZMod ℓ) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨ℓ - 1, by have := (hLgood ℓ h).1.two_le; omega, ZMod.pow_card_sub_one_eq_one h20⟩)
    exact (Nat.totient_pos.2 hd0).ne'
  set Wp := ∏ ℓ ∈ L, ℓ
  have hWp : 1 ≤ Wp := prod_pos fun ℓ h => (hLgood ℓ h).1.pos
  refine ⟨1 / (64 * Wp), by positivity, fun X₀ => ?_⟩
  set i := max (max X₀ 4) (max (16 * Wp) (2 * (384 * (b + Wp + 7) ^ 3 * Wp)))
  have hi : 1 ≤ i := le_trans (by norm_num) (le_trans (le_max_right X₀ 4) (le_max_left _ _))
  let S : Setup48 := ⟨b, K * i, L, hb, hLgood, dvd_mul_right K i, Nat.one_le_iff_ne_zero.2 (by positivity)⟩
  have hSb : S.b = b := rfl
  have hSL : S.L = L := rfl
  have hSWp : S.Wp = Wp := rfl
  have hDj : K * i ≤ S.D := (Nat.lt_two_pow_self).le
  have hiD : i ≤ S.D := le_trans (Nat.le_mul_of_pos_left i hK) hDj
  have hD4 : 4 ≤ S.D := le_trans (le_trans (le_max_right X₀ 4) (le_max_left _ _)) hiD
  have hD16 : 16 * S.Wp ≤ S.D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hiD
  have hDM : 2 * (384 * (S.b + S.Wp + 7) ^ 3 * S.Wp) ≤ S.D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hiD
  have hX₀ : X₀ ≤ S.X := by
    have h1 : X₀ ≤ S.D := le_trans (le_trans (le_max_left X₀ 4) (le_max_left _ _)) hiD
    have h2 : S.D ≤ S.X := by
      unfold Setup48.X
      calc S.D ≤ 2 ^ S.D := (Nat.lt_two_pow_self).le
        _ ≤ 2 ^ (S.b * S.D) := Nat.pow_le_pow_right (by norm_num)
            (Nat.le_mul_of_pos_left _ (show 0 < S.b by rw [hSb]; omega))
    omega
  have hc := S.count hBT (by rw [hSb, hSL]; exact hLsum) hD4 hD16 hDM
  rw [hSb, hSWp] at hc
  exact ⟨S.X, hX₀, hc⟩

end E5.Lower
