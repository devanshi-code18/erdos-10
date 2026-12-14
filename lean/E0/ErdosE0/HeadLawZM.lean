import ErdosE0.HeadLaw
import ErdosE0.Transfer
import ErdosE0.Discharge

/-!
# Theorem R's head law `ν` on `(ℤ/M)^K` (paper Theorem 9.16, head inputs (H1)–(H2))

From Theorem 9.4's distorted law on the block space of `L = lcm_{p ∈ H ∪ F} ord_p(2) ∣ M`
(`H` = primes dividing `2^M − 1`, `F = F_D ∩ {ord ∣ M}`): push forward to `(ℤ/L)^K` and lift uniformly
to `(ℤ/M)^K`.

* (H1) `ν(G) ≥ 1/2`: `G` = avoid every odd prime of order dividing `M`.
* (H2) `E_ν f ≤ (2/ρ) θ_Q(g) E_U f` for `f ≥ 0` depending on `β mod g`, `g ∣ M`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

/-! ### Lifting from `(ℤ/L)^K` to `(ℤ/M)^K` -/

section Lift

variable {K L M : ℕ} [NeZero L] [NeZero M] (hLM : L ∣ M)

/-- Coordinatewise reduction `(ℤ/M)^K → (ℤ/L)^K`. -/
noncomputable def castV (β : Fin K → ZMod M) : Fin K → ZMod L := fun k => ZMod.castHom hLM (ZMod L) (β k)

/-- `castV` as an additive homomorphism. -/
noncomputable def castVHom : (Fin K → ZMod M) →+ (Fin K → ZMod L) :=
  (ZMod.castHom hLM (ZMod L)).toAddMonoidHom.compLeft (Fin K)

theorem castVHom_apply (β : Fin K → ZMod M) : castVHom (K := K) hLM β = castV hLM β := rfl

theorem castV_surj : Function.Surjective (castV (K := K) hLM) := by
  intro γ
  choose b hb using fun k => ZMod.castHom_surjective hLM (γ k)
  exact ⟨b, funext hb⟩

/-- Every fiber of `castV` has `M^K/L^K` elements. -/
theorem card_fiber (γ : Fin K → ZMod L) :
    ((univ.filter (fun β : Fin K → ZMod M => castV hLM β = γ)).card : ℝ) = (M : ℝ) ^ K / (L : ℝ) ^ K := by
  have heq : ∀ γ' : Fin K → ZMod L, (univ.filter (fun β : Fin K → ZMod M => castV hLM β = γ')).card =
      (univ.filter (fun β : Fin K → ZMod M => castV hLM β = γ)).card := by
    intro γ'
    have h := AddMonoidHom.card_fiber_eq_of_mem_range (castVHom (K := K) hLM)
      (castV_surj hLM γ') (castV_surj hLM γ)
    convert h using 2 <;> (ext β; rw [Finset.mem_filter, Finset.mem_filter]; rfl)
  have htot : (univ : Finset (Fin K → ZMod M)).card =
      ∑ γ' : Fin K → ZMod L, (univ.filter (fun β : Fin K → ZMod M => castV hLM β = γ')).card :=
    Finset.card_eq_sum_card_fiberwise (fun β _ => Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun γ' _ => heq γ'), Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, smul_eq_mul] at htot
  have hL0 : (0 : ℝ) < (L : ℝ) ^ K := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  rw [eq_div_iff hL0.ne', mul_comm]
  exact_mod_cast htot.symm

/-- Fiber average of `f`. -/
noncomputable def fbar (f : (Fin K → ZMod M) → ℝ) (γ : Fin K → ZMod L) : ℝ :=
  (∑ β ∈ univ.filter (fun β : Fin K → ZMod M => castV hLM β = γ), f β) / ((M : ℝ) ^ K / (L : ℝ) ^ K)

theorem cfib_pos : (0 : ℝ) < (M : ℝ) ^ K / (L : ℝ) ^ K := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h2 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  positivity

theorem fbar_nonneg (f : (Fin K → ZMod M) → ℝ) (hf : ∀ β, 0 ≤ f β) (γ : Fin K → ZMod L) :
    0 ≤ fbar hLM f γ :=
  div_nonneg (Finset.sum_nonneg fun β _ => hf β) (cfib_pos (K := K) (L := L) (M := M)).le

theorem fbar_const_on_fiber (f : (Fin K → ZMod M) → ℝ) (γ : Fin K → ZMod L) (c : ℝ)
    (h : ∀ β, castV hLM β = γ → f β = c) : fbar hLM f γ = c := by
  unfold fbar
  rw [Finset.sum_congr rfl (fun β hβ => h β (Finset.mem_filter.1 hβ).2), Finset.sum_const, nsmul_eq_mul,
    card_fiber hLM γ]
  exact mul_div_cancel_left₀ c (cfib_pos (K := K) (L := L) (M := M)).ne'

theorem fbar_ge_on_fiber (f : (Fin K → ZMod M) → ℝ) (γ : Fin K → ZMod L) (c : ℝ)
    (h : ∀ β, castV hLM β = γ → c ≤ f β) : c ≤ fbar hLM f γ := by
  unfold fbar
  rw [le_div_iff₀ (cfib_pos (K := K) (L := L) (M := M)), ← card_fiber hLM γ, mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun β hβ => h β (Finset.mem_filter.1 hβ).2

/-- The uniform mean of `f` is the uniform mean of `fbar f`. -/
theorem sum_fbar (f : (Fin K → ZMod M) → ℝ) :
    (∑ γ : Fin K → ZMod L, fbar hLM f γ) / (L : ℝ) ^ K = (∑ β, f β) / (M : ℝ) ^ K := by
  unfold fbar
  rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (fun β _ => Finset.mem_univ (castV hLM β))]
  have h1 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h2 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  field_simp

/-- Lifted law: `ν_M(β) = ν_L(β mod L) · L^K/M^K`. -/
noncomputable def liftLaw (νL : (Fin K → ZMod L) → ℝ) (β : Fin K → ZMod M) : ℝ :=
  νL (castV hLM β) / ((M : ℝ) ^ K / (L : ℝ) ^ K)

theorem sum_liftLaw_mul (νL : (Fin K → ZMod L) → ℝ) (f : (Fin K → ZMod M) → ℝ) :
    ∑ β, liftLaw hLM νL β * f β = ∑ γ, νL γ * fbar hLM f γ := by
  unfold liftLaw fbar
  rw [← Finset.sum_fiberwise_of_maps_to (g := castV hLM) (t := univ) (fun β _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]; ring

/-- Shift invariance of `fbar` for functions of `β mod g`. -/
theorem fbar_shift {g : ℕ} [NeZero g] (hgM : g ∣ M) (f : (Fin K → ZMod M) → ℝ)
    (hf : ∀ β β' : Fin K → ZMod M, (∀ i, (β i).val % g = (β' i).val % g) → f β = f β')
    (γ γ' : Fin K → ZMod L) (s : Fin K → ZMod M) (hs : castV hLM s = γ - γ')
    (hsg : ∀ k, ZMod.castHom hgM (ZMod g) (s k) = 0) :
    fbar hLM f γ = fbar hLM f γ' := by
  unfold fbar
  congr 1
  refine Finset.sum_nbij' (fun β => β - s) (fun β => β + s) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    have h := (Finset.mem_filter.1 hβ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : castV hLM (β - s) = castV hLM β - castV hLM s := by
      rw [← castVHom_apply, ← castVHom_apply, ← castVHom_apply, map_sub]
    rw [this, h, hs]; abel
  · intro β hβ
    have h := (Finset.mem_filter.1 hβ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : castV hLM (β + s) = castV hLM β + castV hLM s := by
      rw [← castVHom_apply, ← castVHom_apply, ← castVHom_apply, map_add]
    rw [this, h, hs]; abel
  · intro β _; simp
  · intro β _; simp
  · intro β _
    apply hf
    intro i
    have e : ZMod.castHom hgM (ZMod g) ((β - s) i) = ZMod.castHom hgM (ZMod g) (β i) := by
      simp only [Pi.sub_apply, map_sub, hsg i, sub_zero]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val] at e
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e.symm

/-- A lift `s ≡ δ (mod L)`, `s ≡ 0 (mod g)`, when `gcd(g, L) ∣ δ`. -/
theorem exists_shift {g : ℕ} [NeZero g] (hgM : g ∣ M) (δ : ZMod L)
    (hδ : Nat.gcd g L ∣ δ.val) :
    ∃ s : ZMod M, ZMod.castHom hLM (ZMod L) s = δ ∧ ZMod.castHom hgM (ZMod g) s = 0 := by
  obtain ⟨t, ht⟩ := hδ
  refine ⟨(((g : ℤ) * Nat.gcdA g L * t : ℤ) : ZMod M), ?_, ?_⟩
  · rw [map_intCast]
    have hb := Nat.gcd_eq_gcd_ab g L
    have e : ((g : ℤ) * Nat.gcdA g L * t : ℤ) = (Nat.gcd g L * t : ℤ) - L * (Nat.gcdB g L * t) := by
      rw [hb]; ring
    rw [e]
    push_cast
    rw [ZMod.natCast_self, zero_mul, sub_zero]
    rw [← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
  · rw [map_intCast]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_mul]

end Lift

/-! ### Blocks seen by functions of `β mod g` -/

section Blocks

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

/-- Blocks met by `g`: block `0` and the large blocks whose prime divides `g`. -/
noncomputable def blocksOf (P : Finset ℕ) (Q g : ℕ) : Finset ℕ :=
  insert 0 ((Finset.Icc 1 (nb P Q)).filter (fun j => qOf P Q j ∣ g))

theorem modulus_large {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ nb P Q) :
    modulus P Q j = qOf P Q j ^ (bigM P).factorization (qOf P Q j) := by
  unfold modulus blockPrimes
  rw [if_neg (by omega), if_pos h2, Finset.prod_singleton]

theorem gcd_dvd_val_of_Iblk {g j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ nb P Q) (hq : ¬ qOf P Q j ∣ g)
    {x : ZMod (bigM P)} (hx : x ∈ Iblk P Q j) : Nat.gcd g (bigM P) ∣ x.val := by
  rw [mem_Iblk, modulus_large h1 h2] at hx
  have hqp : (qOf P Q j).Prime := (mem_large.1 (qOf_mem h1 h2)).1
  have h0 : (((qOf P Q j ^ (bigM P).factorization (qOf P Q j) * x.val : ℕ)) : ZMod (bigM P)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hx
  have hL := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hcop : Nat.Coprime (Nat.gcd g (bigM P)) (qOf P Q j ^ (bigM P).factorization (qOf P Q j)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp]
    exact fun h => hq (h.trans (Nat.gcd_dvd_left _ _))
  exact hcop.dvd_of_dvd_mul_left ((Nat.gcd_dvd_right _ _).trans hL)

theorem gcd_dvd_expo_sub {g : ℕ} {ω ω' : Fin (nb P Q + 1) → Fin K → ZMod (bigM P)}
    (hω : ω ∈ Ω (S P Q K) (nb P Q + 1)) (hω' : ω' ∈ Ω (S P Q K) (nb P Q + 1))
    (hag : ∀ i : Fin (nb P Q + 1), (i : ℕ) ∈ blocksOf P Q g → ω i = ω' i) (k : Fin K) :
    Nat.gcd g (bigM P) ∣ (expo ω k - expo ω' k).val := by
  haveI : NeZero (Nat.gcd g (bigM P)) := ⟨fun h => NeZero.ne (bigM P) (Nat.eq_zero_of_gcd_eq_zero_right h)⟩
  set φ := ZMod.castHom (Nat.gcd_dvd_right g (bigM P)) (ZMod (Nat.gcd g (bigM P)))
  have hzero : ∀ x : ZMod (bigM P), Nat.gcd g (bigM P) ∣ x.val → φ x = 0 := by
    intro x hx
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hx
  have hterm : ∀ i : Fin (nb P Q + 1), φ (ω i k) = φ (ω' i k) := by
    intro i
    by_cases hi : (i : ℕ) ∈ blocksOf P Q g
    · rw [hag i hi]
    · have hi0 : (i : ℕ) ≠ 0 := fun h => hi (by rw [h]; exact Finset.mem_insert_self _ _)
      have hin : (i : ℕ) ≤ nb P Q := by omega
      have hq : ¬ qOf P Q i ∣ g := fun h => hi (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hin⟩, h⟩))
      have hmem : ∀ ν ∈ Ω (S P Q K) (nb P Q + 1), ν i k ∈ Iblk P Q i := by
        intro ν hν
        have h1 := mem_Ω.1 hν i
        simp only [S, Fintype.mem_piFinset] at h1
        have h2 := h1 k
        simpa [finI] using h2
      rw [hzero _ (gcd_dvd_val_of_Iblk (by omega) hin hq (hmem ω hω)),
        hzero _ (gcd_dvd_val_of_Iblk (by omega) hin hq (hmem ω' hω'))]
  have h : φ (expo ω k - expo ω' k) = 0 := by
    rw [map_sub, expo, expo, map_sum, map_sum, Finset.sum_congr rfl (fun i _ => hterm i), sub_self]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

theorem prod_cdom_blocksOf (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty) {g : ℕ} (hg : g ≠ 0) :
    ∏ j ∈ (blocksOf P Q g).filter (· < nb P Q + 1), cdom P Pc Q K r j ≤
      cdom P Pc Q K r 0 * theta Q g := by
  set A := (Finset.Icc 1 (nb P Q)).filter (fun j => qOf P Q j ∣ g)
  have hfil : (blocksOf P Q g).filter (· < nb P Q + 1) = insert 0 A := by
    unfold blocksOf
    apply Finset.filter_true_of_mem
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · omega
    · have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).2; omega
  have h0A : (0 : ℕ) ∉ A := fun h => by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h).1).1; omega
  rw [hfil, Finset.prod_insert h0A]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (cdom_ge_one hQ hG 0))
  have hcd : ∀ j ∈ A, cdom P Pc Q K r j = (1 - (qOf P Q j : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
    unfold cdom δ
    rw [if_neg (by omega), if_pos ⟨hj1, hjn⟩, one_div]
  have hinj : Set.InjOn (qOf P Q) (A : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_Icc, A] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd hij (qOf_lt_qOf hi.1.1 h hj.1.2).ne
    · exact absurd hij (qOf_lt_qOf hj.1.1 h hi.1.2).ne'
  rw [Finset.prod_congr rfl hcd, ← Finset.prod_image (f := fun q : ℕ => (1 - (q : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) hinj]
  unfold theta
  apply prod_le_prod_of_subset_real
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
    obtain ⟨hqp, -, -, hQq⟩ := mem_large.1 (qOf_mem (P := P) (Q := Q) hj1 hjn)
    exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hqp, (Finset.mem_filter.1 hj).2, hg⟩, hQq⟩
  · intro q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).one_lt
    have h1 : (q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
    have h0 : 0 ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rw [one_le_inv₀ (by linarith)]; linarith

end Blocks

/-! ### The head law -/

section Main

theorem pow_two_mod_dvd {q L : ℕ} (hL : orderOf (2 : ZMod q) ∣ L) [NeZero L] (b : ℕ) :
    (2 : ZMod q) ^ ((b : ZMod L).val) = (2 : ZMod q) ^ b := by
  rw [ZMod.val_natCast]; exact pow_mod_of_orderOf_dvd hL b

theorem head_of_noEv {K L : ℕ} [NeZero L] {q n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hL : ordTwo q ∣ L)
    (γ : Fin K → ZMod L) (b : Fin K → ℕ) (hb : ∀ k, ((b k : ℕ) : ZMod L) = γ k)
    (hne : ¬ (∑ k, (2 : ZMod q) ^ (γ k).val = (((((n : ZMod q) * (2 : ZMod q)⁻¹).val : ℕ)) : ZMod q))) :
    (∑ i, 2 ^ (b i + 1)) % q ≠ n % q := by
  haveI : Fact q.Prime := ⟨hq⟩
  intro h
  apply hne
  have h1 : ((∑ i, 2 ^ (b i + 1) : ℕ) : ZMod q) = (n : ZMod q) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
  push_cast at h1
  have h2 : ∀ k, (2 : ZMod q) ^ (γ k).val = (2 : ZMod q) ^ b k := by
    intro k; rw [← hb k]; exact pow_two_mod_dvd hL (b k)
  have h20 : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq2
  rw [ZMod.natCast_zmod_val, Finset.sum_congr rfl (fun k _ => h2 k)]
  have e : ∑ i, (2 : ZMod q) ^ (b i + 1) = 2 * ∑ i, (2 : ZMod q) ^ b i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h1
  rw [← h1]; field_simp

/-- **Theorem R's head law** on `(ℤ/M)^K`. -/
theorem headLawZ (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG) :
    ∃ (Q : ℕ) (ρ : ℝ) (K₀ : ℕ), 16 ≤ Q ∧ 0 < ρ ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ (M n : ℕ) [NeZero M],
    ∃ ν : (Fin K → ZMod M) → ℝ, (∀ β, 0 ≤ ν β) ∧ ∑ β, ν β = 1 ∧
      1 / 2 ≤ ∑ β, (if (∀ q : ℕ, q.Prime → q ≠ 2 → ordTwo q ∣ M →
          (∑ i, 2 ^ ((β i).val + 1)) % q ≠ n % q) then ν β else 0) ∧
      ∀ g : ℕ, g ∣ M → ∀ f : (Fin K → ZMod M) → ℝ, (∀ β, 0 ≤ f β) →
        (∀ β β' : Fin K → ZMod M, (∀ i, (β i).val % g = (β' i).val % g) → f β = f β') →
        ∑ β, ν β * f β ≤ 2 / ρ * theta Q g * ((∑ β, f β) / (M : ℝ) ^ K) := by
  obtain ⟨Q, D, ρ, K₀, hQ16, hρ, hmain⟩ := main_setup2 hBGK hBC hBSG Erdos10.E0.mertensReciprocal
  refine ⟨Q, ρ, K₀, hQ16, hρ, fun K hK hKe M n _ => ?_⟩
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  -- the head set
  set Pc := (2 ^ M - 1).primeFactors
  have h2M : 2 ≤ 2 ^ M := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM1
  have hPc0 : ∀ p ∈ Pc, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    refine ⟨hpp, fun h2 => ?_⟩
    subst h2
    have : (2 ^ M - 1) % 2 = 1 := by
      have h : 2 ^ M % 2 = 0 := Nat.pow_mod 2 M 2 ▸ by simp [Nat.zero_pow (by omega : 0 < M)]
      omega
    omega
  have hpow : ∀ p : ℕ, p ∣ 2 ^ M - 1 → (2 : ZMod p) ^ M = 1 := by
    intro p hp
    have h := (ZMod.natCast_eq_zero_iff (2 ^ M - 1) p).2 hp
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, sub_eq_zero] at h
    exact h
  have hPcord : ∀ p ∈ Pc, ordTwo p ∣ M := fun p hp =>
    orderOf_dvd_of_pow_eq_one (hpow p (Nat.dvd_of_mem_primeFactors hp))
  have hhead : ∀ q : ℕ, q.Prime → q ≠ 2 → ordTwo q ∣ M → q ∈ Pc := by
    intro q hq _ hd
    have h1 : (2 : ZMod q) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.1 hd
    refine Nat.mem_primeFactors.2 ⟨hq, ?_, by omega⟩
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, h1, sub_self]
  -- the structure set
  set F := (FD Q D).filter (fun p => ordTwo p ∣ M)
  have hFsub : F ⊆ FD Q D := Finset.filter_subset _ _
  have hFall : ∀ p ∈ Pc, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F := fun p hp hsm hd =>
    Finset.mem_filter.2 ⟨mem_FD (hPc0 p hp).1 (hPc0 p hp).2 hsm hd, hPcord p hp⟩
  set P' := Pc ∪ F
  have hP' : OddPrimes P' := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hPc0 p h
    · exact FD_props Q D p (hFsub h)
  haveI : NeZero (bigM P') := ⟨bigM_ne_zero hP'⟩
  have hPcP : Pc ⊆ P' := Finset.subset_union_left
  set r : ℕ → ℕ := fun q => (((n : ZMod q) * (2 : ZMod q)⁻¹)).val
  obtain ⟨hGne, hc0, hbound⟩ := hmain K hK hKe Pc F r hPc0 hFsub hFall
  have hLM : bigM P' ∣ M := by
    apply Finset.lcm_dvd
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hPcord p h
    · exact (Finset.mem_filter.1 h).2
  set L := bigM P'
  set N := nb P' Q + 1
  have hκ := isKernel (r := r) (Pc := Pc) (P := P') (K := K) hQ16 hGne
  have hS : ∀ j, (S P' Q K j).Nonempty := fun j => S_nonempty j
  set expoV : (Fin N → Fin K → ZMod L) → (Fin K → ZMod L) := fun ω k => expo ω k
  set νL : (Fin K → ZMod L) → ℝ := fun γ =>
    ∑ ω ∈ (Ω (S P' Q K) N).filter (fun ω => expoV ω = γ), nu (S P' Q K) (κ P' Pc Q K r) N ω
  have hνL0 : ∀ γ, 0 ≤ νL γ := fun γ => Finset.sum_nonneg fun ω hω =>
    nu_nonneg hκ N ω (Finset.mem_filter.1 hω).1
  have hpush : ∀ G : (Fin K → ZMod L) → ℝ, ∑ γ, νL γ * G γ =
      Enu (S P' Q K) (κ P' Pc Q K r) N (fun ω => G (expoV ω)) := by
    intro G
    unfold Enu
    rw [← Finset.sum_fiberwise_of_maps_to (g := expoV) (t := univ) (fun ω _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [νL, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]
  refine ⟨liftLaw hLM νL, fun β => div_nonneg (hνL0 _) (cfib_pos (K := K) (L := L) (M := M)).le,
    ?_, ?_, ?_⟩
  · -- total mass
    have h := sum_liftLaw_mul hLM νL (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, Finset.sum_congr rfl (fun γ _ => by
      rw [fbar_const_on_fiber hLM (fun _ => (1 : ℝ)) γ 1 (fun _ _ => rfl)]), hpush (fun _ => 1)]
    exact Enu_const hκ hS N 1
  · -- (H1)
    have e : ∑ β, (if (∀ q : ℕ, q.Prime → q ≠ 2 → ordTwo q ∣ M →
          (∑ i, 2 ^ ((β i).val + 1)) % q ≠ n % q) then liftLaw hLM νL β else 0) =
        ∑ β, liftLaw hLM νL β * (if (∀ q : ℕ, q.Prime → q ≠ 2 → ordTwo q ∣ M →
          (∑ i, 2 ^ ((β i).val + 1)) % q ≠ n % q) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun β _ => by split_ifs <;> simp
    rw [e, sum_liftLaw_mul, hpush]
    have hnu := core_nuG (r := r) hP' hPcP hQ16 hGne
    refine le_trans (by linarith) (le_trans hnu (Enu_mono hκ N fun ω _ => ?_))
    by_cases hω : ∀ p ∈ Pc, ¬ Ev r p ω
    · rw [if_pos hω]
      apply fbar_ge_on_fiber
      intro β hβ
      rw [if_pos]
      intro q hq hq2 hqM
      have hqPc := hhead q hq hq2 hqM
      apply head_of_noEv hq hq2 (ordTwo_dvd_bigM (hPcP hqPc)) (expoV ω) (fun i => (β i).val)
      · intro k
        rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hLM)]
        exact congrFun hβ k
      · exact hω q hqPc
    · rw [if_neg hω]
      exact fbar_nonneg hLM _ (fun β => by split_ifs <;> norm_num) _
  · -- (H2)
    intro g hgM f hf0 hfg
    have hg0 : g ≠ 0 := fun h => by rw [h] at hgM; exact NeZero.ne M (Nat.eq_zero_of_zero_dvd hgM)
    haveI : NeZero g := ⟨hg0⟩
    rw [sum_liftLaw_mul, hpush]
    set Fb : (Fin N → Fin K → ZMod L) → ℝ := fun ω => fbar hLM f (expoV ω)
    have hdep : DepOn (S P' Q K) (blocksOf P' Q g) Fb := by
      intro ω hω ω' hω' hag
      choose s hs1 hs2 using fun k => exists_shift hLM hgM (expo ω k - expo ω' k)
        (gcd_dvd_expo_sub hω hω' hag k)
      exact fbar_shift hLM hgM f hfg (expoV ω) (expoV ω') s (funext hs1) hs2
    have hdom := Enu_le_dom hκ hS (cdom P' Pc Q K r) (fun j h _ v _ => κ_le_cdom hQ16 j h v)
      (blocksOf P' Q g) N Fb (fun ω _ => fbar_nonneg hLM f hf0 _) hdep
    have hprod := prod_cdom_blocksOf (r := r) (Pc := Pc) (P := P') (K := K) hQ16 hGne hg0
    have hEU : EU (S P' Q K) N Fb = (∑ β, f β) / (M : ℝ) ^ K := by
      have h := EU_transfer (Q := Q) (K := K) hP' (dvd_refl L) (fbar hLM f)
      rw [ZMod.castHom_self] at h
      simp only [RingHom.id_apply] at h
      rw [show Fb = fun ω => fbar hLM f (fun k => expo ω k) from rfl, h, sum_fbar]
    have hEU0 : 0 ≤ EU (S P' Q K) N Fb := EU_nonneg _ _ (fun ω _ => fbar_nonneg hLM f hf0 _)
    have hθ0 : 0 ≤ theta Q g := Finset.prod_nonneg fun q hq => by
      have hq1 : (1 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).one_lt
      have h1 : (q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
      exact inv_nonneg.2 (by linarith)
    calc Enu (S P' Q K) (κ P' Pc Q K r) N Fb
        ≤ (∏ j ∈ (blocksOf P' Q g).filter (· < N), cdom P' Pc Q K r j) * EU (S P' Q K) N Fb := hdom
      _ ≤ (cdom P' Pc Q K r 0 * theta Q g) * EU (S P' Q K) N Fb := mul_le_mul_of_nonneg_right hprod hEU0
      _ ≤ (2 / ρ * theta Q g) * EU (S P' Q K) N Fb :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0 hθ0) hEU0
      _ = 2 / ρ * theta Q g * ((∑ β, f β) / (M : ℝ) ^ K) := by rw [hEU]

/-- **Theorem R's head law** on `[0, M)^K` (the form used by the Theorem R assembly). -/
theorem headLaw (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG) :
    ∃ (Q : ℕ) (ρ : ℝ) (K₀ : ℕ), 16 ≤ Q ∧ 0 < ρ ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ M n : ℕ, 1 ≤ M →
    ∃ ν : (Fin K → Fin M) → ℝ, (∀ β, 0 ≤ ν β) ∧ ∑ β, ν β = 1 ∧
      1 / 2 ≤ ∑ β, (if (∀ q : ℕ, q.Prime → q ≠ 2 → ordTwo q ∣ M →
          (∑ i, 2 ^ ((β i : ℕ) + 1)) % q ≠ n % q) then ν β else 0) ∧
      ∀ g : ℕ, g ∣ M → ∀ f : (Fin K → Fin M) → ℝ, (∀ β, 0 ≤ f β) →
        (∀ β β' : Fin K → Fin M, (∀ i, (β i : ℕ) % g = (β' i : ℕ) % g) → f β = f β') →
        ∑ β, ν β * f β ≤ 2 / ρ * theta Q g * ((∑ β, f β) / (M : ℝ) ^ K) := by
  obtain ⟨Q, ρ, K₀, hQ, hρ, h⟩ := headLawZ hBGK hBC hBSG
  refine ⟨Q, ρ, K₀, hQ, hρ, fun K hK hKe M n hM => ?_⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  exact h K hK hKe (M' + 1) n

end Main

end Erdos10.E0.Avoid
