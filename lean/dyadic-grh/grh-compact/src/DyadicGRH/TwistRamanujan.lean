import Mathlib

/-!
# The Ramanujan sum `c_q(1) = μ(q)`

`gaussSum_one_eq_moebius`: the Gauss sum of the trivial character mod `q` against the standard
additive character is `μ(q)`. Route: the `n`-th roots of unity sum to `[n = 1]`; they are the disjoint
union of the primitive `d`-th roots, `d ∣ n`; Möbius inversion gives `Σ_{primitive} ξ = μ(n)`; the
units `a` of `ZMod q` map bijectively onto the primitive `q`-th roots by `a ↦ e(a/q)`.
-/

namespace DyadicGRH

open Finset

lemma sum_nthRootsFinset_one (n : ℕ) (hn : 0 < n) :
    ∑ ξ ∈ Polynomial.nthRootsFinset n (1 : ℂ), ξ = if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hinj : Set.InjOn (fun k : ℕ => ζ ^ k) (range n : Set ℕ) := by
    intro i hi j hj hij
    exact hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have himg : (range n).image (fun k => ζ ^ k) = Polynomial.nthRootsFinset n (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.mem_nthRootsFinset hn]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, card_range]
  rw [← himg, Finset.sum_image hinj]
  split_ifs with h1
  · subst h1; simp
  · exact hζ.geom_sum_eq_zero (by omega)

lemma sum_divisors_primitiveRoots (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ∑ ξ ∈ primitiveRoots d ℂ, ξ = if n = 1 then 1 else 0 := by
  classical
  rw [← sum_nthRootsFinset_one n hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    Finset.sum_biUnion]
  intro i _ j _ hij
  exact IsPrimitiveRoot.disjoint hij

lemma sum_primitiveRoots_eq_moebius (n : ℕ) (hn : 0 < n) :
    ∑ ξ ∈ primitiveRoots n ℂ, ξ = (ArithmeticFunction.moebius n : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => ∑ ξ ∈ primitiveRoots n ℂ, ξ) (g := fun n => if n = 1 then (1 : ℂ) else 0)).1
    (fun n hn => sum_divisors_primitiveRoots n hn) n hn
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℂ) *
    (if b = 1 then (1 : ℂ) else 0))]
  rw [Finset.sum_eq_single n]
  · rw [Nat.div_self hn]; simp
  · intro d hd hdn
    have hd' := Nat.dvd_of_mem_divisors hd
    have : n / d ≠ 1 := by
      intro h1
      apply hdn
      have := Nat.div_mul_cancel hd'
      rw [h1, one_mul] at this
      exact this
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors_self n hn.ne') h

theorem gaussSum_one_eq_moebius (q : ℕ) [NeZero q] :
    gaussSum (1 : MulChar (ZMod q) ℂ) (ZMod.stdAddChar : AddChar (ZMod q) ℂ) =
      (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have hq : 0 < q := NeZero.pos q
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  set ζ : ℂ := ψ 1 with hζdef
  have hζe : ζ = Complex.exp (2 * Real.pi * Complex.I / q) := by
    have := ZMod.stdAddChar_coe (N := q) 1
    simp only [Int.cast_one, mul_one] at this
    rw [hζdef, hψ, this]
  have hζ : IsPrimitiveRoot ζ q := by rw [hζe]; exact Complex.isPrimitiveRoot_exp q hq.ne'
  have hpow : ∀ k : ℕ, ψ (k : ZMod q) = ζ ^ k := by
    intro k
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow]
  have hval : ∀ a : ZMod q, ψ a = ζ ^ a.val := by
    intro a
    rw [← hpow, ZMod.natCast_zmod_val]
  unfold gaussSum
  have hsplit : ∑ a : ZMod q, (1 : MulChar (ZMod q) ℂ) a * ψ a =
      ∑ a ∈ univ.filter (fun a : ZMod q => IsUnit a), ψ a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [MulChar.one_apply ha, one_mul]
    · rw [MulChar.map_nonunit _ ha, zero_mul]
  rw [hsplit, ← sum_primitiveRoots_eq_moebius q hq]
  apply Finset.sum_nbij (fun a => ψ a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨u, rfl⟩ := ha
    rw [mem_primitiveRoots hq, hval]
    exact hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  · intro a _ b _ hab
    exact ZMod.injective_stdAddChar hab
  · intro ξ hξ
    rw [Finset.mem_coe, mem_primitiveRoots hq] at hξ
    obtain ⟨k, hk, hkξ⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
    refine ⟨(k : ZMod q), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [ZMod.isUnit_iff_coprime]
      rw [← hkξ] at hξ
      exact (hζ.pow_iff_coprime hq k).1 hξ
    · simp only
      rw [hpow, hkξ]
  · intro a _; rfl

end DyadicGRH
