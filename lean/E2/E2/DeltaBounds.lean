import E6.Cantelli

/-!
# Paper v22/v23, Proposition 8.20 `prop:fixed-delta`: numerical lower bounds on `Δ_2`, `Δ_3`

Against E6's definitions (vendored verbatim in `vendor/E6/`): `DeltaK K = Σ' e, deltaTerm K e`,
`deltaTerm K e = c_e Σ_{m < e, (m,e) = 1} ‖φ_e(m)‖^{2K}` for odd squarefree `e > 1`.

Exact evaluation of a term. For a finite set `S` of odd primes, `e = Π S`, and any period `T > 0` of
`2` modulo `e`, Parseval and the Ramanujan factorization (`inner_avg`, `ramanujan_factor`) give
`Σ_{(m,e)=1} ‖φ_e(m)‖^{2K} = T^{-2K} Σ_{D ⊆ S} (−1)^{|S∖D|} (Π D) N_D`, where
`N_D = #{(a, a') ∈ (Fin T)^K × (Fin T)^K : Σ 2^{a_i} ≡ Σ 2^{a'_i} (mod Π D)} = Σ_x H_D(x)²` and
`H_D(x) = #{a : Σ 2^{a_i} ≡ x (mod Π D)}` (`deltaTerm_eq_val`). `H_D` is computed by iterated
convolution on arrays (`hist`, proved correct in `hist_spec`). The final inequalities sum a few
hundred exact rational terms; that evaluation is a `native_decide` (documented in THEOREMS.md).
-/

open Finset
open scoped Classical

namespace Erdos10.E2.DeltaBounds

open Erdos10.Variance

/-! ## Counting exponent tuples -/

/-- `Σ_i 2^{a_i}` as a natural number. -/
def sv {K T : ℕ} (a : Fin K → Fin T) : ℕ := ∑ i, 2 ^ (a i : ℕ)

theorem shift_eq_cast (n : ℕ) {K T : ℕ} (a : Fin K → Fin T) : shift n a = ((sv a : ℕ) : ZMod n) := by
  unfold shift sv; push_cast; rfl

/-- `#{a ∈ (Fin T)^K : Σ 2^{a_i} ≡ x (mod d)}`. -/
noncomputable def cnt (d T K x : ℕ) : ℕ := (univ.filter fun a : Fin K → Fin T => sv a % d = x).card

theorem sv_cons {K T : ℕ} (j : Fin T) (a : Fin K → Fin T) : sv (Fin.cons j a : Fin (K + 1) → Fin T) =
    2 ^ (j : ℕ) + sv a := by
  unfold sv; rw [Fin.sum_univ_succ]; simp

theorem cnt_zero (d T x : ℕ) : cnt d T 0 x = if 0 % d = x then 1 else 0 := by
  unfold cnt
  rw [Finset.univ_unique, Finset.filter_singleton]
  have : sv (default : Fin 0 → Fin T) = 0 := by simp [sv]
  rw [this]
  split_ifs <;> simp

theorem mod_shift (d u s x : ℕ) (hd : 0 < d) (hx : x < d) :
    (u + s) % d = x ↔ s % d = (x + d - u % d) % d := by
  have : NeZero d := ⟨hd.ne'⟩
  have hu : u % d < d := Nat.mod_lt _ hd
  have e1 : (u + s) % d = x ↔ ((u + s : ℕ) : ZMod d) = (x : ZMod d) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
  have e2 : s % d = (x + d - u % d) % d ↔ ((s : ℕ) : ZMod d) = ((x + d - u % d : ℕ) : ZMod d) := by
    rw [ZMod.natCast_eq_natCast_iff']
  rw [e1, e2, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]
  constructor <;> intro h <;> linear_combination h

theorem cnt_succ (d T K x : ℕ) (hd : 0 < d) (hx : x < d) :
    cnt d T (K + 1) x = ∑ j ∈ range T, cnt d T K ((x + d - 2 ^ j % d) % d) := by
  unfold cnt
  rw [← Fin.sum_univ_eq_sum_range (fun j => (univ.filter fun a : Fin K → Fin T =>
    sv a % d = (x + d - 2 ^ j % d) % d).card)]
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun a _ => (⟨a 0, Fin.tail a⟩ : Σ _ : Fin T, Fin K → Fin T))
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    have hc : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    rw [hc, sv_cons] at ha
    exact (mod_shift d _ _ x hd hx).mp ha
  · intro a _ b _ h
    simp only [Sigma.mk.injEq] at h
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h.1, eq_of_heq h.2]
  · intro ⟨j, a⟩ h
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at h
    refine ⟨Fin.cons j a, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, sv_cons]
    exact (mod_shift d _ _ x hd hx).mpr h

/-! ## The Ramanujan expansion of the coprime sum -/

section Expansion

variable (S : Finset ℕ) [hS : Fact (∀ q ∈ S, q.Prime)]

theorem cast_shift_zero_iff (q : ℕ) (hq : q ∈ S) {K T : ℕ} (a a' : Fin K → Fin T) :
    ZMod.castHom (dvd_prod_of_mem S hq) (ZMod q) (shift (∏ q ∈ S, q) a - shift (∏ q ∈ S, q) a') = 0 ↔
      sv a ≡ sv a' [MOD q] := by
  rw [map_sub, shift_eq_cast, shift_eq_cast, map_natCast, map_natCast, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff]

/-- `Σ_{(m,e)=1} ‖φ_e(m)‖^{2K} = T^{-2K} Σ_{a,a'} Π_{q ∈ S} (q·[q ∣ s(a) − s(a')] − 1)`. -/
theorem coprime_sum_eq (K T : ℕ) (hT : 0 < T) (h2 : (2 : ZMod (∏ q ∈ S, q)) ^ T = 1) :
    (∑ m ∈ (range (∏ q ∈ S, q)).filter (fun m => Nat.Coprime m (∏ q ∈ S, q)),
        ‖phi (∏ q ∈ S, q) (m : ZMod (∏ q ∈ S, q))‖ ^ (2 * K) : ℝ) =
      (((T : ℝ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
        ∏ q ∈ S, ((if sv a ≡ sv a' [MOD q] then (q : ℝ) else 0) - 1) := by
  apply Complex.ofReal_injective
  have hsum : ((∑ m ∈ (range (∏ q ∈ S, q)).filter (fun m => Nat.Coprime m (∏ q ∈ S, q)),
        ‖phi (∏ q ∈ S, q) (m : ZMod (∏ q ∈ S, q))‖ ^ (2 * K) : ℝ) : ℂ) =
      sumUnits (∏ q ∈ S, q) (fun ξ => ((‖phi (∏ q ∈ S, q) ξ‖ ^ (2 * K) : ℝ) : ℂ)) := by
    unfold sumUnits; rw [Complex.ofReal_sum]
  rw [hsum, sumUnits_eq]
  simp_rw [← inner_avg K T hT h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hrhs : ((((T : ℝ) ^ K)⁻¹ ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
        ∏ q ∈ S, ((if sv a ≡ sv a' [MOD q] then (q : ℝ) else 0) - 1) : ℝ) : ℂ) =
      (((T : ℂ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
        ∏ q ∈ S, ((if sv a ≡ sv a' [MOD q] then (q : ℂ) else 0) - 1) := by
    push_cast
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.prod_congr rfl; intro q _
    split_ifs <;> simp
  rw [hrhs]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  rw [ramanujan_factor S, ← Finset.prod_attach S
    (fun q => (if sv a ≡ sv a' [MOD q] then (q : ℂ) else 0) - 1)]
  apply Finset.prod_congr rfl
  intro q _
  simp only [cast_shift_zero_iff S q.1 q.2 a a']

theorem modEq_prod_iff (t : Finset ℕ) (ht : t ⊆ S) (x y : ℕ) :
    (∀ q ∈ t, x ≡ y [MOD q]) ↔ x ≡ y [MOD ∏ q ∈ t, q] := by
  simp only [Nat.modEq_iff_dvd]
  constructor
  · intro h
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro q hq q' hq' hne
      have hp := hS.out q (ht hq)
      have hp' := hS.out q' (ht hq')
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hp').mpr hne)
    · exact h
  · intro h q hq
    exact dvd_trans (by exact_mod_cast Finset.dvd_prod_of_mem _ hq) h

theorem prod_expand {K T : ℕ} (a a' : Fin K → Fin T) :
    ∏ q ∈ S, ((if sv a ≡ sv a' [MOD q] then (q : ℝ) else 0) - 1) =
      ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S \ t).card *
        (if sv a ≡ sv a' [MOD ∏ q ∈ t, q] then ((∏ q ∈ t, q : ℕ) : ℝ) else 0) := by
  have : (fun q => (if sv a ≡ sv a' [MOD q] then (q : ℝ) else 0) - 1) =
      (fun q => (if sv a ≡ sv a' [MOD q] then (q : ℝ) else 0) + (-1)) := by funext q; ring
  rw [this, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_powerset] at ht
  rw [Finset.prod_const, Finset.prod_ite_zero, mul_comm]
  congr 1
  by_cases h : ∀ q ∈ t, sv a ≡ sv a' [MOD q]
  · rw [if_pos h, if_pos ((modEq_prod_iff S t ht _ _).mp h)]; push_cast; rfl
  · rw [if_neg h, if_neg (fun h' => h ((modEq_prod_iff S t ht _ _).mpr h'))]

end Expansion

theorem pair_sum (d T K : ℕ) (hd : 0 < d) (c : ℝ) :
    ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T, (if sv a ≡ sv a' [MOD d] then c else 0) =
      c * ∑ x ∈ range d, (cnt d T K x : ℝ) ^ 2 := by
  have h1 : ∀ a : Fin K → Fin T, ∑ a' : Fin K → Fin T, (if sv a ≡ sv a' [MOD d] then c else 0) =
      c * cnt d T K (sv a % d) := by
    intro a
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold cnt
    congr 1
    ext a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Fin K → Fin T => sv a % d) (t := range d)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hd))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])]
  rw [Finset.sum_const, nsmul_eq_mul, sq]
  rfl

/-! ## Computable histograms -/

/-- Iterated convolution: `(hist d T k)[x] = #{a ∈ (Fin T)^k : Σ 2^{a_i} ≡ x (mod d)}`. -/
def histStep (d T : ℕ) (h : Array ℕ) : Array ℕ :=
  Array.ofFn (n := d) fun x => ∑ j ∈ range T, h[(x.val + d - 2 ^ j % d) % d]!

def hist (d T : ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn (n := d) fun x => if 0 % d = x.val then 1 else 0
  | k + 1 => histStep d T (hist d T k)

theorem hist_size (d T k : ℕ) : (hist d T k).size = d := by
  cases k <;> simp [hist, histStep]

theorem hist_spec (d T : ℕ) (hd : 0 < d) : ∀ k x, x < d → (hist d T k)[x]! = cnt d T k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [getElem!_pos (hist d T 0) x (by rw [hist_size]; exact hx)]
    simp only [hist, Array.getElem_ofFn]
    rw [cnt_zero]
  | succ k ih =>
    intro x hx
    rw [getElem!_pos (hist d T (k + 1)) x (by rw [hist_size]; exact hx)]
    simp only [hist, histStep, Array.getElem_ofFn]
    rw [cnt_succ d T k x hd hx]
    apply Finset.sum_congr rfl
    intro j _
    exact ih _ (Nat.mod_lt _ hd)

/-- `Σ_{x < d} h[x]²`. -/
def sqSum (d : ℕ) (h : Array ℕ) : ℕ := ∑ x ∈ range d, h[x]! ^ 2

/-- `N = Σ_x H(x)²`. -/
def NN (d T K : ℕ) : ℕ := sqSum d (hist d T K)

/-- The exact value of `deltaTerm K (Π S)` computed with the period `T`. -/
def valQ (K : ℕ) (S : Finset ℕ) (T : ℕ) : ℚ :=
  (∏ q ∈ S, (((q : ℚ) - 1)⁻¹) ^ 2) * (((T : ℚ) ^ K)⁻¹) ^ 2 *
    ∑ t ∈ S.powerset, (-1 : ℚ) ^ (S \ t).card * ((∏ q ∈ t, q : ℕ) : ℚ) * (NN (∏ q ∈ t, q) T K : ℚ)

theorem odd_prod (S : Finset ℕ) (h : ∀ q ∈ S, Odd q) : Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (h a (Finset.mem_insert_self a s)) (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

/-- **Exact evaluation of a term of `Δ_K`.** -/
theorem deltaTerm_eq_val (S : Finset ℕ) [hS : Fact (∀ q ∈ S, q.Prime)] (hodd : ∀ q ∈ S, q ≠ 2)
    (hne : S.Nonempty) (K T : ℕ) (hT : 0 < T) (h2 : (2 : ZMod (∏ q ∈ S, q)) ^ T = 1) :
    deltaTerm K (∏ q ∈ S, q) = (valQ K S T : ℝ) := by
  have hodd' : Odd (∏ q ∈ S, q) := odd_prod S (fun q hq =>
    (hS.out q hq).odd_of_ne_two (hodd q hq))
  have hsq : Squarefree (∏ q ∈ S, q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (hS.out q hq).squarefree)
    intro q hq q' hq' hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS.out q hq) (hS.out q' hq')).2 hne)
  have hgt : 1 < ∏ q ∈ S, q := by
    obtain ⟨q, hq⟩ := hne
    have h1 : q ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hq
    have h2' := (hS.out q hq).two_le
    have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (hS.out q hq).pos)
    have := Nat.le_of_dvd hpos h1
    omega
  unfold deltaTerm
  rw [if_pos ⟨hodd', hsq, hgt⟩, coprime_sum_eq S K T hT h2]
  have hcc : cc (∏ q ∈ S, q) = ∏ q ∈ S, (((q : ℝ) - 1)⁻¹) ^ 2 := by
    unfold cc; rw [Nat.primeFactors_prod (fun p hp => hS.out p hp)]
  rw [hcc]
  simp_rw [prod_expand S]
  have hdpos : ∀ t ∈ S.powerset, 0 < ∏ q ∈ t, q := fun t ht =>
    Finset.prod_pos (fun q hq => (hS.out q (Finset.mem_powerset.mp ht hq)).pos)
  have hswap : ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T, ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S \ t).card *
        (if sv a ≡ sv a' [MOD ∏ q ∈ t, q] then ((∏ q ∈ t, q : ℕ) : ℝ) else 0) =
      ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S \ t).card * (((∏ q ∈ t, q : ℕ) : ℝ) *
        ((NN (∏ q ∈ t, q) T K : ℕ) : ℝ)) := by
    have hc : ∀ a : Fin K → Fin T, ∑ a' : Fin K → Fin T, ∑ t ∈ S.powerset, (-1 : ℝ) ^ (S \ t).card *
        (if sv a ≡ sv a' [MOD ∏ q ∈ t, q] then ((∏ q ∈ t, q : ℕ) : ℝ) else 0) =
        ∑ t ∈ S.powerset, ∑ a' : Fin K → Fin T, (-1 : ℝ) ^ (S \ t).card *
        (if sv a ≡ sv a' [MOD ∏ q ∈ t, q] then ((∏ q ∈ t, q : ℕ) : ℝ) else 0) := fun a => Finset.sum_comm
    simp_rw [hc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [pair_sum _ T K (hdpos t ht)]
    congr 1
    unfold NN sqSum
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    rw [hist_spec _ T (hdpos t ht) K x (Finset.mem_range.mp hx)]
  rw [hswap]
  unfold valQ
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

end Erdos10.E2.DeltaBounds
