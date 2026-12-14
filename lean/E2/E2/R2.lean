import Mathlib

/-!
# Paper v22, Proposition 10.9 `prop:barriers-r2data`, first piece: `8 ≤ d ≤ 24`

For an odd prime `q` with `d = ord_q(2)` and `G = ⟨2⟩ = {2^i mod q : i < d}`,
`r₂(c) = #{(x, y) ∈ G² : x + y = c}` and `R₂(q) = max_{c ≠ 0} r₂(c)`. As `i ↦ 2^i mod q` is a
bijection `[0, d) → G`, `r₂(c) = #{(i, j) ∈ [0, d)² : 2^i + 2^j ≡ c (mod q)}` (`r2` below).
`r2data_le_24`: for every prime `q` with `ord_q(2) = d` and `8 ≤ d ≤ 24` (the primitive prime
factors of `Φ_d(2)`, 19 primes, read off the complete factorizations of `2^d − 1`), `R₂(q) ≤ 17` if
`q ≥ d²` and `R₂(q) ≤ 11` if `q ≥ d⁴`. Kernel proofs. The range `25 ≤ d ≤ 400` is not done.
-/
namespace Erdos10.E2.R2

/-- The pair sums `2^i + 2^j mod q`, `i, j < d`. -/
def sums (q d : ℕ) : List ℕ :=
  (List.range d).flatMap fun i => (List.range d).map fun j => (2 ^ i + 2 ^ j) % q

/-- `r₂(c)` in exponent form. -/
def r2 (q d c : ℕ) : ℕ := (sums q d).count c

/-- `r₂(c) ≤ B` for every `c ≠ 0`, checked on the pair sums only. -/
def boundOK (q d B : ℕ) : Bool := (sums q d).all fun c => c == 0 || decide (r2 q d c ≤ B)

theorem bound_of_ok (q d B : ℕ) (h : boundOK q d B = true) (c : ℕ) (hc : c ≠ 0) : r2 q d c ≤ B := by
  by_cases hmem : c ∈ sums q d
  · have := List.all_eq_true.mp h c hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with h0 | h1
    · exact absurd h0 hc
    · exact h1
  · unfold r2; rw [List.count_eq_zero_of_not_mem hmem]; exact Nat.zero_le _

theorem mem_of_dvd_prod (q : ℕ) (hq : q.Prime) : ∀ L : List ℕ, (∀ f ∈ L, f.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by simp at h; exact absurd h hq.ne_one
  | f :: L, hL, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hL f (by simp))).mp h1))
    · exact List.mem_cons_of_mem _ (mem_of_dvd_prod q hq L (fun g hg => hL g (List.mem_cons_of_mem _ hg)) h1)

theorem dvd_of_order (q d : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = d) : q ∣ 2 ^ d - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := hord ▸ pow_orderOf_eq_one 2
  have : (((2 ^ d - 1 : ℕ)) : ZMod q) = 0 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [h1, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

theorem order_le (q d d' : ℕ) (hd' : 0 < d') (hord : orderOf (2 : ZMod q) = d)
    (h : (2 : ZMod q) ^ d' = 1) : d ≤ d' := by
  rw [← hord]; exact Nat.le_of_dvd hd' (orderOf_dvd_of_pow_eq_one h)

theorem prim_8 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 8) : q ∈ ([17] : List ℕ) := by
  have hdvd := dvd_of_order q 8 hq hord
  rw [show 2 ^ 8 - 1 = ([3, 5, 17] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exfalso; have := order_le 3 8 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 8 4 (by norm_num) hord (by decide); omega
  · simp

theorem bound_8 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 8) :
    (8^2 ≤ q → ∀ c, c ≠ 0 → r2 q 8 c ≤ 17) ∧ (8^4 ≤ q → ∀ c, c ≠ 0 → r2 q 8 c ≤ 11) := by
  have h := prim_8 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_9 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 9) : q ∈ ([73] : List ℕ) := by
  have hdvd := dvd_of_order q 9 hq hord
  rw [show 2 ^ 9 - 1 = ([7, 73] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exfalso; have := order_le 7 9 3 (by norm_num) hord (by decide); omega
  · simp

theorem bound_9 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 9) :
    (9^2 ≤ q → ∀ c, c ≠ 0 → r2 q 9 c ≤ 17) ∧ (9^4 ≤ q → ∀ c, c ≠ 0 → r2 q 9 c ≤ 11) := by
  have h := prim_9 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_10 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 10) : q ∈ ([11] : List ℕ) := by
  have hdvd := dvd_of_order q 10 hq hord
  rw [show 2 ^ 10 - 1 = ([3, 11, 31] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exfalso; have := order_le 3 10 2 (by norm_num) hord (by decide); omega
  · simp
  · exfalso; have := order_le 31 10 5 (by norm_num) hord (by decide); omega

theorem bound_10 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 10) :
    (10^2 ≤ q → ∀ c, c ≠ 0 → r2 q 10 c ≤ 17) ∧ (10^4 ≤ q → ∀ c, c ≠ 0 → r2 q 10 c ≤ 11) := by
  have h := prim_10 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_11 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 11) : q ∈ ([23, 89] : List ℕ) := by
  have hdvd := dvd_of_order q 11 hq hord
  rw [show 2 ^ 11 - 1 = ([23, 89] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp
  · simp

theorem bound_11 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 11) :
    (11^2 ≤ q → ∀ c, c ≠ 0 → r2 q 11 c ≤ 17) ∧ (11^4 ≤ q → ∀ c, c ≠ 0 → r2 q 11 c ≤ 11) := by
  have h := prim_11 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_12 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 12) : q ∈ ([13] : List ℕ) := by
  have hdvd := dvd_of_order q 12 hq hord
  rw [show 2 ^ 12 - 1 = ([3, 3, 5, 7, 13] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 12 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 3 12 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 12 4 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 7 12 3 (by norm_num) hord (by decide); omega
  · simp

theorem bound_12 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 12) :
    (12^2 ≤ q → ∀ c, c ≠ 0 → r2 q 12 c ≤ 17) ∧ (12^4 ≤ q → ∀ c, c ≠ 0 → r2 q 12 c ≤ 11) := by
  have h := prim_12 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_13 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 13) : q ∈ ([8191] : List ℕ) := by
  have hdvd := dvd_of_order q 13 hq hord
  rw [show 2 ^ 13 - 1 = ([8191] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl
  · simp

theorem bound_13 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 13) :
    (13^2 ≤ q → ∀ c, c ≠ 0 → r2 q 13 c ≤ 17) ∧ (13^4 ≤ q → ∀ c, c ≠ 0 → r2 q 13 c ≤ 11) := by
  have h := prim_13 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun _ => bound_of_ok 8191 13 17 (by decide +kernel)), (fun h => absurd h (by norm_num))⟩

theorem prim_14 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 14) : q ∈ ([43] : List ℕ) := by
  have hdvd := dvd_of_order q 14 hq hord
  rw [show 2 ^ 14 - 1 = ([3, 43, 127] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exfalso; have := order_le 3 14 2 (by norm_num) hord (by decide); omega
  · simp
  · exfalso; have := order_le 127 14 7 (by norm_num) hord (by decide); omega

theorem bound_14 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 14) :
    (14^2 ≤ q → ∀ c, c ≠ 0 → r2 q 14 c ≤ 17) ∧ (14^4 ≤ q → ∀ c, c ≠ 0 → r2 q 14 c ≤ 11) := by
  have h := prim_14 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_15 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 15) : q ∈ ([151] : List ℕ) := by
  have hdvd := dvd_of_order q 15 hq hord
  rw [show 2 ^ 15 - 1 = ([7, 31, 151] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exfalso; have := order_le 7 15 3 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 31 15 5 (by norm_num) hord (by decide); omega
  · simp

theorem bound_15 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 15) :
    (15^2 ≤ q → ∀ c, c ≠ 0 → r2 q 15 c ≤ 17) ∧ (15^4 ≤ q → ∀ c, c ≠ 0 → r2 q 15 c ≤ 11) := by
  have h := prim_15 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_16 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 16) : q ∈ ([257] : List ℕ) := by
  have hdvd := dvd_of_order q 16 hq hord
  rw [show 2 ^ 16 - 1 = ([3, 5, 17, 257] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 16 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 16 4 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 17 16 8 (by norm_num) hord (by decide); omega
  · simp

theorem bound_16 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 16) :
    (16^2 ≤ q → ∀ c, c ≠ 0 → r2 q 16 c ≤ 17) ∧ (16^4 ≤ q → ∀ c, c ≠ 0 → r2 q 16 c ≤ 11) := by
  have h := prim_16 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun _ => bound_of_ok 257 16 17 (by decide +kernel)), (fun h => absurd h (by norm_num))⟩

theorem prim_17 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 17) : q ∈ ([131071] : List ℕ) := by
  have hdvd := dvd_of_order q 17 hq hord
  rw [show 2 ^ 17 - 1 = ([131071] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl
  · simp

theorem bound_17 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 17) :
    (17^2 ≤ q → ∀ c, c ≠ 0 → r2 q 17 c ≤ 17) ∧ (17^4 ≤ q → ∀ c, c ≠ 0 → r2 q 17 c ≤ 11) := by
  have h := prim_17 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun _ => bound_of_ok 131071 17 17 (by decide +kernel)), (fun _ => bound_of_ok 131071 17 11 (by decide +kernel))⟩

theorem prim_18 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 18) : q ∈ ([19] : List ℕ) := by
  have hdvd := dvd_of_order q 18 hq hord
  rw [show 2 ^ 18 - 1 = ([3, 3, 3, 7, 19, 73] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 18 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 3 18 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 3 18 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 7 18 3 (by norm_num) hord (by decide); omega
  · simp
  · exfalso; have := order_le 73 18 9 (by norm_num) hord (by decide); omega

theorem bound_18 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 18) :
    (18^2 ≤ q → ∀ c, c ≠ 0 → r2 q 18 c ≤ 17) ∧ (18^4 ≤ q → ∀ c, c ≠ 0 → r2 q 18 c ≤ 11) := by
  have h := prim_18 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_19 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 19) : q ∈ ([524287] : List ℕ) := by
  have hdvd := dvd_of_order q 19 hq hord
  rw [show 2 ^ 19 - 1 = ([524287] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl
  · simp

theorem bound_19 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 19) :
    (19^2 ≤ q → ∀ c, c ≠ 0 → r2 q 19 c ≤ 17) ∧ (19^4 ≤ q → ∀ c, c ≠ 0 → r2 q 19 c ≤ 11) := by
  have h := prim_19 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun _ => bound_of_ok 524287 19 17 (by decide +kernel)), (fun _ => bound_of_ok 524287 19 11 (by decide +kernel))⟩

theorem prim_20 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 20) : q ∈ ([41] : List ℕ) := by
  have hdvd := dvd_of_order q 20 hq hord
  rw [show 2 ^ 20 - 1 = ([3, 5, 5, 11, 31, 41] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 20 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 20 4 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 20 4 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 11 20 10 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 31 20 5 (by norm_num) hord (by decide); omega
  · simp

theorem bound_20 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 20) :
    (20^2 ≤ q → ∀ c, c ≠ 0 → r2 q 20 c ≤ 17) ∧ (20^4 ≤ q → ∀ c, c ≠ 0 → r2 q 20 c ≤ 11) := by
  have h := prim_20 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_21 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 21) : q ∈ ([337] : List ℕ) := by
  have hdvd := dvd_of_order q 21 hq hord
  rw [show 2 ^ 21 - 1 = ([7, 7, 127, 337] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exfalso; have := order_le 7 21 3 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 7 21 3 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 127 21 7 (by norm_num) hord (by decide); omega
  · simp

theorem bound_21 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 21) :
    (21^2 ≤ q → ∀ c, c ≠ 0 → r2 q 21 c ≤ 17) ∧ (21^4 ≤ q → ∀ c, c ≠ 0 → r2 q 21 c ≤ 11) := by
  have h := prim_21 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

theorem prim_22 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 22) : q ∈ ([683] : List ℕ) := by
  have hdvd := dvd_of_order q 22 hq hord
  rw [show 2 ^ 22 - 1 = ([3, 23, 89, 683] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 22 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 23 22 11 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 89 22 11 (by norm_num) hord (by decide); omega
  · simp

theorem bound_22 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 22) :
    (22^2 ≤ q → ∀ c, c ≠ 0 → r2 q 22 c ≤ 17) ∧ (22^4 ≤ q → ∀ c, c ≠ 0 → r2 q 22 c ≤ 11) := by
  have h := prim_22 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun _ => bound_of_ok 683 22 17 (by decide +kernel)), (fun h => absurd h (by norm_num))⟩

theorem prim_23 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 23) : q ∈ ([47, 178481] : List ℕ) := by
  have hdvd := dvd_of_order q 23 hq hord
  rw [show 2 ^ 23 - 1 = ([47, 178481] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp
  · simp

theorem bound_23 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 23) :
    (23^2 ≤ q → ∀ c, c ≠ 0 → r2 q 23 c ≤ 17) ∧ (23^4 ≤ q → ∀ c, c ≠ 0 → r2 q 23 c ≤ 11) := by
  have h := prim_23 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩
  · exact ⟨(fun _ => bound_of_ok 178481 23 17 (by decide +kernel)), (fun h => absurd h (by norm_num))⟩

theorem prim_24 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 24) : q ∈ ([241] : List ℕ) := by
  have hdvd := dvd_of_order q 24 hq hord
  rw [show 2 ^ 24 - 1 = ([3, 3, 5, 7, 13, 17, 241] : List ℕ).prod by norm_num] at hdvd
  have hmem := mem_of_dvd_prod q hq _ (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hdvd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; have := order_le 3 24 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 3 24 2 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 5 24 4 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 7 24 3 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 13 24 12 (by norm_num) hord (by decide); omega
  · exfalso; have := order_le 17 24 8 (by norm_num) hord (by decide); omega
  · simp

theorem bound_24 (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = 24) :
    (24^2 ≤ q → ∀ c, c ≠ 0 → r2 q 24 c ≤ 17) ∧ (24^4 ≤ q → ∀ c, c ≠ 0 → r2 q 24 c ≤ 11) := by
  have h := prim_24 q hq hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  · exact ⟨(fun h => absurd h (by norm_num)), (fun h => absurd h (by norm_num))⟩

/-- **Proposition 10.9, `8 ≤ d ≤ 24`.** -/
theorem r2data_le_24 (d : ℕ) (hd1 : 8 ≤ d) (hd2 : d ≤ 24) (q : ℕ) (hq : q.Prime)
    (hord : orderOf (2 : ZMod q) = d) :
    (d ^ 2 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 17) ∧ (d ^ 4 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 11) := by
  interval_cases d
  · exact bound_8 q hq hord
  · exact bound_9 q hq hord
  · exact bound_10 q hq hord
  · exact bound_11 q hq hord
  · exact bound_12 q hq hord
  · exact bound_13 q hq hord
  · exact bound_14 q hq hord
  · exact bound_15 q hq hord
  · exact bound_16 q hq hord
  · exact bound_17 q hq hord
  · exact bound_18 q hq hord
  · exact bound_19 q hq hord
  · exact bound_20 q hq hord
  · exact bound_21 q hq hord
  · exact bound_22 q hq hord
  · exact bound_23 q hq hord
  · exact bound_24 q hq hord

end Erdos10.E2.R2
