import E2.PPowerOddBase
import E2.PPowerTwo
import E2.PPowerJacobi

/-!
# Theorem 9.7 `thm:cong-ppower`: assembly

`base_odd` (odd order base `q`, two draws), `base_two` (base `2`, three draws) and
`cong_ppower_of` (CRT across bases, then positive distinct exponents).
-/

open Finset

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

/-! ## One base -/

/-- **Odd base `q`:** two draws avoid the targets `c_p` at all primes of order a power of `q`. -/
theorem base_odd (htd : TwoDraw) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (c : ℕ → ℕ) :
    ∃ x y : ℕ, ∀ p ∈ S, (2 : ZMod p) ^ x + 2 ^ y ≠ (c p : ZMod p) := by
  apply exists_two S (∏ p ∈ S, tt p)
    (Finset.prod_pos (fun p hp => tt_pos p (hS p hp).1 (hS p hp).2.1))
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, Finset.dvd_prod_of_mem _ hp⟩) c
  exact base_odd_sum htd q hq hq2 S hS c

/-- **Base `2`:** three draws avoid the targets at all primes of order a power of `2`. -/
theorem base_two (htd : TwoDraw) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = 2 ^ a) (c : ℕ → ℕ) :
    ∃ x y z : ℕ, ∀ p ∈ S, (2 : ZMod p) ^ x + 2 ^ y + 2 ^ z ≠ (c p : ZMod p) := by
  apply exists_three S (∏ p ∈ S, tt p)
    (Finset.prod_pos (fun p hp => tt_pos p (hS p hp).1 (hS p hp).2.1))
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, Finset.dvd_prod_of_mem _ hp⟩) c
  exact base_two_sum htd S hS c

/-! ## Decoupling and assembly -/

theorem pow_congr (p : ℕ) (x y : ℕ) (h : x ≡ y [MOD tt p]) : (2 : ZMod p) ^ x = (2 : ZMod p) ^ y := by
  rw [pow_mod_of_pow_eq_one _ _ x (two_pow_tt p), pow_mod_of_pow_eq_one _ _ y (two_pow_tt p), h]

/-- **Theorem 9.7 (prime-power orders), modulo the two-draw bound.** -/
theorem cong_ppower_of (htd : TwoDraw) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ IsPrimePow (tt p)) (r : ℕ → ℕ) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ ∀ p ∈ P, (2 : ZMod p) ^ a + 2 ^ b + 2 ^ c ≠ (r p : ZMod p) := by
  classical
  -- the base of each prime
  let base : ℕ → ℕ := fun p => (tt p).minFac
  have hbase : ∀ p ∈ P, (base p).Prime ∧ ∃ a, 1 ≤ a ∧ tt p = base p ^ a := by
    intro p hp
    obtain ⟨q, k, hqp, hk, hqk⟩ := (hP p hp).2.2
    have hq' : q.Prime := hqp.nat_prime
    have : base p = q := by simp only [base]; rw [← hqk]; exact Nat.Prime.pow_minFac hq' hk.ne'
    rw [this]; exact ⟨hq', k, hk, hqk.symm⟩
  let Q := P.image base
  let Sq : ℕ → Finset ℕ := fun q => P.filter (fun p => base p = q)
  -- per-base solutions
  have hodd : ∀ q, ∃ xy : ℕ × ℕ, q.Prime → q ≠ 2 →
      ∀ p ∈ Sq q, (2 : ZMod p) ^ xy.1 + 2 ^ xy.2 ≠ ((r p + p - 1 : ℕ) : ZMod p) := by
    intro q
    by_cases h : q.Prime ∧ q ≠ 2
    · obtain ⟨x, y, hxy⟩ := base_odd htd q h.1 h.2 (Sq q) (by
        intro p hp
        simp only [Sq, mem_filter] at hp
        obtain ⟨hpr, hp2, _⟩ := hP p hp.1
        obtain ⟨_, a, ha, hta⟩ := hbase p hp.1
        exact ⟨hpr, hp2, a, ha, hp.2 ▸ hta⟩) (fun p => r p + p - 1)
      exact ⟨(x, y), fun _ _ => hxy⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have htwo : ∃ xyz : ℕ × ℕ × ℕ, ∀ p ∈ Sq 2,
      (2 : ZMod p) ^ xyz.1 + 2 ^ xyz.2.1 + 2 ^ xyz.2.2 ≠ (r p : ZMod p) := by
    obtain ⟨x, y, z, h⟩ := base_two htd (Sq 2) (by
      intro p hp
      simp only [Sq, mem_filter] at hp
      obtain ⟨hpr, hp2, _⟩ := hP p hp.1
      obtain ⟨_, a, ha, hta⟩ := hbase p hp.1
      exact ⟨hpr, hp2, a, ha, hp.2 ▸ hta⟩) r
    exact ⟨(x, y, z), h⟩
  choose xy hxy using hodd
  obtain ⟨xyz, hxyz⟩ := htwo
  -- residues per base
  let ax : ℕ → ℕ := fun q => if q = 2 then xyz.1 else (xy q).1
  let ay : ℕ → ℕ := fun q => if q = 2 then xyz.2.1 else (xy q).2
  let az : ℕ → ℕ := fun q => if q = 2 then xyz.2.2 else 0
  let M : ℕ → ℕ := fun q => ∏ p ∈ Sq q, tt p
  have hM0 : ∀ q ∈ Q, M q ≠ 0 := by
    intro q _
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    simp only [Sq, mem_filter] at hp
    exact (tt_pos p (hP p hp.1).1 (hP p hp.1).2.1).ne'
  have hcop : Set.Pairwise (Q : Set ℕ) (Function.onFun Nat.Coprime M) := by
    intro q hq q' hq' hne
    simp only [Function.onFun, M]
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro p' hp'
    simp only [Sq, mem_filter] at hp hp'
    obtain ⟨hb, a, _, hta⟩ := hbase p hp.1
    obtain ⟨hb', a', _, hta'⟩ := hbase p' hp'.1
    rw [hta, hta', hp.2, hp'.2]
    rw [hp.2] at hb; rw [hp'.2] at hb'
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hb hb').mpr hne)
  obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset ax M Q hM0 hcop
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset ay M Q hM0 hcop
  obtain ⟨Z, hZ⟩ := Nat.chineseRemainderOfFinset az M Q hM0 hcop
  -- the common period
  let L : ℕ := ∏ q ∈ Q, M q
  have hL0 : 0 < L := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hM0)
  have htL : ∀ p ∈ P, tt p ∣ M (base p) ∧ M (base p) ∣ L := by
    intro p hp
    exact ⟨Finset.dvd_prod_of_mem _ (by simp [Sq, hp]),
      Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem base hp)⟩
  -- shifted exponents
  refine ⟨X + L, Y + L * (X + L + 1), Z + L * (Y + L * (X + L + 1) + 1), by omega, ?_, ?_, ?_⟩
  · have : X + L + 1 ≤ L * (X + L + 1) := Nat.le_mul_of_pos_left _ hL0
    omega
  · have : Y + L * (X + L + 1) + 1 ≤ L * (Y + L * (X + L + 1) + 1) := Nat.le_mul_of_pos_left _ hL0
    omega
  intro p hp
  obtain ⟨h1, h2⟩ := htL p hp
  have hbQ : base p ∈ Q := Finset.mem_image_of_mem base hp
  have hpS : p ∈ Sq (base p) := by simp [Sq, hp]
  have eX : (2 : ZMod p) ^ (X + L) = 2 ^ ax (base p) := by
    apply pow_congr
    have := (hX (base p) hbQ).of_dvd h1
    have hL : L ≡ 0 [MOD tt p] := Nat.modEq_zero_iff_dvd.mpr (h1.trans h2)
    calc X + L ≡ ax (base p) + 0 [MOD tt p] := Nat.ModEq.add this hL
      _ = ax (base p) := by ring
  have eY : (2 : ZMod p) ^ (Y + L * (X + L + 1)) = 2 ^ ay (base p) := by
    apply pow_congr
    have := (hY (base p) hbQ).of_dvd h1
    have hL : L * (X + L + 1) ≡ 0 [MOD tt p] :=
      Nat.modEq_zero_iff_dvd.mpr ((h1.trans h2).mul_right _)
    calc Y + L * (X + L + 1) ≡ ay (base p) + 0 [MOD tt p] := Nat.ModEq.add this hL
      _ = ay (base p) := by ring
  have eZ : (2 : ZMod p) ^ (Z + L * (Y + L * (X + L + 1) + 1)) = 2 ^ az (base p) := by
    apply pow_congr
    have := (hZ (base p) hbQ).of_dvd h1
    have hL : L * (Y + L * (X + L + 1) + 1) ≡ 0 [MOD tt p] :=
      Nat.modEq_zero_iff_dvd.mpr ((h1.trans h2).mul_right _)
    calc Z + L * (Y + L * (X + L + 1) + 1) ≡ az (base p) + 0 [MOD tt p] := Nat.ModEq.add this hL
      _ = az (base p) := by ring
  rw [eX, eY, eZ]
  by_cases hb2 : base p = 2
  · simp only [ax, ay, az, hb2, if_true]
    exact hxyz p (hb2 ▸ hpS)
  · simp only [ax, ay, az, hb2, if_false, pow_zero]
    have h := hxy (base p) (hbase p hp).1 hb2 p hpS
    have hp1 : 1 ≤ p := (hP p hp).1.one_lt.le
    intro heq
    apply h
    have : ((r p + p - 1 : ℕ) : ZMod p) = (r p : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; push_cast; ring
    rw [this, ← heq]; ring

/-- **Theorem 9.7 modulo the Stepanov regime** of the two-draw bound (`t > 64`, `p > t^{4/3}`). -/
theorem cong_ppower_of_stepanov (h : TwoDrawStepanov) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ IsPrimePow (tt p)) (r : ℕ → ℕ) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ ∀ p ∈ P, 2 ^ a + 2 ^ b + 2 ^ c ≠ (r p : ZMod p) :=
  cong_ppower_of (twoDraw_of_stepanov h) P hP r

end Erdos10.E2.PPower
