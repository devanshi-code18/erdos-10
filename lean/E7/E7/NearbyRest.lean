import E7.NearbyPiece

/-!
# E7 / Theorem `thm:cong-nearby` (9.11): statement and the deterministic reduction

* `SumPows j m`: `m` is a sum of at most `j` powers of two (`2^e`, `e ≥ 0`).
* `NearbyPrimes K`: the exact statement of Theorem 9.11.
* `nearby_reduction`: for a shift set `𝒮` (each `s ∈ 𝒮` a sum of `≤ d` powers, a multiple of `2^e ≥ √H`) and a
  fixed offset `t` (a sum of `≤ j₀` powers) with `t + s ≤ H`, if `R(n) = #{s ∈ 𝒮 : n − t − s prime}` has
  `Σ_{n∈I} R(n) ≥ A` and `Σ_{n∈I} R(n)² ≤ B` over a set `I` of targets, then at least `A²/(4B)` targets
  `n ∈ I` carry a set of `≥ A/(2|I|)` primes `p ∈ [n − H, n]`, pairwise `≥ √H` apart, with `n − p` a sum of
  at most `j₀ + d` powers of two. With `t = u + s₀` (`s₀` from Theorem 9.4, `j₀ = K + 1`), `|𝒮| ≍ (log H)^d`,
  `A ≍ X|𝒮|/log X` (PNT in a fixed progression) and `B ≪ X|𝒮|/log X · (1 + |𝒮|/log X)` (Selberg's sieve for
  prime pairs and the `W`-average), this is Theorem 9.11.
-/

open Finset

namespace E7.Nearby

/-- `m` is a sum of at most `j` powers of two -/
def SumPows (j m : ℕ) : Prop := ∃ l : List ℕ, l.length ≤ j ∧ (l.map (2 ^ ·)).sum = m

lemma SumPows.add {j j' m m' : ℕ} (h : SumPows j m) (h' : SumPows j' m') : SumPows (j + j') (m + m') := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  exact ⟨l ++ l', by simp; omega, by simp⟩

open Classical in
/-- **Theorem 9.11** (nearby primes), exact statement -/
def NearbyPrimes (K : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ r d : ℕ, 1 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ H₀ X₀ : ℕ, ∀ X ≥ X₀, ∀ H : ℕ, H₀ ≤ H → 4 * H ≤ X →
    C * X * ((Real.log H) ^ d / Real.log X) / (1 + (Real.log H) ^ d / Real.log X) ≤
      ((((Icc X (2 * X)).filter (fun n => n % M = r % M ∧
        ∃ P : Finset ℕ, c * ((Real.log H) ^ d / Real.log X) ≤ P.card ∧
          (∀ p ∈ P, p.Prime ∧ n - H ≤ p ∧ p ≤ n ∧ SumPows (K + d + 1) (n - p)) ∧
          (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Real.sqrt H ≤ |(p : ℝ) - p'|)))).card : ℝ)

open Classical in
/-- **the deterministic reduction** -/
theorem nearby_reduction (I S : Finset ℕ) (t H e j₀ d : ℕ) (A B : ℝ) (hA : 0 < A)
    (ht : SumPows j₀ t) (hS : ∀ s ∈ S, SumPows d s ∧ 2 ^ e ∣ s ∧ t + s ≤ H) (he : Real.sqrt H ≤ 2 ^ e)
    (hI : ∀ n ∈ I, H ≤ n)
    (h1 : A ≤ ∑ n ∈ I, ((S.filter (fun s => (n - t - s).Prime)).card : ℝ))
    (h2 : ∑ n ∈ I, ((S.filter (fun s => (n - t - s).Prime)).card : ℝ) ^ 2 ≤ B) :
    A ^ 2 / (4 * B) ≤ ((I.filter (fun n => ∃ P : Finset ℕ, A / (2 * I.card) ≤ P.card ∧
      (∀ p ∈ P, p.Prime ∧ n - H ≤ p ∧ p ≤ n ∧ SumPows (j₀ + d) (n - p)) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Real.sqrt H ≤ |(p : ℝ) - p'|))).card : ℝ) := by
  set R : ℕ → ℝ := fun n => ((S.filter (fun s => (n - t - s).Prime)).card : ℝ)
  have hR0 : ∀ n ∈ I, 0 ≤ R n := fun n _ => Nat.cast_nonneg _
  have hml := many_large I R hR0 A B hA h1 h2
  refine hml.trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  set Sn := S.filter (fun s => (n - t - s).Prime)
  refine ⟨Sn.image (fun s => n - t - s), ?_, ?_, ?_⟩
  · -- distinct shifts give distinct primes
    have hinj : Set.InjOn (fun s => n - t - s) Sn := by
      intro s hs s' hs' h
      have h1 := (hS s (mem_filter.mp (mem_coe.mp hs)).1).2.2
      have h2 := (hS s' (mem_filter.mp (mem_coe.mp hs')).1).2.2
      have hn' := hI n hn.1
      have h' : n - t - s = n - t - s' := h
      omega
    rw [card_image_of_injOn hinj]
    exact hn.2
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    rw [mem_filter] at hs
    obtain ⟨hsS, hsp⟩ := hs
    obtain ⟨hsd, _, hts⟩ := hS s hsS
    have hn' := hI n hn.1
    refine ⟨hsp, by omega, by omega, ?_⟩
    have : n - (n - t - s) = t + s := by omega
    rw [this]; exact ht.add hsd
  · intro p hp p' hp' hne
    rw [mem_image] at hp hp'
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨s', hs', rfl⟩ := hp'
    rw [mem_filter] at hs hs'
    obtain ⟨_, hdvd, hts⟩ := hS s hs.1
    obtain ⟨_, hdvd', hts'⟩ := hS s' hs'.1
    have hn' := hI n hn.1
    have hss : s ≠ s' := by rintro rfl; exact hne rfl
    have hsep := shift_sep e s s' hdvd hdvd' hss
    refine he.trans ?_
    have e1 : ((n - t - s : ℕ) : ℝ) - ((n - t - s' : ℕ) : ℝ) = (s' : ℝ) - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [e1]
    have : ((2 ^ e : ℕ) : ℝ) ≤ |(s' : ℝ) - s| := by
      have h3 : ((Int.natAbs ((s : ℤ) - s') : ℕ) : ℝ) = |(s' : ℝ) - s| := by
        rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; rw [abs_sub_comm]
      rw [← h3]; exact_mod_cast hsep
    simpa using this

end E7.Nearby
