import E7.FermatData
import E7.FD_641
import E7.FD_6700417
import E7.FD_274177
import E7.FD_F6b
import E7.FD_F7a
import E7.FD_F7b
import E7.FD_F8a
import E7.FD_F8b
import E7.FermatSeries
import E7.Fermat103

/-!
# E7 / Theorem 10.3: the numeric core `Σ_{q∈𝓕} M₃(q) ≤ 0.868`, and the theorem

`fermatSum_holds : ShparlinskiL3 → FermatSum`. Grouping the Fermat primes by `s` (`ord_q 2 = 2^{s+1}`):
`F₀`–`F₃` exact (`3/8, 13/64, 33/512, 57/4096`), `F₄`–`F₈` pair bounds (sum `≤ 87433/131072 = 0.66706`
for `s ≤ 8`), `s ≥ 9` the generic bound `G s` with `Σ_{s≥9} G s ≤ 0.1919888`; total `≤ 0.85905`.
`thm_10_3`: Theorem 10.3, modulo `ShparlinskiL3` only.
-/

open Finset BigOperators

namespace E7.FermatSumProof

open E7.FermatM3 E7.FermatGen E7.FermatSeries E7.FermatData E7.Fermat E7.Capacity E7.Korobov E7.CapCrit

noncomputable def Bnd (s : ℕ) : ℝ := ∑ q ∈ (F s).primeFactors, M3 q

lemma Bnd_nonneg (s : ℕ) : 0 ≤ Bnd s := sum_nonneg (fun q _ => M3_nonneg q)

lemma pf_prime (s p : ℕ) (hF : F s = p) (hp : p.Prime) : (F s).primeFactors = {p} := by
  rw [hF, hp.primeFactors]

lemma pf_two (s p₁ p₂ : ℕ) (hF : F s = p₁ * p₂) (h1 : p₁.Prime) (h2 : p₂.Prime) :
    (F s).primeFactors = {p₁, p₂} := by
  rw [hF, Nat.primeFactors_mul h1.ne_zero h2.ne_zero, h1.primeFactors, h2.primeFactors]; rfl

lemma Bnd_small : ∑ s ∈ range 9, Bnd s ≤ 87433 / 131072 := by
  have b0 : Bnd 0 ≤ 3 / 8 := by
    unfold Bnd; rw [pf_prime 0 3 (by norm_num [F]) (by norm_num), sum_singleton]
    have := M3_3; norm_num at this ⊢; exact this
  have b1 : Bnd 1 ≤ 13 / 64 := by
    unfold Bnd; rw [pf_prime 1 5 (by norm_num [F]) (by norm_num), sum_singleton]
    have := M3_5; norm_num at this ⊢; exact this
  have b2 : Bnd 2 ≤ 33 / 512 := by
    unfold Bnd; rw [pf_prime 2 17 (by norm_num [F]) (by norm_num), sum_singleton]
    have := M3_17; norm_num at this ⊢; exact this
  have b3 : Bnd 3 ≤ 57 / 4096 := by
    unfold Bnd; rw [pf_prime 3 257 (by norm_num [F]) (by norm_num), sum_singleton]
    have := M3_257; norm_num at this ⊢; exact this
  have b4 : Bnd 4 ≤ 5 / 1024 := by
    unfold Bnd; rw [pf_prime 4 65537 (by norm_num [F]) (by norm_num), sum_singleton]
    have := M3_65537; norm_num at this ⊢; exact this
  have b5 : Bnd 5 ≤ 15 / 4096 + 5 / 4096 := by
    unfold Bnd; rw [pf_two 5 641 6700417 (by norm_num [F]) (by norm_num) E7.FermatCerts.p6700417,
      sum_pair (by norm_num)]
    have h1 := M3_641; have h2 := M3_6700417; norm_num at h1 h2 ⊢; linarith
  have b6 : Bnd 6 ≤ 5 / 16384 + 5 / 16384 := by
    unfold Bnd; rw [pf_two 6 274177 67280421310721 (by norm_num [F]) E7.FermatCerts.p274177 E7.FermatCerts.pF6b,
      sum_pair (by norm_num)]
    have h1 := M3_274177; have h2 := M3_F6b; norm_num at h1 h2 ⊢; linarith
  have b7 : Bnd 7 ≤ 5 / 65536 + 5 / 65536 := by
    unfold Bnd; rw [pf_two 7 59649589127497217 5704689200685129054721 (by norm_num [F]) E7.FermatCerts.pF7a
      E7.FermatCerts.pF7b, sum_pair (by norm_num)]
    have h1 := M3_F7a; have h2 := M3_F7b; norm_num at h1 h2 ⊢; linarith
  have b8 : Bnd 8 ≤ 5 / 262144 + 5 / 262144 := by
    unfold Bnd; rw [pf_two 8 1238926361552897 93461639715357977769163558199606896584051237541638188580280321
      (by norm_num [F]) E7.FermatCerts.pF8a E7.FermatCerts.pF8b, sum_pair (by norm_num)]
    have h1 := M3_F8a; have h2 := M3_F8b; norm_num at h1 h2 ⊢; linarith
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linarith

lemma Bnd_range (hSV : ShparlinskiL3) (S : ℕ) : ∑ s ∈ range S, Bnd s ≤ 0.868 := by
  have hsplit : ∑ s ∈ range S, Bnd s ≤ ∑ s ∈ range 9, Bnd s + ∑ s ∈ Ico 9 S, G s := by
    calc ∑ s ∈ range S, Bnd s ≤ ∑ s ∈ range (max S 9), Bnd s :=
          sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) (fun s _ _ => Bnd_nonneg s)
      _ = ∑ s ∈ range 9, Bnd s + ∑ s ∈ Ico 9 (max S 9), Bnd s := by
          rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (by norm_num) (le_max_right _ _)]
      _ ≤ ∑ s ∈ range 9, Bnd s + ∑ s ∈ Ico 9 S, G s := by
          apply add_le_add le_rfl
          rcases le_total S 9 with h | h
          · rw [max_eq_right h, Ico_self, sum_empty]
            exact sum_nonneg (fun s _ => G_nonneg s)
          · rw [max_eq_left h]
            exact sum_le_sum (fun s _ => gen_bound hSV s)
  have := sum_G_le S
  have := Bnd_small
  linarith

/-- the level of a Fermat prime -/
noncomputable def sOf (q : ℕ) : ℕ := Nat.log 2 (ordT q) - 1

lemma sOf_eq (q s : ℕ) (hq : q.Prime) (hdvd : q ∣ F s) : sOf q = s := by
  unfold sOf; rw [fermat_ordT q s hq hdvd, Nat.log_pow (by norm_num)]; omega

theorem key (hSV : ShparlinskiL3) (T : Finset ℕ) : ∑ q ∈ T, fM q ≤ 0.868 := by
  classical
  set T' := T.filter FermatPrime
  have h1 : ∑ q ∈ T, fM q = ∑ q ∈ T', M3 q := by
    rw [sum_filter]; apply sum_congr rfl; intro q _
    unfold fM; split_ifs <;> rfl
  rw [h1]
  rw [← sum_fiberwise_of_maps_to (s := T') (t := T'.image sOf) (g := sOf) (fun q hq => mem_image_of_mem _ hq)]
  set S := (T'.image sOf).sup id + 1
  calc ∑ s ∈ T'.image sOf, ∑ q ∈ T'.filter (fun q => sOf q = s), M3 q ≤ ∑ s ∈ T'.image sOf, Bnd s := by
        apply sum_le_sum; intro s _
        apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => M3_nonneg q)
        intro q hq
        rw [mem_filter, mem_filter] at hq
        obtain ⟨⟨_, hqp, t, ht⟩, hs⟩ := hq
        have ht' : q ∣ F t := ht
        rw [sOf_eq q t hqp ht'] at hs
        subst hs
        exact Nat.mem_primeFactors.mpr ⟨hqp, ht', (F_pos _).ne'⟩
    _ ≤ ∑ s ∈ range S, Bnd s := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => Bnd_nonneg s)
        intro s hs; rw [mem_range]
        have := le_sup (f := id) hs; simp only [id] at this; omega
    _ ≤ 0.868 := Bnd_range hSV S

/-- **the numeric core of Theorem 10.3**, modulo `ShparlinskiL3` (through Lemma 10.1(d)) -/
theorem fermatSum_holds (hSV : ShparlinskiL3) : FermatSum :=
  ⟨summable_of_sum_le (fun q => fM_nonneg q) (key hSV), tsum_le_of_sum_le' (by norm_num) (key hSV)⟩

/-- **Theorem 10.3** (Fermat moduli cannot cover three powers), modulo `ShparlinskiL3` -/
theorem thm_10_3 (hSV : ShparlinskiL3) (k : ℕ) (hk : 3 ≤ k) (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ W : ℕ, Odd W → Squarefree W → (∀ q ∈ W.primeFactors, FermatPrime q) →
      Real.logb 2 W ≤ C * H → ∀ β : ℤ,
        ((((powersetCard k (range H)).filter (fun A => Int.gcd (β - sA A) W = 1)).card : ℝ) /
          (Nat.choose H k : ℝ)) ≥ 0.132 - C / Real.logb 2 (H + 1) - ε :=
  fermat_density (fermatSum_holds hSV) k hk C hC ε hε

end E7.FermatSumProof
