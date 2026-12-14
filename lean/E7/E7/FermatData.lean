import E7.FermatM3
import E7.CapCrit

/-!
# E7 / Theorem 10.3, numeric core: the capacity bounds for the prime factors of `F₀`–`F₄`

Exact fiber maxima for `3, 5, 17, 257` (`native_decide`) and the pair bound for `65537` (`decide +kernel`);
the factors of `F₅`–`F₈` are in E7/FD_*.lean (one file per prime).
-/

open Finset

namespace E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit

lemma M3_eq (q : ℕ) [NeZero q] : M3 q = M q 3 := by
  unfold M3; rw [dif_pos (NeZero.ne q)]

theorem M3_3 : M3 3 ≤ 3 / (2 : ℝ) ^ 3 := by
  have hq : Nat.Prime 3 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 3 = 2 := by rw [fermat_ordT 3 0 hq (by norm_num)]; norm_num
  rw [M3_eq]
  have := M_le_of_counts 3 2 3 hd (by native_decide)
  simpa using this

theorem M3_5 : M3 5 ≤ 13 / (4 : ℝ) ^ 3 := by
  have hq : Nat.Prime 5 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 5 = 4 := by rw [fermat_ordT 5 1 hq (by norm_num)]; norm_num
  rw [M3_eq]
  have := M_le_of_counts 5 4 13 hd (by native_decide)
  simpa using this

theorem M3_17 : M3 17 ≤ 33 / (8 : ℝ) ^ 3 := by
  have hq : Nat.Prime 17 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 17 = 8 := by rw [fermat_ordT 17 2 hq (by norm_num)]; norm_num
  rw [M3_eq]
  have := M_le_of_counts 17 8 33 hd (by native_decide)
  simpa using this

theorem M3_257 : M3 257 ≤ 57 / (16 : ℝ) ^ 3 := by
  have hq : Nat.Prime 257 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 257 = 16 := by rw [fermat_ordT 257 3 hq (by norm_num)]; norm_num
  rw [M3_eq]
  have := M_le_of_counts 257 16 57 hd (by native_decide)
  simpa using this

theorem M3_65537 : M3 65537 ≤ (1 + 4) / ((2 ^ 5 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 65537 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 65537 = 2 ^ 5 := fermat_ordT 65537 4 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 65537 5 4 (by norm_num) hd (by decide +kernel)

end E7.FermatData
