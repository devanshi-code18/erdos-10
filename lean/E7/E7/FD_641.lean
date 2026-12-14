import E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit E7.FermatData

namespace E7.FermatData

set_option maxHeartbeats 0 in
theorem M3_641 : M3 641 ≤ (1 + 14) / ((2 ^ 6 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 641 := by norm_num
  haveI := Fact.mk hq
  have hd : ordT 641 = 2 ^ 6 := fermat_ordT 641 5 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 641 6 14 (by norm_num) hd (by decide +kernel)

end E7.FermatData
