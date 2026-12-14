import E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit E7.FermatData

namespace E7.FermatData

set_option maxHeartbeats 0 in
theorem M3_F8a : M3 1238926361552897 ≤ (1 + 4) / ((2 ^ 9 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 1238926361552897 := E7.FermatCerts.pF8a
  haveI := Fact.mk hq
  have hd : ordT 1238926361552897 = 2 ^ 9 := fermat_ordT 1238926361552897 8 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 1238926361552897 9 4 (by norm_num) hd (by native_decide)

end E7.FermatData
