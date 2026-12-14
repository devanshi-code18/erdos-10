import E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit E7.FermatData

namespace E7.FermatData

set_option maxHeartbeats 0 in
theorem M3_F6b : M3 67280421310721 ≤ (1 + 4) / ((2 ^ 7 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 67280421310721 := E7.FermatCerts.pF6b
  haveI := Fact.mk hq
  have hd : ordT 67280421310721 = 2 ^ 7 := fermat_ordT 67280421310721 6 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 67280421310721 7 4 (by norm_num) hd (by native_decide)

end E7.FermatData
