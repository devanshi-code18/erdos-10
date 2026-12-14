import E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit E7.FermatData

namespace E7.FermatData

set_option maxHeartbeats 0 in
theorem M3_F7b : M3 5704689200685129054721 ≤ (1 + 4) / ((2 ^ 8 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 5704689200685129054721 := E7.FermatCerts.pF7b
  haveI := Fact.mk hq
  have hd : ordT 5704689200685129054721 = 2 ^ 8 := fermat_ordT 5704689200685129054721 7 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 5704689200685129054721 8 4 (by norm_num) hd (by native_decide)

end E7.FermatData
