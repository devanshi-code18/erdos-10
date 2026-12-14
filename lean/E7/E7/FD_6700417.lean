import E7.FermatData

open E7.FermatM3 E7.Capacity E7.Korobov E7.CapCrit E7.FermatData

namespace E7.FermatData

set_option maxHeartbeats 0 in
theorem M3_6700417 : M3 6700417 ≤ (1 + 4) / ((2 ^ 6 : ℕ) : ℝ) ^ 2 := by
  have hq : Nat.Prime 6700417 := E7.FermatCerts.p6700417
  haveI := Fact.mk hq
  have hd : ordT 6700417 = 2 ^ 6 := fermat_ordT 6700417 5 hq (by norm_num)
  rw [M3_eq]
  exact M3_le_of_pairOK 6700417 6 4 (by norm_num) hd (by decide +kernel)

end E7.FermatData
