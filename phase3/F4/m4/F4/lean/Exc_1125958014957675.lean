import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_1125958014957675

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_1125958014957675 : List Nat :=
  [3, 5, 17, 2, 7, 257, 11, 13, 19, 29, 31, 23, 43, 617, 37, 41, 53, 67, 101, 127, 197, 251, 71, 79, 103, 107, 131, 149, 163, 181, 193, 211, 227, 229, 263, 401, 409, 457, 547, 577, 719, 751, 857, 1171, 1201, 1433, 1453, 1741, 1831, 3911, 4591, 4831, 5501, 21737, 23833, 50383, 51511, 69859, 72883, 78877, 176053, 1288939]

kernel_rfl two_fails_1125958014957675 : checkTwo 1125958014957675 51 divisors_1125958014957675 = true

kernel_rfl prime_22674634859 : Erdos10.F4.checkPrimeOdd2 22674634859 5 = true

theorem needs_four_1125958014957676 : ¬ PrimeRepresents 3 1125958014957676 ∧ PrimeRepresents 4 1125958014957676 :=
  needs_exactly_four_odd2 (n := 1125958014957675) (j := 7) (E := 51) (blocks := 5) (p := 22674634859) [0, 30, 35, 50]
    (by decide) (by decide) two_fails_1125958014957675 (by decide) (by decide) (by decide) prime_22674634859 (by decide) (by decide)

end Erdos10.F4.Exc_1125958014957675
