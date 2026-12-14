import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_140743913439495

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_140743913439495 : List Nat :=
  [3, 5, 17, 2, 7, 257, 11, 13, 19, 23, 29, 73, 37, 59, 43, 47, 61, 83, 89, 41, 53, 67, 71, 79, 97, 101, 107, 131, 137, 157, 163, 179, 181, 193, 211, 233, 419, 463, 647, 653, 661, 787, 881, 1013, 1031, 1087, 1607, 1709, 1777, 2099, 2969, 3181, 3391, 5653, 5987, 6619, 6823, 8233, 10453, 11927, 12007, 12589, 14519, 19081, 26711, 43801, 53617, 171617, 506461, 583511, 6740941, 6973847, 7025563]

kernel_rfl two_fails_140743913439495 : checkTwo 140743913439495 48 divisors_140743913439495 = true

kernel_rfl prime_2129985799 : Erdos10.F4.checkPrimeOdd2 2129985799 2 = true

theorem needs_four_140743913439496 : ¬ PrimeRepresents 3 140743913439496 ∧ PrimeRepresents 4 140743913439496 :=
  needs_exactly_four_odd2 (n := 140743913439495) (j := 17) (E := 48) (blocks := 2) (p := 2129985799) [0, 17, 32, 47]
    (by decide) (by decide) two_fails_140743913439495 (by decide) (by decide) (by decide) prime_2129985799 (by decide) (by decide)

end Erdos10.F4.Exc_140743913439495
