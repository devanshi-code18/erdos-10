import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_281477876110125

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_281477876110125 : List Nat :=
  [3, 5, 17, 2, 7, 257, 11, 13, 19, 23, 31, 29, 47, 43, 73, 149, 37, 61, 79, 109, 113, 131, 173, 409, 41, 53, 59, 67, 71, 83, 101, 103, 157, 179, 193, 197, 227, 283, 307, 367, 431, 433, 487, 647, 761, 1019, 1063, 1483, 1999, 2297, 6997, 7993, 8363, 13183, 14771, 26699, 71161, 598721]

kernel_rfl two_fails_281477876110125 : checkTwo 281477876110125 49 divisors_281477876110125 = true

kernel_rfl prime_751915309 : Erdos10.F4.checkPrimeOdd2 751915309 1 = true

theorem needs_four_281477876110126 : ¬ PrimeRepresents 3 281477876110126 ∧ PrimeRepresents 4 281477876110126 :=
  needs_exactly_four_odd2 (n := 281477876110125) (j := 9) (E := 49) (blocks := 1) (p := 751915309) [0, 9, 31, 48]
    (by decide) (by decide) two_fails_281477876110125 (by decide) (by decide) (by decide) prime_751915309 (by decide) (by decide)

end Erdos10.F4.Exc_281477876110125
