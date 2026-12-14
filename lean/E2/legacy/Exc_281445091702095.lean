import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_281445091702095

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_281445091702095 : List Nat :=
  [3, 5, 17, 7, 2, 11, 13, 257, 23, 31, 29, 19, 41, 37, 43, 53, 59, 71, 97, 683, 47, 61, 67, 79, 83, 103, 107, 113, 137, 167, 181, 197, 223, 283, 313, 331, 431, 467, 1297, 1301, 1523, 1609, 2339, 4007, 4057, 5981, 14249, 65257, 76837, 92941, 123083, 964981, 1217903, 1487173, 1903969, 3079291, 3816383, 11803633]

kernel_rfl two_fails_281445091702095 : checkTwo 281445091702095 48 divisors_281445091702095 = true

kernel_rfl prime_68139835913551 : Erdos10.F4.checkPrimeOdd2 68139835913551 252 = true

theorem needs_four_281445091702096 : ¬ PrimeRepresents 3 281445091702096 ∧ PrimeRepresents 4 281445091702096 :=
  needs_exactly_four_odd2 (n := 281445091702095) (j := 7) (E := 48) (blocks := 252) (p := 68139835913551) [0, 41, 46, 47]
    (by decide) (by decide) two_fails_281445091702095 (by decide) (by decide) (by decide) prime_68139835913551 (by decide) (by decide)

end Erdos10.F4.Exc_281445091702095
