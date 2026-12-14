import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_892797182086365

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_892797182086365 : List Nat :=
  [3, 5, 7, 2, 257, 11, 13, 241, 17, 23, 19, 41, 43, 31, 37, 73, 29, 67, 83, 103, 47, 53, 97, 101, 107, 151, 157, 167, 233, 317, 59, 71, 79, 113, 163, 179, 227, 263, 271, 307, 353, 359, 379, 389, 397, 409, 439, 461, 631, 661, 733, 761, 811, 1097, 1129, 1439, 1451, 1583, 1747, 2153, 2357, 2683, 2687, 2801, 2833, 2917, 4253, 4373, 4831, 5623, 5939, 6529, 7307, 12703, 23369, 56123, 76883, 164419, 265459, 565469, 1297657, 7113661, 7295723, 8588971, 8981363, 10582667, 14317157, 14322013, 14693383, 23605943, 26519569]

kernel_rfl two_fails_892797182086365 : checkTwo 892797182086365 50 divisors_892797182086365 = true

kernel_rfl prime_47822496140509 : Erdos10.F4.checkPrimeOdd2 47822496140509 212 = true

theorem needs_four_892797182086366 : ¬ PrimeRepresents 3 892797182086366 ∧ PrimeRepresents 4 892797182086366 :=
  needs_exactly_four_odd2 (n := 892797182086365) (j := 7) (E := 50) (blocks := 212) (p := 47822496140509) [0, 39, 48, 49]
    (by decide) (by decide) two_fails_892797182086365 (by decide) (by decide) (by decide) prime_47822496140509 (by decide) (by decide)

end Erdos10.F4.Exc_892797182086365
