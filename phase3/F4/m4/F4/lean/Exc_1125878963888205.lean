import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_1125878963888205

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_1125878963888205 : List Nat :=
  [3, 5, 17, 2, 7, 257, 11, 13, 19, 23, 29, 37, 41, 47, 73, 53, 83, 113, 131, 43, 59, 61, 67, 71, 79, 97, 101, 103, 109, 139, 149, 157, 179, 191, 193, 227, 229, 251, 383, 673, 857, 1429, 1453, 1493, 2593, 3187, 3847, 3877, 3923, 7487, 7591, 7673, 8431, 10037, 19079, 19471, 49919, 56509, 128923, 164599, 229499, 289871, 850331, 2731819, 3643961, 13077859, 25332277, 27785297, 32263663]

kernel_rfl two_fails_1125878963888205 : checkTwo 1125878963888205 50 divisors_1125878963888205 = true

kernel_rfl prime_140716545400909 : Erdos10.F4.checkPrimeOdd2 140716545400909 363 = true

theorem needs_four_1125878963888206 : ¬ PrimeRepresents 3 1125878963888206 ∧ PrimeRepresents 4 1125878963888206 :=
  needs_exactly_four_odd2 (n := 1125878963888205) (j := 14) (E := 50) (blocks := 363) (p := 140716545400909) [0, 47, 48, 49]
    (by decide) (by decide) two_fails_1125878963888205 (by decide) (by decide) (by decide) prime_140716545400909 (by decide) (by decide)

end Erdos10.F4.Exc_1125878963888205
