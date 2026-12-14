import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_275984581255575

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_275984581255575 : List Nat :=
  [3, 5, 7, 2, 11, 241, 257, 13, 19, 31, 17, 29, 47, 23, 43, 53, 37, 59, 71, 173, 193, 229, 233, 41, 61, 67, 83, 103, 107, 149, 223, 421, 73, 79, 89, 97, 109, 113, 157, 167, 197, 251, 263, 283, 367, 379, 389, 467, 569, 683, 1289, 1447, 1499, 1753, 1777, 5351, 6263, 7937, 8849, 10333, 10781, 13757, 20899, 25579, 26161, 33359, 62983, 81727, 92381, 161323, 333997, 489449, 529327, 1013729, 1185281, 1497317, 2273911, 4901879, 9339397]

kernel_rfl two_fails_275984581255575 : checkTwo 275984581255575 48 divisors_275984581255575 = true

kernel_rfl prime_64869758787991 : Erdos10.F4.checkPrimeOdd2 64869758787991 246 = true

theorem needs_four_275984581255576 : ¬ PrimeRepresents 3 275984581255576 ∧ PrimeRepresents 4 275984581255576 :=
  needs_exactly_four_odd2 (n := 275984581255575) (j := 8) (E := 48) (blocks := 246) (p := 64869758787991) [0, 33, 46, 47]
    (by decide) (by decide) two_fails_275984581255575 (by decide) (by decide) (by decide) prime_64869758787991 (by decide) (by decide)

end Erdos10.F4.Exc_275984581255575
