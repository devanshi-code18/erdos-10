import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_562855812852555

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_562855812852555 : List Nat :=
  [3, 5, 17, 7, 2, 257, 11, 13, 23, 19, 43, 29, 41, 67, 89, 191, 211, 563, 53, 59, 61, 71, 83, 97, 101, 103, 107, 139, 149, 263, 277, 367, 379, 401, 433, 461, 569, 659, 683, 1259, 1451, 1499, 2087, 2269, 5107, 7817, 9463, 13669, 16649, 18181, 18553, 28627, 31379, 34583, 55673, 80209, 103613, 339653, 5906311, 12722093, 20178089]

kernel_rfl two_fails_562855812852555 : checkTwo 562855812852555 49 divisors_562855812852555 = true

kernel_rfl prime_140643213568843 : Erdos10.F4.checkPrimeOdd2 140643213568843 362 = true

theorem needs_four_562855812852556 : ¬ PrimeRepresents 3 562855812852556 ∧ PrimeRepresents 4 562855812852556 :=
  needs_exactly_four_odd2 (n := 562855812852555) (j := 9) (E := 49) (blocks := 362) (p := 140643213568843) [0, 27, 47, 48]
    (by decide) (by decide) two_fails_562855812852555 (by decide) (by decide) (by decide) prime_140643213568843 (by decide) (by decide)

end Erdos10.F4.Exc_562855812852555
