import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_949806618679575

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_949806618679575 : List Nat :=
  [3, 5, 7, 2, 11, 13, 241, 257, 17, 19, 31, 29, 23, 41, 127, 37, 47, 53, 43, 59, 151, 223, 67, 79, 103, 239, 61, 97, 107, 113, 137, 139, 157, 167, 173, 181, 191, 193, 197, 251, 307, 337, 409, 421, 461, 509, 839, 857, 947, 1021, 1069, 1327, 1483, 1571, 2777, 3001, 4447, 4591, 4637, 5323, 5693, 6173, 6547, 7159, 7577, 7727, 9739, 35363, 56783, 60899, 101221, 102191, 117977, 148829, 175391, 219851, 272053, 375203, 442487, 806807, 1752007, 4169147, 4982437, 9555893, 11041397, 11170981, 11989333, 16262671, 20641351]

kernel_rfl two_fails_949806618679575 : checkTwo 949806618679575 50 divisors_949806618679575 = true

kernel_rfl prime_105381554329879 : Erdos10.F4.checkPrimeOdd2 105381554329879 314 = true

theorem needs_four_949806618679576 : ¬ PrimeRepresents 3 949806618679576 ∧ PrimeRepresents 4 949806618679576 :=
  needs_exactly_four_odd2 (n := 949806618679575) (j := 9) (E := 50) (blocks := 314) (p := 105381554329879) [0, 27, 48, 49]
    (by decide) (by decide) two_fails_949806618679575 (by decide) (by decide) (by decide) prime_105381554329879 (by decide) (by decide)

end Erdos10.F4.Exc_949806618679575
