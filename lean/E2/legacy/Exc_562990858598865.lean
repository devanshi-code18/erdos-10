import F4Prime
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_562990858598865

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_562990858598865 : List Nat :=
  [3, 5, 17, 2, 7, 257, 11, 13, 19, 31, 23, 29, 47, 37, 43, 233, 41, 53, 59, 61, 67, 83, 97, 103, 107, 109, 131, 137, 149, 151, 157, 163, 167, 173, 179, 227, 229, 283, 431, 523, 661, 743, 829, 971, 977, 1031, 1063, 1861, 2423, 3001, 4519, 4909, 6857, 6971, 14071, 14747, 17033, 18287, 21683, 62003, 132623, 197389, 1187687, 1898549, 1901993, 9145921, 9909161, 15715387, 18452047]

kernel_rfl two_fails_562990858598865 : checkTwo 562990858598865 50 divisors_562990858598865 = true

kernel_rfl prime_6478330321 : Erdos10.F4.checkPrimeOdd2 6478330321 3 = true

theorem needs_four_562990858598866 : ¬ PrimeRepresents 3 562990858598866 ∧ PrimeRepresents 4 562990858598866 :=
  needs_exactly_four_odd2 (n := 562990858598865) (j := 9) (E := 50) (blocks := 3) (p := 6478330321) [0, 26, 35, 49]
    (by decide) (by decide) two_fails_562990858598865 (by decide) (by decide) (by decide) prime_6478330321 (by decide) (by decide)

end Erdos10.F4.Exc_562990858598865
