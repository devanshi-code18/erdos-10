import F4Chunks
import F4Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! Explicit exceptions (F4): each `n + 1` below needs exactly four powers of two. -/

namespace Erdos10.F4.Exc_2251772613973305

open ExplicitExceptions (checkTwo checkPrime)
open Erdos10.F4 (missThree needs_exactly_four_odd2 checkPrimeOdd2)

def divisors_2251772613973305 : List Nat :=
  [3, 5, 17, 7, 2, 11, 257, 13, 31, 23, 19, 37, 43, 41, 89, 29, 47, 53, 61, 71, 83, 151, 223, 229, 241, 359, 59, 67, 79, 101, 137, 163, 173, 179, 193, 233, 331, 349, 523, 787, 971, 1039, 1103, 1619, 1879, 2161, 2593, 4493, 5431, 9227, 11443, 12923, 19681, 23993, 26497, 47809, 101501, 393667, 569759, 655531, 987659, 2032931, 2592761, 8620757, 11628709, 19042039, 33179561]

kernel_rfl two_fails_2251772613973305 : checkTwo 2251772613973305 51 divisors_2251772613973305 = true

kernel_rfl chunk_0 : Erdos10.F4.rangeOK 527738381620537 (88 * 0) 88 = true
kernel_rfl chunk_1 : Erdos10.F4.rangeOK 527738381620537 (88 * 1) 88 = true
kernel_rfl chunk_2 : Erdos10.F4.rangeOK 527738381620537 (88 * 2) 88 = true
kernel_rfl chunk_3 : Erdos10.F4.rangeOK 527738381620537 (88 * 3) 88 = true
kernel_rfl chunk_4 : Erdos10.F4.rangeOK 527738381620537 (88 * 4) 88 = true
kernel_rfl chunk_5 : Erdos10.F4.rangeOK 527738381620537 (88 * 5) 88 = true
kernel_rfl chunk_6 : Erdos10.F4.rangeOK 527738381620537 (88 * 6) 88 = true
kernel_rfl chunk_7 : Erdos10.F4.rangeOK 527738381620537 (88 * 7) 88 = true

theorem prime_527738381620537 : Erdos10.F4.checkPrimeOdd2 527738381620537 (88 * 8) = true :=
  Erdos10.F4.checkPrimeOdd2_of_chunks (by decide) (fun j hj =>
    match j, hj with
    | 0, _ => chunk_0
    | 1, _ => chunk_1
    | 2, _ => chunk_2
    | 3, _ => chunk_3
    | 4, _ => chunk_4
    | 5, _ => chunk_5
    | 6, _ => chunk_6
    | 7, _ => chunk_7
    | k + 8, h => absurd h (by omega))

theorem needs_four_2251772613973306 : ¬ PrimeRepresents 3 2251772613973306 ∧ PrimeRepresents 4 2251772613973306 :=
  needs_exactly_four_odd2 (n := 2251772613973305) (j := 9) (E := 51) (blocks := 88 * 8) (p := 527738381620537) [0, 45, 49, 50]
    (by decide) (by decide) two_fails_2251772613973305 (by decide) (by decide) (by decide) prime_527738381620537 (by decide) (by decide)

end Erdos10.F4.Exc_2251772613973305
