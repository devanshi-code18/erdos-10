import E9.CoreAlg
import E9.PeelMain

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`: three powers through 10,000

`core_ok` runs the core evaluator (`E9Fast.Core.coreCheck`, precompiled) by `native_decide`: for each of
the 164 core primes other than `3, 5, 7, 11` it computes `max_ρ #{e ∈ [0, ℓ)³ : …}` for all 1155
residue patterns at `3, 5, 7, 11` and checks the union bound. Its correctness is `Core.core_of_check`
(kernel). This is the only `native_decide` in E9: its auxiliary axiom
`core_ok._native.native_decide.ax_1_1` (stating `decide (coreCheck L C = true) = true`) appears only
under `CoreMain`.
With the 281 peeling stages (`PeelMain`, kernel) this gives the theorem.
-/

namespace Erdos10.E9.CoreMain

open Erdos10.E9.Core Erdos10.E9.Peel Erdos10.E9.PeelData Erdos10.E9Fast

/-- The core primes other than `3, 5, 7, 11`, with `ℓ = lcm(60, ord_p 2)`. -/
def C : List (ℕ × ℕ) := [(13, 60), (17, 120), (19, 180), (23, 660), (29, 420), (31, 60), (37, 180), (41, 60), (43, 420), (53, 780), (61, 60), (67, 660), (71, 420), (73, 180), (79, 780), (89, 660), (97, 240), (101, 300), (109, 180), (113, 420), (127, 420), (131, 780), (151, 60), (157, 780), (163, 1620), (181, 180), (193, 480), (197, 2940), (199, 1980), (211, 420), (241, 120), (251, 300), (257, 240), (271, 540), (281, 420), (313, 780), (331, 60), (337, 420), (353, 1320), (379, 3780), (397, 660), (401, 600), (421, 420), (433, 360), (449, 3360), (463, 4620), (491, 2940), (521, 780), (541, 540), (547, 5460), (577, 720), (601, 300), (617, 4620), (631, 180), (641, 960), (661, 660), (673, 240), (683, 660), (701, 2100), (757, 3780), (811, 540), (859, 8580), (881, 660), (883, 8820), (911, 5460), (937, 2340), (991, 1980), (1009, 2520), (1051, 2100), (1093, 5460), (1153, 1440), (1171, 2340), (1201, 300), (1249, 780), (1297, 3240), (1301, 3900), (1321, 60), (1409, 10560), (1429, 420), (1471, 2940), (1601, 1200), (1613, 780), (1621, 1620), (1783, 17820), (1801, 300), (1873, 4680), (1951, 3900), (2003, 8580), (2017, 1680), (2081, 3120), (2113, 660), (2161, 1080), (2269, 11340), (2311, 4620), (2341, 780), (2377, 5940), (2521, 1260), (2549, 38220), (2593, 1620), (2647, 26460), (2689, 3360), (2731, 780), (2801, 4200), (2861, 8580), (2971, 660), (3121, 780), (3137, 11760), (3169, 7920), (3191, 660), (3251, 3900), (3301, 660), (3361, 840), (3433, 8580), (3457, 2880), (3511, 7020), (3529, 8820), (3697, 9240), (3823, 38220), (3851, 23100), (3889, 3240), (4051, 300), (4159, 41580), (4201, 2100), (4481, 1680), (4621, 4620), (4733, 5460), (4801, 1200), (4951, 9900), (4993, 3120), (5153, 1680), (5281, 2640), (5347, 1980), (5419, 420), (5851, 11700), (5881, 2940), (6007, 60060), (6301, 2100), (6337, 1440), (6469, 32340), (6481, 1620), (6553, 2340), (7057, 5880), (7129, 17820), (7151, 3900), (7351, 2100), (7393, 1320), (7489, 2340), (7561, 3780), (7723, 25740), (7841, 5880), (8009, 60060), (8101, 300), (8191, 780), (8317, 4620), (8581, 660), (8641, 4320), (8737, 21840), (8821, 8820), (9241, 4620), (9601, 2400), (9721, 1620), (9829, 7020), (9857, 73920), (9901, 9900)]

/-- The core evaluator's check (compiled code, `native_decide`). -/
theorem core_ok : coreCheck L C = true := by native_decide

theorem L_dvd : L % 60 = 0 := by decide +kernel

theorem pow_L : ∀ pt ∈ core, Mathlib.Tactic.Primality.powMod 2 L pt.1 = 1 % pt.1 := by
  decide +kernel

theorem core_cover : ∀ pt ∈ core, pt.1 = 3 ∨ pt.1 = 5 ∨ pt.1 = 7 ∨ pt.1 = 11 ∨
    (C.map (·.1)).contains pt.1 = true := by decide +kernel

theorem S3_add_period {m n : ℕ} (h : 2 ^ n % m = 1 % m) (e : ℕ × ℕ × ℕ) :
    S3 (e.1 + n, e.2.1 + n, e.2.2 + n) m = S3 e m := by
  have key : ∀ a : ℕ, 2 ^ (a + n) % m = 2 ^ a % m := fun a => by
    rw [pow_add, Nat.mul_mod, h, ← Nat.mul_mod, mul_one]
  exact Nat.ModEq.add (Nat.ModEq.add (key _) (key _)) (key _)

/-- The core claim, proved. -/
theorem coreClaim : PeelMain.CoreClaim := by
  intro r
  have hL60 : 60 ∣ L := Nat.dvd_of_mod_eq_zero L_dvd
  have hLpos : 0 < L := by decide +kernel
  obtain ⟨e, hs, hc⟩ := core_of_check L C core_ok hL60 hLpos r
  refine ⟨(e.1 + L, e.2.1 + L, e.2.2 + L), by simp only; omega, by simp only; omega,
    by simp only; omega, fun pt hpt => ?_⟩
  have hpow : 2 ^ L % pt.1 = 1 % pt.1 := by
    have := pow_L pt hpt; rwa [Mathlib.Tactic.Primality.powMod_def] at this
  unfold Avoids
  change S3 (e.1 + L, e.2.1 + L, e.2.2 + L) pt.1 ≠ r pt.1 % pt.1
  rw [S3_add_period hpow]
  rcases core_cover pt hpt with h | h | h | h | h
  · rw [h]; exact hs 3 (by simp)
  · rw [h]; exact hs 5 (by simp)
  · rw [h]; exact hs 7 (by simp)
  · rw [h]; exact hs 11 (by simp)
  · rw [List.contains_iff_mem] at h
    obtain ⟨c, hcC, hcp⟩ := List.mem_map.mp h
    rw [← hcp]; exact hc c hcC

/-- **Theorem 9.9 (three powers through 10,000).** For every assignment of residues `r p` to the odd
primes `p ≤ 10000` there are positive exponents `a, b, c` with `2^a + 2^b + 2^c ≢ r p (mod p)` for all
of them. -/
theorem three_powers_10000 (r : ℕ → ℕ) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      ∀ p, p.Prime → p ≠ 2 → p ≤ 10000 → (2 ^ a + 2 ^ b + 2 ^ c) % p ≠ r p % p :=
  PeelMain.three_powers_of_core coreClaim r

end Erdos10.E9.CoreMain
