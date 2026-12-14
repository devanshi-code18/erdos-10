import E3.HeadTouch
import ErdosE0.BrunTitchmarsh

/-!
# The project-wide Brun–Titchmarsh statement implies the one used here

`Erdos10.BrunTitchmarsh` (shared statement, `ErdosE0/BrunTitchmarsh.lean` in the E0 package) is the
Montgomery–Vaughan interval form; `E3.BrunTitchmarsh` is its case `x = 0`.
-/

namespace E3

theorem brunTitchmarsh_of_shared (h : Erdos10.BrunTitchmarsh) : BrunTitchmarsh := by
  intro m a x hm hmx hcop
  have h1 := h 0 x m a hm hcop le_rfl hmx
  rw [zero_add] at h1
  have hset : (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % m = a % m)
      = (Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (0 : ℝ) < (p : ℝ) ∧ p ≡ a [MOD m]) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hpp, hmod⟩
      exact ⟨hp, hpp, by exact_mod_cast hpp.pos, hmod⟩
    · rintro ⟨hp, hpp, -, hmod⟩
      exact ⟨hp, hpp, hmod⟩
  rw [hset]
  exact h1

/-- `TouchWeight` from the shared Brun–Titchmarsh statement. -/
theorem touchWeight_of_shared (h : Erdos10.BrunTitchmarsh) : TouchWeight :=
  touchWeight (brunTitchmarsh_of_shared h)

end E3
