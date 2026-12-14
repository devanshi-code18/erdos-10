import D10Core

/-!
# Head of `Δ_13`, shard 3: moduli `40133 ≤ e ≤ 46341`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K13_3 : headShard 13 40133 46341 ≤ 10920413842 := by native_decide

end Erdos10.Delta10
