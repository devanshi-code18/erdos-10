import D10Core

/-!
# Head of `Δ_5`, shard 3: moduli `40133 ≤ e ≤ 46341`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K5_3 : headShard 5 40133 46341 ≤ 37713816417029 := by native_decide

end Erdos10.Delta10
