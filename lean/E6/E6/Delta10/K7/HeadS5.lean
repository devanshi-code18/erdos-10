import D10Core

/-!
# Head of `Δ_7`, shard 5: moduli `51812 ≤ e ≤ 56756`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K7_5 : headShard 7 51812 56756 ≤ 1042233031282 := by native_decide

end Erdos10.Delta10
