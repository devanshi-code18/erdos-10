import D10Core

/-!
# Head of `Δ_19`, shard 4: moduli `46342 ≤ e ≤ 51811`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K19_4 : headShard 19 46342 51811 ≤ 141814 := by native_decide

end Erdos10.Delta10
