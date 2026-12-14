import D10Core

/-!
# Head of `Δ_14`, shard 4: moduli `46342 ≤ e ≤ 51811`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K14_4 : headShard 14 46342 51811 ≤ 75481346 := by native_decide

end Erdos10.Delta10
