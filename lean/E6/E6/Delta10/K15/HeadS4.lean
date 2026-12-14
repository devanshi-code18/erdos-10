import D10Core

/-!
# Head of `Δ_15`, shard 4: moduli `46342 ≤ e ≤ 51811`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K15_4 : headShard 15 46342 51811 ≤ 21186268 := by native_decide

end Erdos10.Delta10
