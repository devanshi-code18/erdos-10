import D10Core

/-!
# Head of `Δ_13`, shard 7: moduli `61304 ≤ e ≤ 65536`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K13_7 : headShard 13 61304 65536 ≤ 1019274100438 := by native_decide

end Erdos10.Delta10
