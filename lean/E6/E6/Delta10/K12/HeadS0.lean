import D10Core

/-!
# Head of `Δ_12`, shard 0: moduli `1 ≤ e ≤ 23170`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K12_0 : headShard 12 1 23170 ≤ 1157830755549926 := by native_decide

end Erdos10.Delta10
