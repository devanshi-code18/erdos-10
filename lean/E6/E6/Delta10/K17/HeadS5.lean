import D10Core

/-!
# Head of `Δ_17`, shard 5: moduli `51812 ≤ e ≤ 56756`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K17_5 : headShard 17 51812 56756 ≤ 70451718 := by native_decide

end Erdos10.Delta10
