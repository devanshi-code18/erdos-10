import D10Core

/-!
# Head of `Δ_12`, shard 5: moduli `51812 ≤ e ≤ 56756`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K12_5 : headShard 12 51812 56756 ≤ 7520646038 := by native_decide

end Erdos10.Delta10
