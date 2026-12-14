import D10Core

/-!
# Head of `Δ_5`, shard 5: moduli `51812 ≤ e ≤ 56756`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K5_5 : headShard 5 51812 56756 ≤ 12696709724957 := by native_decide

end Erdos10.Delta10
