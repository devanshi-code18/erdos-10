import D10Core

/-!
# Head of `Δ_12`, shard 6: moduli `56757 ≤ e ≤ 61303`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K12_6 : headShard 12 56757 61303 ≤ 698883756 := by native_decide

end Erdos10.Delta10
