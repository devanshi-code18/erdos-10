import D10Core

/-!
# Head of `Δ_13`, shard 6: moduli `56757 ≤ e ≤ 61303`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K13_6 : headShard 13 56757 61303 ≤ 223563480 := by native_decide

end Erdos10.Delta10
