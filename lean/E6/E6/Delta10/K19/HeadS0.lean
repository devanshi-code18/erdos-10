import D10Core

/-!
# Head of `Δ_19`, shard 0: moduli `1 ≤ e ≤ 23170`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K19_0 : headShard 19 1 23170 ≤ 3233525612430 := by native_decide

end Erdos10.Delta10
