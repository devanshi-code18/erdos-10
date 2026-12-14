import D10Core

/-!
# Head of `Δ_11`, shard 0: moduli `1 ≤ e ≤ 23170`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K11_0 : headShard 11 1 23170 ≤ 3381833887725966 := by native_decide

end Erdos10.Delta10
