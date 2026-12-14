import D10Core

/-!
# Head of `Δ_7`, shard 0: moduli `1 ≤ e ≤ 23170`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K7_0 : headShard 7 1 23170 ≤ 500410897209051613 := by native_decide

end Erdos10.Delta10
