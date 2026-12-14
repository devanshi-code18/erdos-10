import D10Core

/-!
# Head of `Δ_7`, shard 6: moduli `56757 ≤ e ≤ 61303`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K7_6 : headShard 7 56757 61303 ≤ 291573707577 := by native_decide

end Erdos10.Delta10
