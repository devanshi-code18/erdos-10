import D10Core

/-!
# Head of `Δ_19`, shard 2: moduli `32769 ≤ e ≤ 40132`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K19_2 : headShard 19 32769 40132 ≤ 454254 := by native_decide

end Erdos10.Delta10
