import D10Core

/-!
# Head of `Δ_12`, shard 2: moduli `32769 ≤ e ≤ 40132`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K12_2 : headShard 12 32769 40132 ≤ 1823411795 := by native_decide

end Erdos10.Delta10
