import D10Core

/-!
# Head of `Δ_11`, shard 6: moduli `56757 ≤ e ≤ 61303`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K11_6 : headShard 11 56757 61303 ≤ 2212022237 := by native_decide

end Erdos10.Delta10
