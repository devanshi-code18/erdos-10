import D10Core

/-!
# Head of `Δ_8`, shard 0: moduli `1 ≤ e ≤ 23170`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K8_0 : headShard 8 1 23170 ≤ 132706436150660423 := by native_decide

end Erdos10.Delta10
