import D10Core

/-!
# Head of `Δ_11`, shard 3: moduli `40133 ≤ e ≤ 46341`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K11_3 : headShard 11 40133 46341 ≤ 68212266087 := by native_decide

end Erdos10.Delta10
