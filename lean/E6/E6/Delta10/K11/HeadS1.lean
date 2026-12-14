import D10Core

/-!
# Head of `Δ_11`, shard 1: moduli `23171 ≤ e ≤ 32768`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`); its meaning is
fixed by the kernel theorem `headShard_bound` (E6/Delta10/HeadShard.lean).
-/

namespace Erdos10.Delta10

theorem headShard_K11_1 : headShard 11 23171 32768 ≤ 2735284595328 := by native_decide

end Erdos10.Delta10
