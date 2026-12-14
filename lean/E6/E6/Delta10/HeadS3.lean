import D10Core

/-!
# Head of `Δ₁₀`, shard 3: moduli `40133 ≤ e ≤ 46341`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`, compiled with
`precompileModules`). The meaning of `headShard` is fixed by the kernel theorem `headShard_bound`
(E6/Delta10/HeadShard.lean); the value is `∑ ⌈10^22 P(e)/φ(e)²⌉` over odd squarefree `e` in the shard.
-/

namespace Erdos10.Delta10

theorem headShard_3 : headShard 10 40133 46341 ≤ 175542670341 := by native_decide

end Erdos10.Delta10
