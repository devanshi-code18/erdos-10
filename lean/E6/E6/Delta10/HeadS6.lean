import D10Core

/-!
# Head of `Δ₁₀`, shard 6: moduli `56757 ≤ e ≤ 61303`

Native evaluation (`native_decide`) of the compiled `headShard` (module `D10Core`, compiled with
`precompileModules`). The meaning of `headShard` is fixed by the kernel theorem `headShard_bound`
(E6/Delta10/HeadShard.lean); the value is `∑ ⌈10^22 P(e)/φ(e)²⌉` over odd squarefree `e` in the shard.
-/

namespace Erdos10.Delta10

theorem headShard_6 : headShard 10 56757 61303 ≤ 7122266016 := by native_decide

end Erdos10.Delta10
