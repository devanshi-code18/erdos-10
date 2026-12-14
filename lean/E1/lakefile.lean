import Lake
open Lake DSL

package «erdos10-e1»

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib E6Variance where
  roots := #[`E6.Variance]

@[default_target]
lean_lib E1
