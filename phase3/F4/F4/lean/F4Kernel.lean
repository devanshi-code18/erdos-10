import Lean

/-!
`kernel_rfl name : lhs = rhs` adds `theorem name : lhs = rhs := Eq.refl rhs` and leaves the reduction of `lhs` to
the KERNEL alone (the elaborator does not evaluate it first, as `decide`/`rfl` would). The statement is elaborated
normally; the kernel type-checks the proof term, so nothing is trusted beyond the kernel.
-/

open Lean Elab Command Meta

elab "kernel_rfl " n:ident " : " t:term : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  let type ← liftTermElabM do
    let e ← Term.elabTerm t (some (mkSort levelZero))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some (α, _, rhs) := type.eq? | throwError "kernel_rfl: expected an equation"
  let u ← liftTermElabM do
    let s ← inferType α
    match s with
    | .sort u => pure (u.dec.getD levelZero)
    | _ => throwError "kernel_rfl: unexpected type universe"
  let value := mkApp2 (mkConst ``Eq.refl [u.succ]) α rhs
  liftCoreM <| addDecl <| Declaration.thmDecl { name := declName, levelParams := [], type := type, value := value }
