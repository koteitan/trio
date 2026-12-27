import Inverse.VaultThin

/-! # Rechecking the existing proofs with fewer assumptions

Only constants in the explicit substitution and theorem list are renamed.
Both type and proof are transformed. Each result is a new theorem submitted to
Lean's kernel. A reference to a stronger field fails to typecheck.
-/
namespace Ytosk.Inverse.Thin
open Lean V3Main

def substitutions : NameMap Name := Id.run do
  let mut m := ({} : NameMap Name)
  for (n,t) in [(``Inv3W,``Basic),(``StepCtx3,``Context),(``StepCtx3.drop,``Context.drop),
      (``DropV3,``Erased),(``t2_drop_ctxV3,``erase),(``PO,``OutLe),(``PV2,``SubLe)] do
    m := m.insert n t
  for f in [`r0p,`z2,`sd,`z1,`uat,`uab,`r12,`be,`r01,`e00,`cons,`good,`rank] do
    m := m.insert (``Inv3W ++ f) (``Basic ++ f)
  return m

def renameConstants (m : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (m.find? n).map fun t => .const t us
    | _ => none

def replay (names : List Name) (start : NameMap Name := substitutions) : CoreM Unit := do
  let mut m := start
  for n in names do
    let target := `Ytosk.Inverse.Thin.Proved ++ n
    unless (← getEnv).contains target do
      let .thmInfo th ← getConstInfo n | throwError "{n} is not a theorem"
      let typ := renameConstants m th.type
      let proof := renameConstants m th.value
      addDecl (.thmDecl {name := target, levelParams := th.levelParams, type := typ, value := proof})
    m := m.insert n target

end Ytosk.Inverse.Thin
