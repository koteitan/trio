import Inverse.VaultRegularBridge

/-! # Recheck the row-zero estimates with the local child order -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open Lean Meta

/-- Reuse the kernel proofs with one binder weakened from Good3 to Bridge.
Only three calls consume a child list comparison. They receive the explicit
parent and counted-child proofs. All other reads use just GoodOT. -/
def specialize (names : List Name) : MetaM Unit := do
  let mut done : NameMap Name := {}
  for name in names do
    let .thmInfo th ← getConstInfo name | throwError "expected theorem {name}"
    let target := `Ytosk.Inverse.Regularity.Localized ++ name
    forallTelescope th.type fun xs goal => do
      let mut env : NameMap Expr := {}
      for x in xs do
        env := env.insert (← x.fvarId!.getUserName) x
      let get := fun n => (env.find? n).get!
      let some idx ← xs.findIdxM? (fun x => do
        let t ← inferType x
        return t.isAppOf ``Good3 && (t.getAppArgs[0]!).isApp) |
        throwError "missing target for {name}"
      let old := xs[idx]!
      let args := (← inferType old).getAppArgs
      let mat := args[0]!
      let val := args[1]!
      let m := get `M
      let r := get `r
      let typ := mkApp4 (mkConst ``Bridge) m r mat val
      withLocalDeclD (← old.fvarId!.getUserName) typ fun H => do
        let ot := mkApp5 (mkConst ``Bridge.ot) m r mat val H
        let near := fun n => mkApp5 (mkConst n) m r (get `g) (get `hg) (get `hcnt)
        let code := th.value.beta xs
        let code := code.replace fun e => do
          guard e.isApp
          let f ← e.getAppFn.constName?
          let a := e.getAppArgs
          if f == ``Good3 && a.size == 2 &&
              (a[0]!.isAppOf ``TRIO.gexp || a[0]!.isAppOf ``Horizontal.copies) then
            return mkApp4 (mkConst ``Bridge) m r a[0]! a[1]!
          if a.back? == some old then
            if f == ``Good3.ot_o then return mkApp3 (mkConst ``GoodOT.ot_o) mat val ot
            if f == ``Good3.ot_v then return mkApp3 (mkConst ``GoodOT.ot_v) mat val ot
            if f == ``single_o then return mkApp4 (mkConst ``single_oT) mat val a[2]! ot
            if f == ``Horizontal.Local.decreasing then
              return mkApp5 (mkApp5 (mkConst ``orderAt) m r (get `g) (get `hp) (get `hc))
                mat a[1]! a[2]! a[4]! H
          if a.size == 5 && a[3]! == old then
            if f == ``cl_vals then return mkApp4 (near ``values) mat val a[2]! H
            if f == ``o_cl_eq then return mkApp4 (near ``equation) mat val a[2]! H
          none
        let body := (Thin.renameConstants done code).replaceFVar old H
        let ys := xs.set! idx H
        let type ← mkForallFVars ys goal
        let proof ← mkLambdaFVars ys body
        addDecl (.thmDecl {name := target, levelParams := th.levelParams, type, value := proof})
    done := done.insert name target


end Ytosk.Inverse.Regularity

