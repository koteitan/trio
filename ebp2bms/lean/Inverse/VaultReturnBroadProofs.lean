import Inverse.VaultReturnBroadRoute
import Lean

/-! # Recheck existing proof terms for the larger class of comparison routes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Broad

def BelowRank (M : Mat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {d j t}, Chain M d j t → Inside M d j t rk r

structure Stage (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (d j t s : Nat) (call : Bool) : Prop where
  window : Chain M d j t
  within : s < t
  small : rk call (j+s) < rk true n
  prior : Before M p rk (rk call (j+s))
  lower : BelowRank M rk (rk call (j+s))

structure BumpAt (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (y : Nat) : Prop where
  positive : entry M 1 y ≠ 0
  bottom : entry M 2 y = 1
  small : rk false y < rk true n
  prior : Before M p rk (rk false y)
  lower : BelowRank M rk (rk false y)

structure Fence (M : Mat) (d j t s r : Nat) : Prop where
  window : Chain M d j t
  rise : RaisedAt M d j t s (d+r+1)
  jump : upg M (d+r) = some (d+r+1)

def Sharp (M : Mat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {d j t s}, Chain M d j t → s < t → rk true (j+s) < r →
    entry M 2 (j+s) = 0 → Anc0 M (d+s) (d+t) →
    (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s)

structure LowFrame (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m : Nat) : Prop
    extends MatchedIndex M rk x b a u m where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  source : HighBranch M x (b-1)
  target : HighBranch M a (a+u-1)
  guard : GuardTransfer M x a
  rank : BumpAt M p n rk (a+m)
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  base : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a)

structure LowCut (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m l : Nat) : Prop where
  frame : LowFrame M p n rk x b a r u m
  witness : LowWitness M rk x b a u m l
  same : Aligned M (x+l) (a+l) (u-l)
  sync : Synced M (x+l) (a+l) (u-l)
  active : Anc0 M (x+l) (x+u) →
    ReturnGap M (x+l) (a+l) (u-l) ∧ ¬ Route M (x+l) (a+l) (u-l)

end Broad

/- The two inductions differ only at the constructors of Route. Reuse the
proofs above those constructors, changing the names of the affected constants.
Each new declaration is typechecked by the kernel with its translated type
and body. Only ordinary theorems and definitions may be copied. Inductives
and their basic lemmas are supplied explicitly in Broad. -/
namespace Transport
open Lean

private def source := `Ytosk.Inverse.Extension.Walk.Ranked.Cut
private def dest := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.Broad

private partial def renameIn (used : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (used.find? n).map fun m => .const m us
    | .proj n i v => (used.find? n).map fun m => .proj m i (renameIn used v)
    | _ => none

private partial def visit (env : Environment) (first : ModuleIdx) (n : Name) :
    StateRefT (NameMap Name) CoreM Unit := do
  unless source.isPrefixOf n && !dest.isPrefixOf n do return
  if (← get).contains n then return
  let some idx := env.getModuleIdxFor? n | return
  if idx.toNat < first.toNat then return
  let newName := n.replacePrefix source dest
  if env.contains newName then
    modify (·.insert n newName)
    return
  let some v := env.find? n | throwError "Unknown declaration {n}"
  let some body := v.value? (allowOpaque := true) | return
  for ref in v.type.getUsedConstants ++ body.getUsedConstants do
    visit env first ref
  let used ← get
  let ty := renameIn used v.type
  let proof := renameIn used body
  if ty == v.type && proof == body then
    modify (·.insert n n)
    return
  let decl ← match v with
    | .thmInfo t => pure <| Declaration.thmDecl { t with name := newName, type := ty, value := proof, all := [newName] }
    | .defnInfo d => pure <| Declaration.defnDecl { d with name := newName, type := ty, value := proof, all := [newName] }
    | _ => throwError "Cannot transport {n}"
  liftM (Lean.addDecl decl)
  modify (·.insert n newName)

def recheck (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let some first := env.getModuleIdx? `Inverse.VaultReturnChain | throwError "Missing Chain module"
  let _ ← (roots.forM (visit env first)).run {}
  for n in roots do
    let target := n.replacePrefix source dest
    unless (← getEnv).contains target do throwError "No proof produced for {target}"

end Transport


end Ytosk.Inverse.Extension.Walk.Ranked.Cut
