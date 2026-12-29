import Inverse.VaultReturnOutputPair

/-! # Track active comparisons through any number of high children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

namespace ActivePath

/-- An upgrade to an earlier branch on the path cannot reverse the index comparison. -/
def Protected (M : Mat) (x b a u l : Nat) :=
  ∀ v, l ≤ v → v < u → Anc0 M (x+l) (x+v+1) → entry M 2 (x+v) = 0 →
    ∀ k p, upg M (a+v) = some k → par M 1 (a+v) = some p → p < a+l →
      p ≤ a ∨ (valuation M).v (a+v) ≤ (valuation (M.take b)).v (x+v)

structure ZeroAbove (M : Mat) (x i : Nat) : Prop where
  guard : TRIO.le1 M x i
  high : entry M 1 x < entry M 1 i
  zero : entry M 2 i = 0

theorem ZeroAbove.here (f : ZeroAbove M x i) : entry M 2 i = 0 := f.zero

structure ZeroBridge (M : Mat) (x b a i j : Nat) : Prop where
  left : ZeroAbove M x i
  right : ZeroAbove M a j
  offset : entry M 1 i + entry M 1 a = entry M 1 j + entry M 1 x
  copy : ∀ d, TRIO.le1 M d i → entry M 1 x < entry M 1 d →
    ∃ k, TRIO.le1 M k j ∧ entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x ∧
      (valuation (M.take b)).v d = (valuation M).v k


theorem ZeroBridge.same (w : ZeroBridge M x b a i j) :
    (valuation (M.take b)).v i = (valuation M).v j := by
  obtain ⟨k,gd,mid,eq⟩ := w.copy i (le1_self w.left.guard.2.1) w.left.high
  have := w.offset
  obtain rfl : k = j := by
    by_contra ne
    have := (le1_window gd.2.1 (row_one gd)).mp gd j (row_one gd) (.refl _) (Ne.symm ne)
    omega
  exact eq


structure ZeroTrack (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l : Nat) : Prop where
  path : Anc0 M (x+m) (x+l)
  old : l < u
  smaller : rk true (a+l) < rk true a
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  left : ZeroAbove M x (x+l)
  right : ZeroAbove M a (a+l)
  mem : ∃ q, x+l ∈ CL (M.take b) q
  active : Anc0 M (x+l) (x+u)
  protectedPath : Protected M x b a u l

structure ZeroNode (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends ZeroTrack M rk x b i a u m z' where
  bridge : ZeroBridge M x b a (x+z') (a+z')

structure AllRaised (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends ZeroNode M rk x b i a u m l z' where
  more : z'+1 < u
  on : Anc0 M (x+z') (x+z'+1)
  target : ZeroBridge M x b a (x+z') (a+z')
  all : ∀ e ∈ children M (x+z'), e < x+u →
    entry M 1 e = entry M 1 (x+z')+1 ∧ entry M 2 e = 1


end ActivePath

namespace ActivePathTransport
open Lean

private def source := `Ytosk.Inverse.Extension.Walk.Ranked.Cut
private def dest := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.ActivePath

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
  let some first := env.getModuleIdx? `Inverse.VaultReturnZeroBridge | throwError "Missing ZeroBridge module"
  let _ ← (roots.forM (visit env first)).run {}
  for n in roots do
    let target := n.replacePrefix source dest
    unless (← getEnv).contains target do throwError "No proof produced for {target}"

end ActivePathTransport


#print axioms ActivePath.ZeroBridge.same
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
