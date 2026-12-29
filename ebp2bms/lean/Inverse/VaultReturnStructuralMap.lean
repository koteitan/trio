import Inverse.VaultReturnLayerUpgrade

/-! # Branch comparison requires only the structural part of a copy -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Structural

structure BranchMap (P N : Mat) (i d : Nat) (_V _U : T) : Prop where
  size : N.length = P.length+d
  kids : ∀ x, i < x → x < P.length → children N (x+d) = (children P x).map (· + d)
  cl : ∀ x, i < x → x < P.length → CL N (x+d) = (CL P x).map (· + d)
  bump : ∀ x, i < x → x < P.length → ∀ k ∈ children P x, col P k = Ytosk.bump P x →
    col N (k+d) = Ytosk.bump N (x+d)
  jump : ∀ x, i < x → x < P.length → ∀ k, i ≤ k → upg P x = some k → upg N (x+d) = some (k+d)
  pos : ∀ x, i < x → x < P.length → entry P 1 x ≠ 0 → entry N 1 (x+d) ≠ 0
  bot : ∀ x, i < x → x < P.length → entry N 2 (x+d) = entry P 2 x


structure BranchExit (M : Mat) (i d c : Nat) : Prop where
  child : d ∈ children M i
  path : Anc0 M d c
  next : c+1 ∈ children M i

theorem BranchExit.bounded (f : BranchExit M i d c) (_hl : c+1 < M.length)
    (path : Anc0 M d k) : k ≤ c := by
  by_contra! lt
  have := f.path.le
  exact not_anc_sib f.child f.next (by omega) (anc_between path _ (by omega) lt)

structure BranchBound (N M : Mat) (x i c d : Nat) : Prop where
  left : standard N
  valid : Prior N
  good : Good3 N (valuation N)
  right : standard M
  prior : Prior M
  exit : BranchExit N x i c
  room : c+1 < N.length
  len : c+1+d < M.length
  link : BranchMap (N.take (c+1)) (M.take (c+1+d)) x d ((valuation N).v x) ((valuation M).v (x+d))
  equal : (valuation (N.take (c+1))).v x = (valuation N).v x
  mono : (valuation N).v x ≤ (valuation M).v (x+d)
  low : (valuation N).v c ≤ (valuation M).v (c+d)
  still : ∀ j, Anc0 N i j → TNB N j →
    ((valuation (N.take (c+1))).o j = (valuation N).o j →
      (valuation (M.take (c+1+d))).o (j+d) = (valuation N).o j) ∧
    ((valuation (N.take (c+1))).v j = (valuation N).v j →
      (valuation (M.take (c+1+d))).v (j+d) = (valuation N).v j)
  rise : ∀ j k, Anc0 N i j → j < k → k ≤ c → par N 0 k = some j → entry N 1 j < entry N 1 k →
    entry M 1 (j+d) < entry M 1 (k+d)



end Structural

namespace StructuralTransport
open Lean

private def source := `Ytosk.Inverse.Extension.Walk.Ranked.Cut
private def dest := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.Structural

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

end StructuralTransport

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| StructuralTransport.recheck [``BranchMap.blocks_eq, ``BranchBound.compare]

variable {V U : T}

theorem LayerRows.structural (v : Layer M x y u) (f : LayerRows M x y u) :
    Structural.BranchMap (M.take (x+u)) (M.take (y+u)) x (y-x) V U := by
  have := v.size
  have := v.before
  refine ⟨by rw [List.length_take,List.length_take];omega,?_,?_,?_,?_,?_,?_⟩ <;>
    intro c lt len <;> rw [List.length_take] at len
  · exact f.tree _ lt.le (by omega)
  · exact f.keys _ lt.le (by omega)
  · exact f.bump _ lt.le (by omega)
  · exact f.jump _ lt (by omega)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega),show x+j+(y-x)=y+j by omega]
    have := v.mid j (by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [entry_take M 2 (by omega),entry_take M 2 (by omega),show x+j+(y-x)=y+j by omega]
  exact v.bot j (by omega)

theorem Structural.BranchMap.next {N R : Mat} {W : T}
    (f : Structural.BranchMap M N i d V U) (g : BranchMap N R (i+d) j U W) :
    Structural.BranchMap M R i (d+j) V W := by
  have := f.size
  refine ⟨by rw [g.size,f.size,Nat.add_assoc],?_,?_,?_,?_,?_,?_⟩ <;>
    intro x hx hl <;> rw [← Nat.add_assoc]
  · rw [g.kids _ (by omega) (by omega),f.kids x hx hl,List.map_map]
    simp only [Function.comp_def,Nat.add_assoc]
  · rw [g.cl _ (by omega) (by omega),f.cl x hx hl,List.map_map]
    simp only [Function.comp_def,Nat.add_assoc]
  · intro k hk eq
    rw [← Nat.add_assoc]
    exact g.bump _ (by omega) (by omega) _ (by rw [f.kids x hx hl];exact List.mem_map_of_mem hk)
      (f.bump x hx hl k hk eq)
  · intro k hk eq
    rw [← Nat.add_assoc]
    exact g.jump _ (by omega) (by omega) _ (by omega) (f.jump x hx hl k hk eq)
  · exact fun pos => g.pos _ (by omega) (by omega) (f.pos x hx hl pos)
  · rw [g.bot _ (by omega) (by omega),f.bot x hx hl]



#print axioms Structural.BranchMap.blocks_eq
#print axioms Structural.BranchBound.compare
#print axioms Structural.BranchMap.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
