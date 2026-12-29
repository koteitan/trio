import Inverse.VaultReturnLayerRun

/-! # Structural frame for descent below a stable nested index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


namespace Layered
abbrev HeartGap (M : Mat) (x a _r u : Nat) := LayerGap M x a u

theorem HeartGap.size {M : Mat} {x a r u : Nat} (g : HeartGap M x a r u) : a+u < M.length := g.room

theorem high_ancestor (g : HeartGap M x a r u) (lt : m < u)
    (path : Anc0 M (a+m) (a+u)) : Anc0 M (x+m) (x+u) := g.pull lt path

structure StableFrame (M : Mat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  left : x+m ∈ children M x
  right : a+m ∈ CL M a
  offset : entry M 1 a = entry M 1 x + r
  active : Anc0 M x (x+u)
  source : HighBranch M x (x+u-1)
  target : HighBranch M a (a+u-1)
  link : Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  lt : (valuation (M.take b)).v x < (valuation M).v a
  seen : CL (M.take (x+u)) (x+m) ≠ []
  first : ¬ Outrun (kids (M.take (a+u)) (a+m)) (kids (M.take b) (x+m))
  second : ¬ Outrun (kids (M.take b) (x+m)) (kids M (a+m))


end Layered

theorem InnerSlot.frame (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (st : StableSlot M x b i k a u m) :
    Layered.StableFrame M x b a (entry M 1 a - entry M 1 x) u m := by
  have := v.before
  have := start.before
  have := start.len
  have := slot.inside
  have := v.long
  have hl := start.size
  have al := gap.room
  have hr := (last.path.move last.toVisit).rank.trans_lt small
  have ch := slot.children.1
  obtain ⟨mid,top⟩ := start.left.high _ ch (by omega)
  have step := (v.maps H.std hv h small start.toInnerStart len last v.long le_rfl).2
  have map := start.structural v.long len step
  rw [← start.same] at map
  have strict := (last.path.absorbs H h hh prev small start.bot).2.1.trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' ((h.rank _ last.size).1.trans hr))
  have ord : entry M 1 x ≤ entry M 1 a := gap.mid 0 (by omega)
  refine ⟨gap,by omega,by omega,hl,slot.inside,ch,slot.second,by omega,
    anc_between start.active _ (by omega) (by omega),
    ⟨anc_between start.left.path _ (by omega) (by omega),fun _ e l => start.left.high _ e (by omega)⟩,
    v.target,map,start.same.trans_lt strict,st.left,?_,?_⟩
  · have l := Sibling.take (i:=b) H.std
    have r' := Sibling.take (i:=a+u) H.std
    have len : x+m < (M.take (b)).length := by rw [List.length_take];omega
    have len' : a+m < (M.take (a+u)).length := by rw [List.length_take];omega
    obtain ⟨mid',top'⟩ := v.target.high _ (cl_mem_children slot.second) (by omega)
    apply no_outrun_below (cl_vals (consistent r'.1 r'.2) (hv _ al).1.1 len')
      (cl_vals (consistent l.1 l.2) (hv _ hl).1.1 len) _
      (prior_raised_row H hv ht al (cl_mem_children slot.second) (by omega) top')
    have bound := slot.low
    have same := (index_fixed H.std hv al.le st.right).symm.trans st.target
    rw [slot.term,o_cl_eq (consistent l.1 l.2) (hv _ hl).1.1 len,
      o_cl_eq (consistent r'.1 r'.2) (hv _ al).1.1 len',← same] at bound
    exact le_of_not_gt (fun h' => bound.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))
  · have l := Sibling.take (i:=b) H.std
    have len : x+m < (M.take (b)).length := by rw [List.length_take];omega
    have sm := (rank_at_child h slot.second).trans hr
    have len' := (mem_children (cl_mem_children slot.second)).2
    apply no_outrun_below (cl_vals (consistent l.1 l.2) (hv _ hl).1.1 len)
      (earlier_row h hh len' sm) _ (prior_raised_row H hv ht hl ch (by omega) top)
    have bound := slot.high
    rw [slot.term,o_cl_eq (consistent l.1 l.2) (hv _ hl).1.1 len,
      (output h hh len' sm).1,st.target] at bound
    exact le_of_not_gt (fun h' => bound.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))



namespace LayerTransport
open Lean

private def source := `Ytosk.Inverse.Extension.Walk.Ranked.Cut
private def dest := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.Layered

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
  let branch := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.BranchMap
  let newName := if branch.isPrefixOf n then n.replacePrefix source (source ++ `Structural)
    else n.replacePrefix source dest
  if env.contains newName then
    modify (·.insert n newName)
    return
  if branch.isPrefixOf n then return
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

end LayerTransport


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| LayerTransport.recheck [``BranchBounds.row, ``BranchBounds.equal_index,
    ``PastNode.output_step, ``PastNode.strict_output, ``PastNode.last_grand]


#print axioms InnerSlot.frame
#print axioms Layered.PastNode.output_step
#print axioms Layered.PastNode.strict_output
#print axioms Layered.PastNode.last_grand
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
