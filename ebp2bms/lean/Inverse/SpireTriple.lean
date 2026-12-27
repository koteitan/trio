import Inverse.SpireGeneral

/-! # The first three columns of the finite staircase, including normalization -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Levels
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
variable {d : Nat} {c : Scope d} {a : Stage d}

def triple (d : Nat) : Mat := [(d,1,0),(d+1,2,0),(d+2,3,0)]
def peak := Low.part W3
def blocks (d n : Nat) := copies [(d+1,2,0)] 1 n

theorem triple_pre (d : Nat) : Prefix d (triple d) peak := by
  have hw : Word (d+1) [(d+1,2,0),(d+2,3,0)] (node 1 W3) :=
    ((Word.nil (d+3)).single 2).single 1
  have hr := read_word hw Levels.inner_ot
  refine ⟨fun hi => node_floor hr.shape.lower 0 hi,?_⟩
  intro M x h ho
  exact Deep.plain_cons hr h (r:=0) (c:=W3) Levels.normal ho

theorem blocks_word (d n : Nat) : Word (d+1) (blocks d n) (towerAt 0 n) := by
  have h : Span 1 (d+1) [(d+1,2,0)] (d+2) (node 1) := .start .nil
  simpa [blocks,show d+2-(d+1) = 1 by omega,towerAt] using h.iterate n

theorem triple_expand (B : Mat) (d n : Nat) :
    expand (B ++ triple d) n = B ++ (d,1,0)::blocks d n := by
  let A := B ++ [(d,1,0)]
  let N := A ++ [(d+1,2,0),(d+2,3,0)]
  have h1 : col N A.length = (d+1,2,0) := Blocks.col_right A [(d+1,2,0),(d+2,3,0)] 0
  have h2 : col N (A.length+1) = (d+2,3,0) := Blocks.col_right A [(d+1,2,0),(d+2,3,0)] 1
  have he : par N 0 (A.length+1) = some A.length := by
    rw [par0_spec,e0_of_col h1,e0_of_col h2]
    exact ⟨by omega,by omega,fun j hj hj' => by omega⟩
  have hp : par N 1 (A.length+1) = some A.length := by
    rw [par,he,climb,if_pos (by rw [e1_of_col h1,e1_of_col h2];decide)]
  have h : Span 1 (d+1) [(d+1,2,0)] (d+2) (node 1) := .start .nil
  have hh := expand_span h A
  rw [List.append_assoc,List.length_append] at hh
  simpa [A,triple,blocks,List.append_assoc,show d+2-(d+1)=1 by omega] using hh hp n

theorem triple_rows (d : Nat) : ExactRows d (triple d) peak := by
  refine ⟨node_cof (k:=0) (r:=0) le_rfl,?_⟩
  intro B n
  refine ⟨_,triple_expand B d n,?_⟩
  rw [show fs peak (natT n) = Low.part (towerAt 0 n) from node_fs le_rfl n]
  exact (finite_indices (blocks_word d n)).win

theorem universal_triple (d : Nat) : Universal d (triple d) peak :=
  ⟨triple_pre d,fun _ _ hc => (triple_rows d).win (triple_pre d) hc⟩

def top : trio.State := ⟨Canopy.roof.1 ++ base.part (triple 2),Locate.accepts_iff.mp (by decide)⟩
def value := base.val Inlay.arg peak

theorem closed_top : After.Closed Canopy.roof.1 top.1 (base.arg Inlay.arg peak) :=
  (universal_triple 2).win first base member Canopy.large.toBase le_rfl top.2 (by decide)

theorem top_tree : Tree top.1 value := closed_top.seed.tree

theorem top_range : Low.Range Witness.highM.1 top.1 :=
  Canopy.full_range.trans closed_top.range

theorem step_matrix (n : Nat) : expand top.1 n =
    base.leftM Canopy.roof.1 ++ (2,1,0)::blocks 2 n := by
  change expand (Canopy.roof.1 ++ base.part (triple 2)) _ = _
  rw [ctx,triple_expand]

theorem step_eval (n : Nat) : evaluate (expand top.1 n) = fs value (natT n) := by
  have hs : standard (expand top.1 n) := (trio.step top n).2
  have hf : fs value (natT n) = base.val Inlay.arg (Low.part (towerAt 0 n)) := by
    have he := (base.lim Inlay.arg (by decide : peak ≠ z) (triple_rows 2).1 n).2
    rw [show fs peak (natT n) = Low.part (towerAt 0 n) from node_fs le_rfl n] at he
    exact he
  have ho := (Normal.omega_ot top_tree.data.2.2.ot (by decide) n).1
  rw [hf] at ho ⊢
  rw [step_matrix,← ctx] at hs ⊢
  exact ((finite_indices (blocks_word 2 n)).win first base member Canopy.large.toBase
    le_rfl hs ho).seed.tree.eval

#print axioms universal_triple
#print axioms top_tree
#print axioms top_range
#print axioms step_eval
end Ytosk.Inverse.Spire
