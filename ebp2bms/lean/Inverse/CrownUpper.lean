import Inverse.CrownStage

/-! # An additional normalized staircase above the limit -/
namespace Ytosk.Inverse.Crown.Upper
open T Forest Graft Levels
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (initial)
variable {M : Mat} {x : T}

def val (x : T) := initial.val Inlay.arg (Low.part (app Lift.W x))

theorem tree (h : Spire.Universal 3 M x) (hs : standard (Crown.top.1 ++ M))
    (ho : isOT (val x) = true) : Tree (Crown.top.1 ++ M) (val x) := by
  change standard (Canopy.roof.1 ++ initial.fixed ++ limitM ++ M) at hs
  change Tree (Canopy.roof.1 ++ initial.fixed ++ limitM ++ M) _
  rw [List.append_assoc,List.append_assoc] at hs ⊢
  exact (extend h initial initial_large Canopy.large.toBase le_rfl hs ho).seed.tree

def top : trio.State := ⟨Crown.top.1 ++ Spire.triple 3,Locate.accepts_iff.mp (by decide)⟩
def value := val Spire.peak

theorem top_tree : Tree top.1 value := tree (Spire.universal_triple 3) top.2 (by decide)

theorem step_matrix (n : Nat) : expand top.1 n = Crown.top.1 ++ (3,1,0)::Spire.blocks 3 n :=
  Spire.triple_expand _ 3 n

theorem step_eval (n : Nat) : evaluate (expand top.1 n) = fs value (natT n) := by
  have hs : standard (expand top.1 n) := (trio.step top n).2
  have hf : fs value (natT n) = val (Low.part (towerAt 0 n)) := by
    have hn : Spire.peak ≠ z := by decide
    have hc := (Spire.triple_rows 3).1
    have hu : cof (app Lift.W Spire.peak) = .omega := by rw [cof_app _ hn,hc]
    have hh := Normal.omega_psi one hu n
    rw [fs_app _ hn,show fs Spire.peak (natT n) = Low.part (towerAt 0 n)
      from node_fs le_rfl n] at hh
    have he := (initial.val_lim Inlay.arg
      (by decide : Low.part (app Lift.W Spire.peak) ≠ z) hh.1 n).2
    rw [Low.part,hh.2] at he
    exact he
  have ho := (Normal.omega_ot top_tree.data.2.2.ot (by decide) n).1
  rw [hf] at ho ⊢
  rw [step_matrix] at hs ⊢
  exact (tree (Spire.finite_indices (Spire.blocks_word 3 n)) hs ho).eval

#print axioms tree
#print axioms top_tree
#print axioms step_eval
end Ytosk.Inverse.Crown.Upper

