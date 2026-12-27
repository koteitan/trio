import Inverse.VaultInfinite

/-! # A normalized 310 420 530 block inside an arbitrary entry -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)
open Spire (Single Path)
set_option maxHeartbeats 3500000
namespace Entry
variable {V : Nat → Mat}

open Spire (triple triple_pre blocks blocks_word peak)

theorem triple_rows (d : Nat) : ExactRows d (triple (d+1)) peak := by
  refine ⟨node_cof (k:=0) (r:=0) le_rfl,?_⟩
  intro B n
  refine ⟨_,Spire.triple_expand B _ n,?_⟩
  rw [show fs peak (natT n) = Low.part (towerAt 0 n) from node_fs le_rfl n]
  exact all_indices _ (.mk (blocks_word (d+1) n))

theorem add_triple (g : Entry U v) :
    Entry (join U (fun i => triple (i+1))) (app v peak) := by
  refine create (fun i => triple_pre _) ?_ ?_ g
  · intro i
    simp [triple,lift_shift,TRIO.shiftr01]
  intro i c hc
  exact fun {_ _} s hb hs ho => (triple_rows i).win (triple_pre _) hc s hb hs ho

def towers (n i : Nat) := (i+1,1,0)::blocks (i+1) n
theorem add_tower (g : Entry U v) (n : Nat) :
    Entry (join U (towers n)) (app v (node 0 (towerAt 0 n))) := by
  apply forest (V:=fun i => blocks (i+1) n) (fun i => blocks_word _ _) _ g
  intro i
  simp [blocks,copies,lift_shift,TRIO.shiftr01,List.map_flatMap,Nat.add_right_comm]

#print axioms add_tower
#print axioms add_triple
end Entry
end Ytosk.Inverse.Vault

