import Inverse.VaultEntry

/-! # Any certified countable argument under 220, at every depth -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

open Groups (lift_shift)
open BMRank (rank)

def unit (M : Mat) (d : Nat) := (d+1,2,0)::liftBy (d+2) M
def pushM (S : Nat → Mat) (M : Mat) (d : Nat) := S d ++ unit M d

theorem add_tree (ht : Tree D.1 x) (h : Row S u) :
    Row (pushM S D.1) (app u (node 1 x)) :=
  Entry.empty.add_tree (D:=D) ht h

/-- Any finite sequence of previously certified payloads may precede the next node. -/
theorem many_trees (ht : Tree D.1 x) (h : Row S u) (n : Nat) :
    Row (times S (unit D.1) n) (app u (mulT (node 1 x) n)) :=
  h.iterateRows (fun g => add_tree (D:=D) ht g) n

#print axioms many_trees
end Row
end Ytosk.Inverse.Vault
