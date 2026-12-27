import Inverse.VaultAgain
import Inverse.VaultFlight

/-! # A second occurrence of the whole marked panel in the entry -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Mirror
def columns := attach (fun _ => []) Pocket.again
def arg := node 1 Inlay.slot
def tailM := panel 1 (columns 1)
def rise := fixed 1 ++ [(2,2,0),(3,2,0)]

theorem rise_std (h : standard (P ++ baseM ++ payload)) : standard (P ++ rise) := by
  rw [List.append_assoc] at h
  exact follow_std (M:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,1)])
    (N:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,0),(4,1,0),(1,2,0),(2,2,0)])
    (P:=P) (L:=secondPath.take 14) h (by decide)

theorem end_path (h : standard (P ++ baseM ++ payload)) :
    standard (P ++ tailM ++ [(4,2,0)]) := by
  have hh := rise_std h
  rw [List.append_assoc]
  exact follow_std (M:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,0),(4,1,0),(1,2,0),(2,2,0)])
    (N:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,0),(4,1,0),(1,2,0),(2,1,0),(3,2,1),
      (4,2,0),(4,0,0),(5,1,1),(6,1,0),(6,1,0),(3,2,0)])
    (P:=P) (L:=[(2,16)]) hh (by decide)

theorem standard_at (k : Nat) : standard ((A k).1 ++ tailM) := by
  have hh := end_path (middle k (first_leg (after_stem k)))
  simpa only [List.take_left] using Sibling.take (i:=((A k).1 ++ tailM).length) hh

theorem row : Row columns arg :=
  (Pocket.add_fixed Entry.empty (by decide)).insert zero

theorem edge : Extension columns arg :=
  ⟨row,Locate.accepts_iff.mp (by decide),standard_at,by decide⟩

def roof := edge.start
def ceiling := edge.initial
def segment := edge.start_tree.cut

theorem formula : ceiling =
    psi z (app Inlay.arg (psi one (app Inlay.stop (psi two (psi one Inlay.stop z) z)) z)) z := rfl

theorem strictly_larger (k : Nat) :
    rank Flight.roof < rank roof ∧ rank (Flight.edge.endpoint k) < rank (edge.endpoint k) := by
  refine ⟨Peel.lex.mpr (Search.lex_iff.mp (by decide)),Peel.lex.mpr ?_⟩
  change TRIO.seqlex ((A k).1 ++ Flight.tailM) ((A k).1 ++ tailM)
  rw [TRIO.seqlex_append_cancel]
  exact Search.lex_iff.mp (by decide)

theorem full : Complete ↔ Gap roof ceiling 0 ∧
    ∀ k, Gap (edge.endpoint k) (edge.term k) (k+1) := edge.criterion (by decide)

#print axioms row
#print axioms full
end Mirror
end Ytosk.Inverse.Vault.Replay

