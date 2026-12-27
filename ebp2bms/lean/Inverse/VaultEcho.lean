import Inverse.VaultPanel
import Inverse.VaultMirror

/-! # The first diagonal step in the second marked panel -/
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

namespace Echo
def piece (d : Nat) := panel (d+1) [(d+2,2,0)]
def columns := attach (fun _ => []) piece
def arg := node 1 (node 0 (Row.peak z))
def tailM := panel 1 (columns 1)

theorem standard_at (k : Nat) : standard ((A k).1 ++ tailM) := by
  have h := Mirror.end_path (middle k (first_leg (after_stem k)))
  rw [List.append_assoc] at h
  exact h

theorem entry : Entry piece (node 0 (Row.peak z)) := by
  have h := Pocket.Panel.first Pocket.entrance (fun _ => trivial)
  refine Pocket.create (U:=fun _ => []) (V:=piece) (v:=z)
    (fun i => Row.panel_pre (Row.leaf _)) ?_ (fun i => h.holds _) Entry.empty (by decide)
  intro i
  exact h.row.shift_panel (i+1)

theorem row : Row columns arg := entry.insert zero

theorem edge : Extension columns arg :=
  ⟨row,Locate.accepts_iff.mp (by decide),standard_at,by decide⟩

def roof := edge.start
def ceiling := edge.initial
def segment := edge.start_tree.cut

theorem formula : ceiling =
    psi z (app Inlay.arg (psi one (app Inlay.stop (psi two (psi one (app Inlay.stop (Om two)) z) z)) z)) z := rfl

theorem strictly_larger (k : Nat) :
    rank Mirror.roof < rank roof ∧ rank (Mirror.edge.endpoint k) < rank (edge.endpoint k) := by
  refine ⟨Peel.lex.mpr (Search.lex_iff.mp (by decide)),Peel.lex.mpr ?_⟩
  change TRIO.seqlex ((A k).1 ++ Mirror.tailM) ((A k).1 ++ tailM)
  rw [TRIO.seqlex_append_cancel]
  exact Search.lex_iff.mp (by decide)

theorem full : Complete ↔ Gap roof ceiling 0 ∧
    ∀ k, Gap (edge.endpoint k) (edge.term k) (k+1) := edge.criterion (by decide)

#print axioms row
#print axioms full
end Echo
end Ytosk.Inverse.Vault.Replay
