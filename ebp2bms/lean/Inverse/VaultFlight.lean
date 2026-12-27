import Inverse.VaultSummit
import Inverse.VaultNormalize

/-! # The limit of all finite staircases in the 310 position at every SRO height -/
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

namespace Flight

def columns := attach (fun _ => []) (Pocket.pair)
def arg := node 1 Crown.peak
def tailM := panel 1 (columns 1)

theorem end_path (h : standard (P ++ baseM ++ payload)) : standard (P ++ tailM) := by
  rw [List.append_assoc] at h
  exact follow_std (M:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,1)])
    (N:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,0),(4,1,0),(1,2,0),(2,1,0),(3,2,1)])
    (P:=P) (L:=secondPath.take 15) h (by decide)

theorem standard_at (k : Nat) : standard ((A k).1 ++ tailM) :=
  end_path (middle k (first_leg (after_stem k)))

theorem edge : Extension columns arg :=
  ⟨(Pocket.add_pair Entry.empty (by decide)).insert zero,Locate.accepts_iff.mp (by decide),standard_at,by decide⟩

def roof := edge.start
def ceiling := edge.initial
def segment := edge.start_tree.cut

theorem formula : ceiling =
    psi z (app Inlay.arg (psi one (app Inlay.stop (psi two (psi one Lift.W z) z)) z)) z := rfl

theorem eval (k : Nat) : evaluate ((A k).1 ++ tailM) =
    psi z (app (tw one (k+2)) (psi one (app Inlay.stop (psi two (psi one Lift.W z) z)) z)) z :=
  edge.eval k

theorem strictly_larger (k : Nat) :
    rank Summit.roof < rank roof ∧ rank (Summit.edge.endpoint k) < rank (edge.endpoint k) := by
  refine ⟨Peel.lex.mpr (Search.lex_iff.mp (by decide)),Peel.lex.mpr ?_⟩
  change TRIO.seqlex ((A k).1 ++ Summit.tailM) ((A k).1 ++ tailM)
  rw [TRIO.seqlex_append_cancel]
  exact Search.lex_iff.mp (by decide)

theorem through_marker (ih : Earlier (A k)) (h : ¬ TRIO.seqlex ((A k).1 ++ tailM) D.1) : Correct D :=
  edge.up_to ih (Criterion.lex_le h)

theorem no_first_failure (k : Nat) : Earlier (edge.endpoint k) ↔ Earlier (A k) :=
  ⟨fun h B hb => h B (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans (edge.lower_rank k))),
    fun h => (edge.hi h).tree_iff.mpr (edge.reaches h).seed.tree⟩

theorem full : Complete ↔ Gap roof ceiling 0 ∧
    ∀ k, Gap (edge.endpoint k) (edge.term k) (k+1) := edge.criterion (by decide)

theorem unbounded_both (D : trio.State) (a : exbOT.State) :
    ∃ k, TRIO.seqlex D.1 ((A k).1 ++ tailM) ∧ readTerm a.1 < evaluate ((A k).1 ++ tailM) := by
  obtain ⟨i,hi⟩ := unbounded D
  obtain ⟨j,hj⟩ := Common.above_term a
  have hm : StrictMono (fun n => rank (A n)) :=
    strictMono_nat_of_lt_succ (fun n => (edge.lower_rank n).trans (edge.before n))
  have ht : StrictMono Markers.top :=
    strictMono_nat_of_lt_succ (fun n => (edge.left n).trans (edge.right n))
  have hh : readTerm a.1 < Markers.top j := by
    change Term.val a.1 < BMRank.value (Markers.top j) at hj
    rw [← write_read a.1] at hj
    exact (BMRank.value_lt ((read_ot _).mpr a.2.1) (Markers.top_ot j)).mp hj
  refine ⟨max i j,Peel.lex.mp ((hi.trans (hm.monotone (le_max_left _ _))).trans_lt
    (edge.lower_rank _)),?_⟩
  exact ((hh.trans_le (ht.monotone (le_max_right _ _))).trans (edge.left _)).trans_eq
    (edge.eval _).symm

#print axioms through_marker
#print axioms eval
#print axioms unbounded_both
#print axioms full
end Flight
end Ytosk.Inverse.Vault.Replay
