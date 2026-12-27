import Inverse.VaultEcho
import Inverse.VaultFlightCut

/-! # Inversion and ranks through the second marked panel and its 420 -/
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
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_all (D : trio.State) (hd : ¬ TRIO.seqlex roof.1 D.1) : Correct D := by
  have h : rank D ≤ rank roof := Criterion.lex_le hd
  apply BMRank.of_tree
  rcases h.eq_or_lt with he|he
  · rw [Common.injective he];exact edge.start_tree.path _ rfl .refl
  exact edge.start_tree.path roof rfl (BMRank.rank_lt_iff.mp he).to_reflTransGen

theorem contains_high : segment.Inside Witness.highM :=
  (Locate.inside_rank _ _).mpr ((BMRank.le Flight.contains_high).trans ((Mirror.strictly_larger 0).1.le.trans (strictly_larger 0).1.le))

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof,edge.start_tree.eval];try rfl

set_option maxRecDepth 48000 in
set_option maxHeartbeats 32000000 in
theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

theorem onto {D : trio.State} (hd : ¬ TRIO.seqlex roof.1 D.1) :
    ∃ a, Locate.Hit a D :=
  Locate.roundTrip_iff.mp (endpoint.down ((segment.inside_iff contains_high D).mpr hd))

theorem locate_iff_rank (a : exbOT.State) (D : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 D.1) :
    Locate.run a.1 (Locate.budget D.1.length) = some D.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank (h.imp (domain a).mpr (segment.inside_iff contains_high D).mpr))

def path := Peak.path.take 40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
theorem route_checked : Search.route roof.1 ceiling SRO path = true := by decide

theorem exact (h : readTerm a.1 ≤ ceiling) : Search.Exact a := by
  let x : segment.terms.State := ⟨a,(domain a).mpr h⟩
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route roof.1 (evaluate roof.1) _ _ = true
    rw [roof,edge.start_tree.eval];exact route_checked
  obtain ⟨k,hk⟩ := (Search.traverse segment x contains_high .sro hc).2
  exact ⟨k,_,hk,segment.rank_of_run (segment.run_spec x)⟩

theorem cofinal (ha : readTerm a.1 ≤ ceiling)
    (hh : Locate.Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Locate.Hit b C ∧ Relation.ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((domain a).mpr ha) hh hr

#print axioms rank_all
#print axioms onto
#print axioms exact
#print axioms cofinal
#print axioms locate_iff_rank
end Echo
end Ytosk.Inverse.Vault.Replay

namespace Ytosk.Inverse.Index.Strip
open Forest (Earlier)
open Vault.Replay.Echo (roof ceiling edge)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def BeyondEcho := Bridge roof (layer 2) ceiling (point .row 2)

theorem echo_iff : First ↔ BeyondEcho := by
  rw [← first_iff,bridge_iff edge.lo (row 1) (by decide)]
  exact and_iff_right (edge.lo.tree_iff.mpr edge.start_tree)

theorem echo_partition : Earlier wall ↔ BeyondEcho ∧ ∀ n, Left n ∧ Right n := by
  rw [partition,echo_iff]

#print axioms echo_partition
end Ytosk.Inverse.Index.Strip

