import Inverse.LocateTest
import Inverse.FanCut

/-! # Nesting the entire certified interval an arbitrary number of times -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top F chunk push)
open Continuity Stack
open BMRank (rank)
variable {x : T}
open Trace (nest term)

namespace Fan

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem top_trace : Trace 0 Fan.summit.1 := by
  apply trace_of_path (P := chunk 0) (ns := [2,2,2,2,1,1,2,2,1,1]) (Trace.initial le_rfl)
  decide

theorem trace (k : Nat) (h : ¬ TRIO.seqlex Fan.summit.1 D.1) : Trace k D.1 :=
  (top_trace.mono (Nat.zero_le k)).down Fan.summit_tree
    ((Fan.segment.inside_iff Fan.contains_high D).mpr h)

theorem nest_run (h : ¬ TRIO.seqlex Fan.summit.1 D.1) (k n : Nat) :
    run (writeTerm (term k n (evaluate D.1))) (budget (n * Markers.width k + D.1.length)) =
    some (nest k n D.1) := by
  rw [← Trace.nest_size];exact (trace k h).nest_run n

theorem nest_inverse (h : readTerm a.1 ≤ Fan.ceiling) (hh : Hit a D) (k n : Nat) :
    run (writeTerm (term k n (readTerm a.1))) (budget (n * Markers.width k + D.1.length)) =
    some (nest k n D.1) := by
  have hd := (endpoint.iff_run ((Fan.domain a).mpr h)).mp hh
  rw [← val_unique (evaluate_val D.2.1 D.2.2) hh.sound]
  exact nest_run (Fan.run_iff.mp hd).2.2.1 k n

#print axioms top_trace
#print axioms nest_inverse
end Fan
end Ytosk.Inverse.Locate
