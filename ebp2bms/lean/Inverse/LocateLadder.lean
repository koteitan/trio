import Inverse.LocateMarkerSteps

/-! # Closure under iterated F at nondecreasing levels -/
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
def bracket (x : T) (n : Nat) := readTerm ((writeTerm x).fs (Term.numeral n))

theorem bracket_eq (hc : cof (readTerm a.1) = .omega) (n : Nat) :
    bracket (readTerm a.1) n = readTerm (exbOT.step a n).1 := by
  have hd := Fan.dom_limit ((read_ot _).mpr a.2.1) ((read_lt _ _).mpr a.2.2) hc
  rw [write_read] at hd
  change bracket _ _ = readTerm (Term.fs a.1 (Term.idx _ _))
  rw [bracket,write_read,Term.idx,hd,if_neg (by decide)]

/-- At every level we carry the actual inverse images of both fundamental sequences. -/
structure Ladder (k : Nat) (M : Mat) : Prop where
  trace : Trace k M
  moves : Third.Moves M
  limit : cof (evaluate M) = .omega
  fixed : q (evaluate M) = evaluate M
  input : ∀ n, ∃ N, Trace k N ∧ evaluate N = bracket (evaluate M) n ∧ q (evaluate N) = evaluate N
  output : ∀ n, Trace k (expand M n)

namespace Ladder

theorem mono (h : Ladder k M) (hj : k ≤ j) : Ladder j M := by
  refine ⟨h.trace.mono hj,h.moves,h.limit,h.fixed,?_,fun n => (h.output n).mono hj⟩
  intro n
  obtain ⟨N,hn,he,hf⟩ := h.input n
  exact ⟨N,hn.mono hj,he,hf⟩

theorem closed (h : Ladder k D.1) (hh : Hit a D) : Closed a D := by
  have he := val_unique (evaluate_val D.2.1 D.2.2) hh.sound
  have hc := h.limit
  rw [he] at hc
  constructor
  · rintro _ ⟨_,n,rfl⟩
    obtain ⟨N,hn,hN,_⟩ := h.input n
    rw [he,bracket_eq hc] at hN
    refine ⟨⟨_,hn.line.last.std⟩,?_⟩
    unfold Hit;rw [← hN];exact hn.found
  rintro _ ⟨_,n,rfl⟩
  exact roundTrip_iff.mp (h.output n).round

theorem forward (h : Ladder k M) : evaluate (push k M) = F k (evaluate M) :=
  (h.trace.value h.trace.lift.line.last.std).trans (congrArg (F k) h.fixed)

theorem pos (hf : q x = x) : one ≤ x := by
  apply one_le_of_ne_z
  rintro rfl;contradiction

theorem lift (h : Ladder k M) : Ladder k (push k M) := by
  have ht := h.trace.lift
  have hd := Fan.dom_limit h.trace.line.last.values.ot (countable h.trace.line.bound) h.limit
  refine ⟨ht,?_,?_,?_,?_,?_⟩
  · exact (((h.moves.graft_step (P := [])).1.graft_step (P := [])).1.graft_step (P := chunk k)).1
  · rw [h.forward]
    exact (Normal.omega_psi z (Third.continuity h.limit (k+1)).1 0).1
  · have ho := ht.line.last.values.ot
    rw [h.forward] at ho ⊢
    exact Marker.fixed _ (pos h.fixed) ho
  · intro n
    obtain ⟨N,hn,he,hf⟩ := h.input n
    have hv := hn.value hn.lift.line.last.std
    rw [hf] at hv
    refine ⟨_,hn.lift,?_,?_⟩
    · rw [h.forward,bracket,Fan.step_outer hd,hv,he];rfl
    have ho := hn.lift.line.last.values.ot
    rw [hv] at ho ⊢
    exact Marker.fixed _ (pos hf) ho
  intro n
  rw [Third.push_step _ _ h.moves]
  exact (h.output n).lift

theorem iterate (h : Ladder k M) (n : Nat) : Ladder k (Trace.nest k n M) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Trace.nest,Function.iterate_succ_apply'];exact ih.lift

theorem marker (k : Nat) : Ladder (k+1) (A k).1 := by
  have ht : Trace (k+1) (A k).1 := (Marker.initial (k+1)).1
  have hc : cof (evaluate (A k).1) = .omega := by rw [Markers.eval_top];exact Markers.top_cof _
  have he := val_unique (evaluate_val (A k).2.1 (A k).2.2) (Locate.marker k).sound
  refine ⟨ht,?_,hc,?_,?_,?_⟩
  · apply Peel.move (A k) (Forest.base (k+1)).1
    rw [Peel.upper]
    simp [col,List.getD_eq_getElem?_getD]
  · change q (evaluate (Marker.base (k+1))) = evaluate (Marker.base (k+1))
    rw [(Marker.initial (k+1)).2]
    exact Marker.stage_fixed _ _
  · intro n
    rw [he] at hc ⊢
    rw [bracket_eq hc]
    obtain ⟨hn,hv⟩ := Marker.traces k n
    refine ⟨_,hn.mono (Nat.le_succ k),hv,?_⟩
    rw [hv,Marker.stage_fixed]
  intro n
  change Trace _ (B k n).1
  cases n with
  | zero => rw [Markers.B_zero];exact Trace.initial (i := 0) (Nat.zero_le _)
  | succ n => exact (Trace.second (k := k) n).mono (Nat.le_succ _)

theorem stage (k n : Nat) : Ladder (k+1) (Marker.image (k+1) n).1 :=
  (marker k).iterate n

theorem stage_closed (k n : Nat) :
    Closed (exbOT.step (Common.marker (k+1)) n) (Marker.image (k+1) n) :=
  (stage k n).closed (Marker.hit _ _)

#print axioms lift
#print axioms stage_closed
end Ladder
end Ytosk.Inverse.Locate
