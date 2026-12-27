import Inverse.IndexExpand
import Inverse.LocateClosed

/-! # Success of the prefix algorithm on the full domain of the published formula -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

open Locate

theorem restrict_trace (h : Trace 0 M) (hp : N <+: M) : Trace 0 N := by
  obtain ⟨L,rfl⟩ := hp
  simpa using h.take N.length

theorem trace_limit (h : Trace 0 (matrix X)) (hd : Term.dom X.1 = Term.tw) (n : Nat) :
    Trace 0 (expand (matrix X) (n+2)) := by
  have hn := (TrioCofPsi.lim_of_dom _ (allNil_of_state X) hd).1
  obtain ⟨Y,hy,hp⟩ := covers X hd (n+1)
  obtain ⟨hl,he⟩ := initial (line Y) hp
  exact h.expandAt (nonempty X hn) (live_of X hn) n hl (he.trans_lt (mono X Y hy))

theorem trace_step (h : Trace 0 (matrix X)) (hn : X.1 ≠ .nil) (n : Nat) :
    Trace 0 (matrix (exbE0.step X n)) := by
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    have he' : exbE0.step X n = Y := by
      apply Subtype.ext
      change Term.fs X.1 _ = _
      rw [he,TrioSucc.fs_addT_one]
    rw [he']
    apply restrict_trace h
    rw [matrix,matrix,he,TrioSucc.omegaIndexMatrix_succ]
    exact (List.prefix_append _ _).map _
  exact restrict_trace (trace_limit X h hd n) (reverse_step X hd n)

theorem primitive_trace (h : AllNil α) (ho : Term.OT α) : Trace 0 (primitive (unread 0 α)) := by
  obtain ⟨D,he,hr⟩ := primitive_spec h ho
  let a : exbOT.State := ⟨α,ho,(read_lt _ _).mp ((low h).trans (by decide : Fan.ceiling < Om one))⟩
  have hh := (Fan.run_iff_rank a D (.inl (low h).le)).mpr hr
  rw [← he]
  exact Locate.Fan.trace 0 (D := D) (Fan.run_iff.mp hh).2.2.1

theorem tower_trace (k : Nat) : Trace 0 (ofL (omegaIndexMatrix (twr (k+1)))) := by
  match k with
  | 0 =>
    let D : trio.State := ⟨[(0,0,0),(1,1,0)],Locate.accepts_iff.mp (by decide)⟩
    exact Locate.Fan.trace 0 (D := D) (fun h => (by decide : ¬ Search.lex Fan.summit.1 D.1 = true) (Search.lex_iff.mpr h))
  | 1 => exact Trace.initial (i := 2) (by decide)
  | k+2 =>
    have ht := primitive_trace (allNil_twr (k+1)) (OT_twr _)
    rw [← read_range_eq_twr,unread_read _ _ (col_range k)] at ht
    have he : ofL (omegaIndexMatrix (twr (k+3))) =
        Markers.push 0 (primitive (List.range (k+1))) := by
      rw [TrioStd.omegaIndexMatrix_twr,Peel.form]
      change _ = [(0,0,0),(1,1,1),(2,1,1)] ++ TRIO.shiftr01 3 0 _
      simp [ofL,primitive,TRIO.shiftr01,List.map_map,Function.comp_def,
        List.getD_eq_getElem?_getD,Nat.add_comm]
    rw [he];exact ht.lift

def Good (m : List Nat) := Term.OT (Trans.BMS.read 0 m) ∧
    Trace 0 (ofL (omegaIndexMatrix (Trans.BMS.read 0 m)))

theorem advance {m : List Nat} (hc : Col 0 m) (h : Good m) (n : Nat) :
    Good (expandL n 0 m) := by
  let Y : exbE0.State := ⟨Trans.BMS.read 0 m,h.1,read_lt_e0 _ _⟩
  rw [Good,TrioStd.read_expandL_exT n hc,show Trans.BMS.read 0 m = Y.1 from rfl,
    TrioCofPsi.exT_eq_step]
  by_cases hn : Y.1 = .nil
  · have he : exbE0.step Y n = Y := by
      apply Subtype.ext
      change Term.fs Y.1 _ = _
      rw [hn,Term.fs]
    rw [he];exact h
  exact ⟨(exbE0.step Y n).2.1,trace_step Y h.2 hn n⟩

theorem trace : Trace 0 (matrix X) := by
  have h := allNil_of_state X
  have hgen (n : Nat) : Good (List.range (n+1)) := by
    rw [Good,read_range_eq_twr];exact ⟨OT_twr _,tower_trace n⟩
  have hh := reach_gen Good (fun hc hg n => advance hc hg n) hgen (col_unread _ h 0)
    (by rw [read_unread _ h];exact X.2.1)
  rw [Good,read_unread _ h] at hh
  exact hh.2

theorem hit (hn : X.1 ≠ .nil) : Hit (trioSource X) (state X) := by
  change Found (compareTerm (readTerm (trioSource X).1)) (matrix X)
  rw [← eval X hn]
  exact (trace X).found

theorem run_iff :
    let D := ofL (exbToTrio (trioSource X)).1
    Locate.run (trioSource X).1 (budget D.length) = some D ↔ X.1 ≠ .nil := by
  exact ⟨fun h => (val_iff X).mp (Locate.sound (a := trioSource X) h).2,
    fun h => Locate.run_iff.mp (hit X h)⟩

#print axioms run_iff
#print axioms trace
end Ytosk.Inverse.Index
