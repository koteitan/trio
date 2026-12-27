import Inverse.NextChecked

/-! # The original marker read as far as its penultimate column -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}


theorem Frame.front (h : Frame M j a s d r Q) (ha : isOT a = true) :
    ∃ A, M = A ++ Q ∧ Parts A (Q.take (Q.length-1)) M j d r a s := by
  induction h with
  | @last L j a hd =>
    refine ⟨[(j*2,j,0)],part_eq,?_⟩
    intro i hi hl
    rw [List.length_take] at hl
    rw [List.take_take,min_eq_left (by omega)]
    obtain ⟨R,hr,ht,hh⟩ := tail_part (j := j) hd hi (by omega)
    have hu : one < unit R := (ht.arg_small.1.outer ht.arg_small.2).pos
    rw [hr]
    refine ⟨_,_,isOT_add ha (single ht).1,isOT_add ha isOT_one,
      (z_le a).trans_lt (lt_add_principal _ _ _),Ytosk.add_lt_add_left a hu,Ytosk.add_lt_add_left a hh,
      ?_,fun n => ⟨?_,Twin.mixed hd ht a j n⟩⟩
    · rw [← show block j R = [(j*2,j,0)] ++ tailBlock j R from part_eq];exact alone ht j a
    rw [show j*2+2 = (j+1)*2 by omega];exact rise_rail hd j n a
  | @cons N Q j d r L a s hd h ih =>
    obtain ⟨A,he,hp⟩ := ih (isOT_add ha (single hd).1)
    refine ⟨block j L ++ A,by rw [he,List.append_assoc],?_⟩
    intro i h₁ h₂
    obtain ⟨x,y,ho,ho',hy,hxy,hl,hr,ht⟩ := hp i h₁ h₂
    refine ⟨_,_,ho,ho',hy,hxy,hl,?_,fun n => ?_⟩
    · rw [List.append_assoc];exact hr.block_cons hd
    simp only [List.append_assoc]
    exact ⟨(ht n).1.cons hd,by simpa only [List.append_assoc] using (ht n).2.cons hd⟩

end Ytosk.Inverse.Index

namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace Band
open Locate

open LinkCell (Linked)
variable {X}


theorem along_front (h : Linked X.1) (n : Nat) :
    ∃ A B, expand (state X n).1 1 = rowEnd X n ++ B ∧
      Along A B (readTerm X.1) n (rowEnd X n) := by
  obtain ⟨A,he,hp⟩ := (frame X h.info.1 h.info.2.2).front rfl
  let U := replayTag X
  let B := U.take (U.length-1)
  have len : 0 < U.length := by
    obtain ⟨_,_,_,_,_,ht,_⟩ := (frame X h.info.1 h.info.2.2).end_col
    exact ht
  have front (P : Mat) : (P ++ U).take ((P ++ U).length-1) = P ++ B := by
    rw [List.take_append,List.length_append,List.take_of_length_le (by omega),
      show P.length+U.length-1-P.length = U.length-1 by omega]
  have ht : expand (state X n).1 1 = rowEnd X n ++ B := by
    rw [expand_one,LinkFirst.standard_eq h];exact front _
  have hf : Trace 0 (rowEnd X n) := by
    rw [rowEnd,← shape_row (next X) X rfl h.info.1 h.info.2.2]
    exact row_trace (next X) X rfl h.info.1 h.info.2.2 _

  have hs : Principal.standard (expand (state X n).1 1) := (trio.step (state X n) 1).2
  rw [ht] at hs
  have hu := (line X).take ((matrix X).length-1)
  rw [he,front] at hu
  refine ⟨A,B,ht,hf,hu,?_⟩
  intro i hi hl
  obtain ⟨x,y,ho,ho',hy,hxy,hx,hr,hv⟩ := hp i hi hl
  have hr' : Principal.standard (A ++ B.take i) := by
    simpa only [List.take_append,List.take_of_length_le (Nat.le_add_right A.length i),
      Nat.add_sub_cancel_left] using Sibling.take (i := A.length+i) hu.last.std
  have hm : Principal.standard (rowEnd X n ++ B.take i) := by
    simpa only [List.take_append,List.take_of_length_le (Nat.le_add_right (rowEnd X n).length i),
      Nat.add_sub_cancel_left] using Sibling.take (i := (rowEnd X n).length+i) hs
  have hv' (u : T) (hot : isOT u = true) (hpos : z < u) (hlt : u < readTerm X.1) :
      Gap (readTerm X.1) (tower (readTerm X.1) (Om u) n) :=
    (gap ((read_ot _).mpr (trioSource X).2.1) ((read_lt _ _).mpr X.2.2) hot hpos hlt).iterate
      (psi_lt_psi.mpr (.inl hlt)) n
  have hz : evaluate (rowEnd X n) = midway (readTerm X.1) y n :=
    ((hv n).1.roots hf.line.last.std.1 (hv' y ho' hy (hxy.trans hx))).value
      hf.line.last.std.1 hf.line.last.std.2
  exact ⟨_,(hr.roots hr'.1 (f_small ho (hx.trans ((read_lt _ _).mpr X.2.2)))).value hr'.1 hr'.2,
    (hv n).2.roots hm.1 (hv' x ho (hy.trans hxy) hx),
    hz.trans_lt (midway_lt _ _ hxy), (mid_lt hx n).2.trans ((term_upper (next X) X rfl _).trans
      (line (next X)).bound)⟩


theorem line_front (h : Linked X.1) (n : Nat) : Line 0 (expand (state X n).1 1) := by
  obtain ⟨A,B,ht,ha⟩ := along_front h n
  rw [ht]
  exact ha.line (ht ▸ (show Principal.standard (expand (state X n).1 1) from (trio.step (state X n) 1).2))

theorem front_lt (h : Linked X.1) (n : Nat) :
    evaluate (expand (state X n).1 1) < evaluate (state X n).1 := by
  rw [h.value n 0,value,← step_value (next X) X rfl]
  exact (source_reach _ _).mp (.single ⟨LinkCell.Aligned.ne,1,rfl⟩)

theorem top_line (h : Linked X.1) (n : Nat) : Line 0 (state X n).1 := by
  have hl := Extension.member_live X n
  have hn : (state X n).1 ≠ [] := by
    change live (state X n).1 at hl
    intro he;rw [he] at hl;exact hl rfl
  refine Line.add_last hn (line_front h n) ⟨(state _ _).2,?_⟩ ?_ (front_lt h n)
  · rw [value]
    have hh := (tower_data (next X) X rfl (n+1)).2
    rw [step_value (next X) X rfl] at hh
    change Stack.Roots (Extension.translate _) _
    rw [Extension.on_member];exact hh
  rw [value]
  exact (term_upper (next X) X rfl _).trans (Index.line (next X)).bound


theorem one_hit (h : Linked X.1) (n : Nat) :
    Hit (Term.exbOT.step (member X (n+1)) 1) (trio.step (state X n) 1) := by
  have hf := OmegaTower.hit_found (Extension.member_hit X (n+1))
  change Found (compareTerm (evaluate (state X n).1)) (state X n).1 at hf
  have hg := hf.before (top_line h n) ((state X n).1.length-1)
  rw [← expand_one,h.value n 0] at hg
  exact hg

#print axioms top_line
#print axioms one_hit
end Band
end Ytosk.Inverse.Index
