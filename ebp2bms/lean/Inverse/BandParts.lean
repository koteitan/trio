import Inverse.BandValue

/-! # Every nonempty initial part of the replaced marker -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}


def Parts (A B M : Mat) (j d r : Nat) (a s : T) :=
  ∀ i, 0 < i → i ≤ B.length →
    ∃ x y, isOT x = true ∧ isOT y = true ∧ z < y ∧ y < x ∧ x < s ∧
      Reads (A ++ B.take i) (j*2) j a x ∧
      ∀ n, Rise (M ++ rail d r (n+1)) (j*2) j a s (tower s (Om y) n) ∧
        Twin (M ++ rail d r (n+1) ++ B.take i) j a s (tower s (Om x) n)

theorem Frame.parts (h : Frame M j a s d r Q) (hi : internal Q) (ha : isOT a = true) (k : Nat) :
    ∃ A B, M = A ++ Q ∧ 0 < B.length ∧ (∀ P, expand (P ++ Q) k = P ++ B) ∧
      Parts A B M j d r a s := by
  induction h with
  | @last L j a hd =>
    obtain ⟨K,hk,hlt,he⟩ := change_tail hd hi k
    refine ⟨[(j*2,j,0)],_,part_eq,by simp [tailBlock],he,?_⟩
    intro i hi hl
    obtain ⟨R,hr,ht,hh⟩ : ∃ R, (tailBlock j K).take i = tailBlock j R ∧ Placed 0 R ∧ unit R < unit L := by
      rcases hl.eq_or_lt with rfl|hl
      · exact ⟨K,List.take_length,hk,hlt⟩
      obtain ⟨R,he,ht,hh⟩ := tail_part hk hi hl
      exact ⟨R,he,ht,hh.trans hlt⟩
    have hu : one < unit R := (ht.arg_small.1.outer ht.arg_small.2).pos
    rw [hr]
    refine ⟨_,_,isOT_add ha (single ht).1,isOT_add ha isOT_one,
      (z_le a).trans_lt (lt_add_principal _ _ _),Ytosk.add_lt_add_left a hu,Ytosk.add_lt_add_left a hh,
      ?_,fun n => ⟨?_,Twin.mixed hd ht a j n⟩⟩
    · rw [← show block j R = [(j*2,j,0)] ++ tailBlock j R from part_eq];exact alone ht j a
    rw [show j*2+2 = (j+1)*2 by omega];exact rise_rail hd j n a
  | @cons N Q j d r L a s hd h ih =>
    obtain ⟨A,B,he,hb,hg,hp⟩ := ih hi (isOT_add ha (single hd).1)
    refine ⟨block j L ++ A,B,by rw [he,List.append_assoc],hb,hg,?_⟩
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

def rowEnd (X : exbE0.State) (n : Nat) := matrix X ++ rail (sR X.1) (sI X.1-1) (n+1)
variable {X}

structure Along (A B : Mat) (s : T) (n : Nat) (P : Mat) : Prop where
  base : Trace 0 P
  old : Line 0 (A ++ B)
  parts : ∀ i, 0 < i → i ≤ B.length →
    ∃ x, evaluate (A ++ B.take i) = F 0 x ∧ Stack.Roots (P ++ B.take i) (midway s x n) ∧
      evaluate P < midway s x n ∧ midway s x n < top 0

theorem Inside.along (h : Inside X) (n k : Nat) :
    ∃ A B, matrix X = A ++ replayTag X ∧ 0 < B.length ∧
      expand (matrix X) k = A ++ B ∧ expand (state X n).1 k = rowEnd X n ++ B ∧
      Along A B (readTerm X.1) n (rowEnd X n) := by
  obtain ⟨A,B,he,hb,hg,hp⟩ := (frame X h.nonzero h.limit).parts h.digit rfl k
  have hh : expand (matrix X) k = A ++ B := by rw [he,hg]
  have ht : expand (state X n).1 k = rowEnd X n ++ B := by rw [h.eq,hg];rfl
  have hf : Trace 0 (rowEnd X n) := by
    rw [rowEnd,← shape_row (next X) X rfl h.nonzero h.limit]
    exact row_trace (next X) X rfl h.nonzero h.limit _
  have hs := (trio.step (state X n) k).2
  change Principal.standard (expand (state X n).1 k) at hs
  rw [ht] at hs
  have hu := ((local_data X h.nonzero).2 k).line
  rw [hh] at hu
  refine ⟨A,B,he,hb,hh,ht,hf,hu,?_⟩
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

#print axioms Inside.along
end Band
end Ytosk.Inverse.Index
