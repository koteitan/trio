import Inverse.WeakFaceBuild

/-! # Repeating the column (210) below a higher continuation -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Stairs
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}



open Upper (Bound)
open Googology.Notation.ExBuchholz

open Sibling (Copy copy row)
open Blocks (Edge Face)
open Quad (block limit)
open Quad.End (band)
variable {c : Nat × Nat × Nat}


def rowM (k : Nat) : Mat := List.replicate k (2,1,0)
def line (k : Nat) : Mat := block ++ rowM k

theorem succ (k : Nat) : line (k+1) = line k ++ [(2,1,0)] := by
  rw [line,rowM,List.replicate_succ',← List.append_assoc];rfl

theorem ready (k : Nat) : Face.Ready (line k) (app threshold (mulT (Om one) k)) := by
  induction k with
  | zero =>
    rw [mulT,app_z_right,show line 0 = block by rfl];exact Face.quad
  | succ k ih =>
    rw [succ,show app threshold (mulT (Om one) (k+1)) = Face.bound (app threshold (mulT (Om one) k)) from Low.arg_succ threshold z k];exact ih.next

theorem first (k : Nat) : TRIO.seqlex [(1,1,0),(2,1,0)] (line k) :=
  .inr ⟨rfl,.inl (by simp [TRIO.collt])⟩

theorem tail_step (P : Mat) (n : Nat) :
    expand (P++[(2,1,0),(3,0,0)]) n = P++rowM n := by
  let N := P++[(2,1,0),(3,0,0)]
  have hl : N.length = P.length+2 := by simp [N]
  have he : N.length-1 = P.length+1 := by omega
  have hc : col N P.length = (2,1,0) := Blocks.col_right _ [(2,1,0),(3,0,0)] 0
  have hd : col N (P.length+1) = (3,0,0) := Blocks.col_right _ [(2,1,0),(3,0,0)] 1
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow;rw [he,← entry_eq,← entry_eq,e1_of_col hd,e2_of_col hd];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,he,par0_spec,e0_of_col hd,e0_of_col hc];exact ⟨by omega,by decide,by intros;omega⟩
  change expand N n = _
  rw [expand_eq_gexp _ _ (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hd] at this;contradiction) hp,ht,he,
    if_neg (by decide),if_neg (by decide),show P.length+1-P.length = 1 by omega]
  have hg (j : Nat) : TRIO.gcopy N P.length 1 0 0 j = [(2,1,0)] := by
    simp [TRIO.gcopy,← entry_eq,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  rw [TRIO.gexp,show N.take P.length = P from List.take_left,TRIO.gcopies]
  simp only [hg,rowM]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.replicate_succ,← ih];rfl

theorem many (hs : standard (P++[(2,1,0),(3,0,0)])) (n : Nat) :
    standard (P++rowM n) := by
  rw [← tail_step];exact (trio.step ⟨_,hs⟩ n).2

theorem follow (h : Edge (line k) A)
    (hs : standard (A.1 ++ line k ++ [(2,2,0)])) :
    standard (A.1 ++ line k ++ [(2,1,0),(3,0,0)]) := by
  let P := A.1 ++ line k
  let N := P ++ [(2,2,0)]
  have hw : Blocks.Window A.1 (line k) N :=
    ⟨List.take_left,fun _ => e0_of_col (Blocks.col_right _ [(2,2,0)] 0)⟩
  have hb := (ready k).face.block
  have hh := hw.start hb
  have he : col N P.length = (2,2,0) := Blocks.col_right _ [(2,2,0)] 0
  have hp := (hw.seat hb h.large.atomic hs).parent (e0_of_col he)
  have hq : par N 1 P.length = some A.1.length := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col hh,e1_of_col he];decide)]
  have hg : Copy N P A.1.length 1 0 :=
    copy (row _ _) hq (by decide) (by rw [e0_of_col hh];rfl) rfl
  have hl : 1 < P.length-A.1.length := by simp [P,line,block]
  have hc : col N (A.1.length+1) = (2,2,1) := by
    rw [hw.col_eq (by simp [line,block])];exact Blocks.col_right _ (line k) 1
  obtain ⟨hi,hc'⟩ := hg.after hl
  rw [e0_of_col hc] at hc'
  have hx := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hg.first hs hh).1 hi hc').2
  rw [show [(2,1,0),(3,0,0)] = [(2,1,0)] ++ [(3,0,0)] by rfl,← List.append_assoc]
  exact Index.LinkFirst.down (by decide) (by decide) hx


theorem marked (h : Edge (line k) A)
    (hs : standard (A.1 ++ line k ++ [(2,1,1)])) :
    standard (A.1 ++ line k ++ [(2,1,0),(3,0,0)]) := by
  let P := A.1 ++ line k
  let N := P ++ [(2,1,1)]
  have hw : Blocks.Window A.1 (line k) N :=
    ⟨List.take_left,fun _ => e0_of_col (Blocks.col_right _ [(2,1,1)] 0)⟩
  have hb := (ready k).face.block
  have hh := hw.start hb
  have he : col N P.length = (2,1,1) := Blocks.col_right _ [(2,1,1)] 0
  have hp := (hw.seat hb h.large.atomic hs).parent (e0_of_col he)
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hz : col N 0 = (0,0,0) := Principal.head (⟨_,hs⟩ : trio.State)
  have h0 := (Woods.Seat.start hi h.large.atomic hw.pre).parent (e0_of_col hh)
  have hq : par N 1 P.length = some 0 := by
    rw [par,hp,climb,if_neg (by rw [e1_of_col hh,e1_of_col he];decide),h0]
    have hl : 0 < P.length := by simp [P,line,block]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [hm] at he ⊢
    rw [climb,if_pos (by rw [e1_of_col hz,e1_of_col he];decide)]
  have hl := h.large.length
  have ht : 1 < P.length := by simp only [P,List.length_append];omega
  have hr : par N 2 P.length = some 0 := by
    rw [par,hq]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length ≠ 0)
    rw [hm] at he ⊢
    rw [climb,if_pos (by rw [e2_of_col hz,e2_of_col he];decide)]
  have hg : Copy N P 0 2 1 :=
    copy (row _ _) hr (by decide) (by rw [e0_of_col hz];rfl) (by rw [e1_of_col hz];rfl)
  have hc : col N 1 = (1,1,1) := by
    rw [← col_take _ (by omega : 1 < A.1.length),hw.pre];exact Upper.front h.above
  obtain ⟨hi,hc'⟩ := hg.after (i:=1) (by omega)
  rw [Nat.zero_add,e0_of_col hc] at hc'
  have hx := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hg.first hs hz).1 hi hc').2
  rw [show [(2,1,0),(3,0,0)] = [(2,1,0)] ++ [(3,0,0)] by rfl,← List.append_assoc]
  exact Index.LinkFirst.down (by decide) (by decide) hx


theorem from_three (hs : standard (limit P ++ [(3,0,0)])) : standard (limit P ++ [(2,2,0)]) := by
  let N := limit P ++ [(3,0,0)]
  obtain ⟨_,ha,hb,hc⟩ := Quad.cols P
  have h0 (i : Nat) (hi : i < (limit P).length) : col N i = col (limit P) i := by
    rw [← col_take _ hi];unfold N;rw [List.take_left]
  have he := Quad.len P
  have ht : col N (limit P).length = (3,0,0) := Blocks.col_right _ [(3,0,0)] 0
  have h1 := (h0 _ (by omega : P.length+1 < (limit P).length)).trans ha
  have h2 := (h0 _ (by omega : P.length+2 < (limit P).length)).trans hb
  have h3 := (h0 _ (by omega : P.length+3 < (limit P).length)).trans hc
  have hp : par N 0 (limit P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col ht,e0_of_col h1]
    refine ⟨by omega,by decide,?_⟩
    intro i hi hl
    rcases show i = P.length+2 ∨ i = P.length+3 by omega with rfl|rfl
    · rw [e0_of_col h2]
    rw [e0_of_col h3]
  have hh : Copy N (limit P) (P.length+1) 0 0 :=
    copy (row _ _) hp (by decide) rfl rfl
  exact Index.LinkFirst.erase_mark (by decide) (hh.first hs h1).2


theorem beyond (h : Edge (line k) A) (hs : standard (A.1 ++ line k ++ [c]))
    (hc : TRIO.collt (2,1,0) c) (n : Nat) : standard (A.1 ++ line k ++ rowM n) := by
  obtain ⟨d,r,m⟩ := c
  simp only [TRIO.collt] at hc
  by_cases hd : 3 ≤ d
  · have hh := Index.LinkFirst.down (by decide : 0 < 3) hd hs
    cases k with
    | zero => exact many (follow h (from_three hh)) n
    | succ k =>
      rw [succ,← List.append_assoc,List.append_assoc] at hh
      have he := many hh (n+1)
      rw [succ,← List.append_assoc,List.append_assoc]
      exact (show rowM (n+1) = [(2,1,0)] ++ rowM n by rw [rowM,List.replicate_succ];rfl) ▸ he
  have he : d = 2 := by omega
  subst d
  by_cases hr : 2 ≤ r
  · exact many (follow h (Levels.lower_index_all (by decide)
      (Index.LinkFirst.erase_mark (by decide) hs) hr)) n
  have he := (sInvX_std' hs.1).resolve_left hs.2
  have hx := he.z2 (A.1++line k).length
  rw [e2_of_col (show col (A.1 ++ line k ++ [(2,r,m)]) (A.1++line k).length = (2,r,m)
    from Blocks.col_right _ [(2,r,m)] 0)] at hx
  rw [show m = 1 by omega,show r = 1 by omega] at hs
  exact many (marked h hs) n

theorem initial_edge (h : Edge (line (k+n)) A) : Edge (line k) A := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [← Nat.add_assoc,succ] at h
    exact ih (Face.earlier h)

theorem transfer (h : Edge (line (k+n)) A) (hs : standard (A.1 ++ line k ++ M))
    (hc : ¬ TRIO.seqlex M (rowM n)) : standard (A.1 ++ line (k+n)) := by
  induction n generalizing k M with
  | zero =>
    have he := Sibling.take (i:=(A.1 ++ line k).length) hs
    rw [List.take_left] at he;exact he
  | succ n ih =>
    rw [rowM,List.replicate_succ] at hc
    cases M with
    | nil => exact (hc (by simp [TRIO.seqlex])).elim
    | cons c M =>
      have hl : ¬ TRIO.collt c (2,1,0) := fun h => hc (.inl h)
      by_cases he : c = (2,1,0)
      · subst c
        rw [show k+(n+1) = k+1+n by omega] at h ⊢
        apply ih h (M := M) _ (fun h => hc (.inr ⟨rfl,h⟩))
        rw [succ,← List.append_assoc,List.append_assoc];exact hs
      have hh : TRIO.collt (2,1,0) c := by
        simp only [TRIO.collt,Prod.ext_iff] at he hl ⊢;omega
      have ht := Sibling.take (i := (A.1 ++ line k).length+1) hs
      rw [show c::M = [c] ++ M by rfl,← List.append_assoc,
        show (A.1 ++ line k).length+1 = (A.1 ++ line k ++ [c]).length by simp [Nat.add_assoc],
        List.take_left] at ht
      have hu := beyond (initial_edge h) (c := c) ht hh (n+1)
      simpa only [line,rowM,List.replicate_add,List.append_assoc] using hu


#print axioms ready
#print axioms beyond
#print axioms transfer
end Stairs
end Ytosk.Inverse.Weak

