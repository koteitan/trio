import Inverse.GroveLine

/-! # Reading a final (220) and expanding its four-column block -/
namespace Ytosk.Inverse.Grove.Peak
open T Forest Levels
open Normal (feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Weak (Base)
open Weak.Upper (threshold)
open Low (part Large)
variable {P M N R : Mat} {b x t : T} {i j n : Nat} {A B : trio.State}

open Weak.Blocks (Window Face more add_kid)
open Weak.Quad (block block_ok)
open Graft

def band := block ++ [(2,2,0)]
def put (P : Mat) := P ++ band

theorem window (P : Mat) : Window P band (put P) :=
  ⟨List.take_length,fun hh => (lt_irrefl _ hh).elim⟩

theorem last_par (f : Face R t) (ha : Atomic P) (hs : standard (P++(R++[(2,2,0)]))) :
    par (P++(R++[(2,2,0)])) 1 (P++R).length = some P.length := by
  have h : Window P (R++[(2,2,0)]) (P++(R++[(2,2,0)])) :=
    ⟨List.take_length,fun hh => (lt_irrefl _ hh).elim⟩
  have hp := (h.prev.seat f.block ha hs).parent (e0_of_col h.last)
  rw [par,hp,climb,if_pos (by rw [e1_of_col (h.prev.start f.block),e1_of_col h.last];decide)]

theorem read_last (f : Face R t) (s : Base P b) (h : Large P (app t (Om two)))
    (hs : standard (P++(R++[(2,2,0)]))) (ho : isOT (part (app t (Om two))) = true) :
    Snoc.arg (P++(R++[(2,2,0)])) = app (Snoc.arg P) (part (app t (Om two))) := by
  let N := P++(R++[(2,2,0)])
  have hw : Window P (R++[(2,2,0)]) N := ⟨List.take_length,fun hh => (lt_irrefl _ hh).elim⟩
  have hb := more f.block 2
  have hp := (hw.prev.seat f.block s.atomic hs).parent (e0_of_col hw.last)
  have hl : N.length = (P++R).length+1 := by simp [N,Nat.add_assoc]
  have hu : upg N (P++R).length = none := by rw [upg,if_pos (.inr (.inr hl.symm))]
  refine Face.read_root s hs hw.pre (by simp) (hw.start hb)
    (fun _ => hw.deep hb) ?_ ?_ h ho
  · intro j k hj hh he
    change j < N.length at hh
    rw [hl] at hh
    rcases (Nat.lt_succ_iff.mp hh).eq_or_lt with rfl|hg
    · rw [hu] at he;contradiction
    exact (f.read hw.prev s.atomic hs (consistent hs.1 hs.2)).1 _ _ hj hg he
  intro ρ hc
  obtain ⟨_,hv,hk⟩ := f.read hw.prev s.atomic hs hc
  refine ⟨hv,?_⟩
  have hy : ρ.v (P++R).length = two := by
    rw [(hc _ hw.span).2,vRhs,e1_of_col hw.last,e2_of_col hw.last,if_neg (by decide),
      if_pos rfl,last_par f s.atomic hs,vOpt,hv,hu];rfl
  have hx : children N P.length = children (P++R) P.length ++ [(P++R).length] := by
    rw [← par_take _ _ _ (Nat.lt_succ_self _),hw.snoc] at hp
    unfold N;rw [← List.append_assoc,add_kid hp]
  change (children N P.length).map _ = _
  rw [hx,List.map_append,hk,List.map_singleton,summands_app,Lift.clean (e2_of_col hw.last),
    (hc _ hw.span).1,oRhs,children_last_nil hl.symm,hy]
  rfl

theorem raw (s : Base P b) (h : Large P bound) (hs : standard (put P)) :
    Snoc.arg (put P) = app (Snoc.arg P) (part bound) :=
  read_last Weak.Blocks.quad_face s h hs (by decide)

theorem expand_put (ha : Atomic P) (hs : standard (put P)) (n : Nat) :
    expand (put P) n = P ++ blocks 1 n := by
  have hw : Window P (block++[(2,2,0)]) (put P) := window P
  have hl : (put P).length = P.length+5 := by simp [put,band,block]
  have he : (put P).length - 1 = (P++block).length := by simp [hl,block]
  have ht : TRIO.srow (put P) ((put P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col hw.last,e1_of_col hw.last];rfl
  have hx : par (put P) (TRIO.srow (put P) ((put P).length - 1)) ((put P).length - 1) =
      some P.length := by rw [ht,he];exact last_par Weak.Blocks.quad_face ha hs
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hw.last] at this; contradiction) hx,ht,he]
  have hc (k : Nat) : TRIO.gcopy (put P) P.length 4 1 0 k = rowAt (1+k) := by
    have hh (i : Nat) : entry (P++band) i P.length = entry band i 0 := Blocks.ent_right _ _ _ 0
    simp [TRIO.gcopy,List.range'_succ,← entry_eq,hh,put,Blocks.ent_right,
      rowAt,top,Nat.add_comm,Nat.add_left_comm]
    decide
  rw [← entry_eq,← entry_eq,e0_of_col (hw.start (more block_ok 2)),e0_of_col hw.last,
    TRIO.gexp,hw.pre,show (P++block).length-P.length = 4 by simp [block],TRIO.gcopies]
  simp [hc,blocks]

theorem tree (hg : Fixed.Large P) (s : Base P b) (h : Large P bound) (hl : bound ≤ b)
    (hs : standard (put P)) : Tree (put P) (Low.val b bound) := by
  have ha : Atomic (put P) := (Weak.Blocks.large hg (more block_ok 2)).atomic
  have hr : Roots (put P) (Low.val b bound) :=
    s.extend ha hs.1 hs.2 (raw s h hs) (line_ot s h hl)
  refine .node (line b) hs.1 hs.2 hr ?_ (fun n _ => (line_lt s h hl n).2) ?_
  · intro n _
    have hh : standard (expand (put P) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [expand_put s.atomic hs] at hh ⊢
    exact sequence_tree s h hl n hh
  intro y hy hu
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot (omega_psi _ (seq_cof b) 0).1 _ hy hu
  rw [seq_fs] at he
  exact ⟨n+1,he.le⟩

#print axioms raw
#print axioms expand_put
#print axioms tree
end Ytosk.Inverse.Grove.Peak

