import Inverse.LinkCopy

/-! # An omega summand following earlier blocks -/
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

namespace LinkCell.Shifted
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}
open OmegaTower (View view cell runs_next)
local notation "cells" => OmegaTower.runs
variable {t : Nat} {ρ : Valn}

theorem expand_cells (P : Mat) (d r n k : Nat) :
    expand (P ++ cell d r n ++ [(d+1,r+1,1)]) k = P ++ cells d r n k := by
  let B := cell d r n
  let N := P ++ B ++ [(d+1,r+1,1)]
  let A := P ++ B
  have he : N.length-1 = A.length := by simp [N,A]
  have hl : N.length = A.length+1 := by simp [N,A,Nat.add_assoc]
  have hm : B.length = 2+(n+1) := by simp [B,cell];omega
  have hn : A.length = P.length+B.length := List.length_append
  have v : View N P.length d r n A.length := view (P := P) (Q := [(d+1,r+1,1)]) rfl (fun _ => rfl)
  have hc : col N A.length = (d+1,r+1,1) := Blocks.col_right A _ 0
  have ha : Mountain.Above N P.length A.length (d+1) := ⟨by omega,fun _ => v.high_all⟩
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = A ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,he,par,Mountain.above_tag ha v.root hc,climb,if_pos (by rw [e2_of_col v.root,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N P.length B.length 1 1 j = cell (d+j) (r+j) n := by
    have h (u : Nat) (hu : u < B.length) :
        TRIO.le1 N P.length (P.length+u) ∧ col (cell (d+j) (r+j) n) u =
          (entry N 0 (P.length+u)+j,entry N 1 (P.length+u)+j,entry N 2 (P.length+u)) := by
      cases u with
      | zero =>
        rw [Nat.add_zero,e0_of_col v.root,e1_of_col v.root,e2_of_col v.root]
        exact ⟨TRIO.le1_refl (by omega),rfl⟩
      | succ u =>
        have ho (h : par N 1 (P.length+(u+1)) = some P.length) : TRIO.le1 N P.length (P.length+(u+1)) :=
          ⟨by omega,by omega,.single ((par1_iff N (by omega : P.length+(u+1) < N.length)).mp h)⟩
        cases u with
        | zero =>
          refine ⟨ho v.tag_one,?_⟩
          rw [e0_of_col v.tag,e1_of_col v.tag,e2_of_col v.tag]
          change (d+j+1,r+j+1,1) = _
          simp;omega
        | succ u =>
          have hu' : u ≤ n := by omega
          have hh := v.track.atCol u hu'
          refine ⟨ho (by rw [show P.length+(u+1+1) = P.length+2+u by omega];exact v.track.first v.first hu'),?_⟩
          rw [show P.length+(u+1+1) = P.length+2+u by omega,e0_of_col hh,e1_of_col hh,e2_of_col hh,cell,
            show u+1+1 = [(d+j,r+j,0),(d+j+1,r+j+1,1)].length+u by simp;omega,
            Blocks.col_right,rail_col (by omega)]
          simp;omega
    apply List.ext_getElem (by simp [cell,hm];omega)
    intro u hu hu'
    obtain ⟨h1,h2⟩ := h u (by simpa using hu)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu'] at h2
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [if_pos (by simpa using h1)]
    exact h2.symm
  change expand N k = _
  rw [expand_eq_gexp _ k (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,ht,he]
  have hz : N.take P.length = P := by simp [N,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col v.root,e1_of_col hc,e1_of_col v.root]
  simp [TRIO.gexp,hz,hn,TRIO.gcopies,hg,OmegaTower.runs]


variable (v : View M p d r n t)
include v
theorem after (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) (ht : t+1 < M.length)
    (he : col M t = (d+1,r+1,0)) (hs : entry M 0 (t+1) = d+2) : ρ.v t = add a one := by
  have := v.endAt
  have hp : par M 0 t = some p := by
    rw [par0_spec,e0_of_col he,e0_of_col v.root]
    exact ⟨by omega,by omega,fun _ => v.high_all⟩
  have hq : par M 1 t = some p := by
    rw [par,hp,climb,if_pos (by simp [e1_of_col v.root,e1_of_col he])]
  have hu : upg M t = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hu
    obtain ⟨m,hm,hj,_,_⟩ := upg_spec hu
    rw [hq] at hm;cases hm
    rw [upg,if_neg (by rw [e1_of_col he,e2_of_col he];omega),hq] at hu
    simp only [e0_of_col v.root] at hu
    rw [if_neg (fun h => by have := e0_of_col h.2;omega),hp] at hu
    exact (par_lt _ _ _ _ hj).not_ge (climb_le (par_lt M 0) _ _ _ hu)
  rw [(hc _ (by omega : t < M.length)).2,vRhs,e1_of_col he,e2_of_col he,if_neg (by omega),if_pos rfl,hq,vOpt,hv,hu]
  change sf (add _ one) = _
  rw [sf_ot (isOT_add ha isOT_one)]

theorem count (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (ht : t < M.length → entry M 2 t = 0)
    (ho : isOT (tower (add a wT) (Om (add a one)) (n+1)) = true) :
    cnt M ρ p (p+1) = tower (add a wT) (Om (add a one)) (n+1) := by
  have h := v.track
  have hl := h.len
  have hh : col M (p+2) = (d+2,r+1,0) := h.atCol 0 (Nat.zero_le _)
  have hq : col M (p+2) ≠ bump M (p+1) := by rw [hh,bump];simp
  have hw : ρ.v (p+1) = add a wT := by
    rw [(hc _ (by omega : p+1 < M.length)).2,vRhs,e1_of_col v.tag,e2_of_col v.tag,
      if_neg (by omega),if_neg (by decide),v.tag_one,vOpt,hv,v.only,List.map_singleton,
      bumpTerm,if_neg hq]
    change sf (add a wT) = _
    exact sf_ot (isOT_add ha (by decide))
  have hv' (i : Nat) (hi : i < n) : ρ.v (p+2+i) = add a wT := by
    rw [(hc _ (by omega : p+2+i < M.length)).2,vRhs,e1_of_col (h.atCol i hi.le),
      e2_of_col (h.atCol i hi.le),if_neg (by omega),if_pos rfl,h.first v.first hi.le,vOpt,hv,v.early hi]
    simp only [hw]
    change sf (add a (last (add a (psi z one z)))) = _
    rw [last_add]
    exact sf_ot (isOT_add ha (by decide))
  have he : ρ.o (p+2+n) = Om (add a one) := by
    rw [(hc _ hl).1,oRhs,(hc _ hl).2,vRhs,e1_of_col (h.atCol n le_rfl),e2_of_col (h.atCol n le_rfl),
      if_neg (by omega),if_pos rfl,h.first v.first le_rfl,vOpt,hv,v.last_none ht,h.leaf,List.map_nil,sumN_nil]
    change sf (Om (sf (add _ one))) = _
    rw [sf_ot (isOT_add ha isOT_one)]
    exact sf_ot (Markers.tw_ot (isOT_add ha isOT_one) 1)
  have hb := (isOT_psi_iff.mp ho).2.1
  have hn : topped M (p+1) = false := by rw [topped,v.only];simp [hq]
  rw [cnt,if_neg (by rw [v.tag,bump,e1_of_col v.root];simp),if_neg (by simp [hn]),
      (hc _ (by omega : p+1 < M.length)).1,oRhs,hw,v.only,List.map_singleton,
      Lift.clean (e2_of_col hh),h.value hc hv' he hb,sumN_single hb]
  exact sf_ot ho


#print axioms expand_cells
#print axioms count
end LinkCell.Shifted
end Ytosk.Inverse.Index
