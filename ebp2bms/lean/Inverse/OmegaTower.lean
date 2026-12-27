import Inverse.IndexRank

/-! # Matrix expansions of towers with subscript omega -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioCofinal
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

def cell (d r n : Nat) : Mat :=
  [(d,r,0),(d+1,r+1,1)] ++ rail (d+2) (r+1) (n+1)

def runs (d r n k : Nat) := (List.range k).flatMap fun i => cell (d+i) (r+i) n

def top (n : Nat) := cell 0 0 n ++ [(1,1,1)]

theorem runs_next (d r n k : Nat) :
    runs d r n (k+1) = cell d r n ++ runs (d+1) (r+1) n k := by
  simp [runs,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem top_eq (n : Nat) : ofL (towerMatrix Term.tw (n+1)) = top n := by
  rw [Googology.Trans.BMS.TrioSucc.towerMatrix_lim_succ (by decide) (by decide)]
  unfold ofL
  rw [List.map_append,List.map_append]
  change [(0,0,0),(1,1,1)] ++ ofL _ ++ [(1,1,1)] = _
  rw [ladder_eq];rfl

theorem top_data (n : Nat) : Principal.standard (top n) ∧
    Stack.Roots (top n) (term wT (n+1)) := by
  have h := tower_data (next omegaIndex) omegaIndex rfl (n+1)
  rw [step_value _ _ rfl,show omegaIndex.1 = Term.tw from rfl,top_eq] at h
  exact h

structure View (M : Mat) (p d r n t : Nat) : Prop where
  root : col M p = (d,r,0)
  tag : col M (p+1) = (d+1,r+1,1)
  track : Rail M (p+2) (d+2) r n
  endAt : t = p+2+n+1
  stop : t < M.length → entry M 0 t = d+1

theorem view (he : M = P ++ cell d r n ++ Q)
    (hq : Q ≠ [] → entry Q 0 0 = d+1) :
    View M P.length d r n (P ++ cell d r n).length := by
  let A := P ++ [(d,r,0),(d+1,r+1,1)]
  have hw : M = A ++ rail (d+2) (r+1) (n+1) ++ Q := by simp [A,he,cell]
  refine ⟨?_,?_,by simpa [A] using railway (P := A) hw (fun hh => (hq hh).le.trans (Nat.le_succ _)),by simp [cell];omega,?_⟩
  · rw [he,List.append_assoc];exact Blocks.col_right P _ 0
  · rw [he,List.append_assoc,Blocks.col_right];rfl
  intro hh
  rw [he]
  exact (Blocks.ent_right _ _ 0 0).trans (hq (by simp [he] at hh;exact List.length_pos_iff.mp hh))

namespace View
variable (v : View M p d r n t)
include v

theorem high (hi : p+1 < i) (hl : i < t) : entry M 0 i = d+2+(i-(p+2)) := by
  have := v.endAt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p+2 ≤ i by omega)
  rw [e0_of_col (v.track.atCol j (by omega)),Nat.add_sub_cancel_left]

theorem north : par M 0 (p+1) = some p := by
  rw [par0_spec,e0_of_col v.tag,e0_of_col v.root];exact ⟨by omega,by omega,by intros;omega⟩

theorem tag_one : par M 1 (p+1) = some p := by
  rw [par,v.north,climb,if_pos (by simp [e1_of_col v.root,e1_of_col v.tag])]

theorem base : par M 0 (p+2) = some (p+1) := by
  rw [par0_spec,e0_of_col v.tag,e0_of_col (v.track.atCol 0 (Nat.zero_le _))]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem first : par M 1 (p+2) = some p := by
  rw [par,v.base,climb,e1_of_col (v.track.atCol 0 (Nat.zero_le _)),e1_of_col v.tag,
    if_neg (by simp),v.north,climb,e1_of_col v.root,if_pos (by simp)]

theorem only : children M (p+1) = [p+2] := by
  have := v.track.len
  have := v.endAt
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (by simp)
  intro i
  rw [children_between (by rw [e0_of_col v.tag]) (show p+1 < t by omega) (by omega)
    (fun h => by rw [v.stop h];omega) (fun _ => e0_of_col (v.track.atCol 0 (Nat.zero_le _)))
    (fun i hi hl => by rw [v.high hi hl];omega),List.mem_singleton]
  constructor
  · rintro ⟨hi,hl,he⟩;rw [v.high hi hl] at he;omega
  rintro rfl;exact ⟨by omega,by omega,e0_of_col (v.track.atCol 0 (Nat.zero_le _))⟩

end View

theorem expand_top (n k : Nat) : expand (top n) k = runs 0 0 n k := by
  let N := top n
  let B := cell 0 0 n
  have he : N.length-1 = B.length := by simp [N,top,B]
  have hl : N.length = B.length+1 := by simp [N,top,B]
  have hm : B.length = 2+(n+1) := by simp [B,cell];omega
  have v : View N 0 0 0 n B.length := view (P := []) (Q := [(1,1,1)]) rfl (fun _ => rfl)
  have hc : col N B.length = (1,1,1) := Blocks.col_right B [(1,1,1)] 0
  have ha : Mountain.Above N 0 B.length 1 := by
    refine ⟨by omega,?_⟩
    intro i hi hi'
    rcases (show 1 ≤ i by omega).eq_or_lt with rfl|hi
    · exact (e0_of_col v.tag).symm.le
    rw [v.high hi hi'];omega
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = B ++ [(1,1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some 0 := by
    rw [ht,he,par,Mountain.above_tag ha v.root hc,climb,if_pos (by rw [e2_of_col v.root,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N 0 B.length 1 1 j = cell j j n := by
    have h (u : Nat) (hu : u < B.length) :
        TRIO.le1 N 0 u ∧ col (cell j j n) u =
          (entry N 0 u+j,entry N 1 u+j,entry N 2 u) := by
      cases u with
      | zero =>
        rw [e0_of_col v.root,e1_of_col v.root,e2_of_col v.root,Nat.zero_add]
        exact ⟨TRIO.le1_refl (by omega),rfl⟩
      | succ u =>
        have ho (h : par N 1 (u+1) = some 0) : TRIO.le1 N 0 (u+1) :=
          ⟨by omega,by omega,.single ((par1_iff N (by omega : u+1 < N.length)).mp h)⟩
        cases u with
        | zero =>
          refine ⟨ho v.tag_one,?_⟩
          rw [e0_of_col v.tag,e1_of_col v.tag,e2_of_col v.tag,Nat.add_comm 1];rfl
        | succ u =>
          have hu' : u ≤ n := by omega
          have hh := v.track.atCol u hu'
          rw [show 0+2+u = u+1+1 by omega] at hh
          refine ⟨ho (by rw [show u+1+1 = 0+2+u by omega];exact v.track.first v.first hu'),?_⟩
          rw [e0_of_col hh,e1_of_col hh,e2_of_col hh,cell,
            show u+1+1 = [(j,j,0),(j+1,j+1,1)].length+u by simp;omega,
            Blocks.col_right,rail_col (by omega)]
          simp;omega
    apply List.ext_getElem (by simp [cell,hm];omega)
    intro u hu hu'
    obtain ⟨h1,h2⟩ := h u (by simpa using hu)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu'] at h2
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,
      Nat.zero_add,← entry_eq]
    rw [if_pos (by simpa using h1)]
    exact h2.symm
  change expand N k = _
  rw [expand_eq_gexp _ k (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,ht,he]
  simp only [← entry_eq,e0_of_col hc,e0_of_col v.root,e1_of_col hc,e1_of_col v.root]
  simp [TRIO.gexp,TRIO.gcopies,hg,runs]

#print axioms expand_top
end Ytosk.Inverse.Index.OmegaTower
