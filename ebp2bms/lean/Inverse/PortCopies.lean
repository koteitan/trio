import Inverse.PortRead

/-! # Copying the upgraded pair and the row of forests -/
namespace Ytosk.Inverse.Port
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Mountain (Copies Above above_tag above_append printCol row copy_row row_floor Cargo)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
variable {L S : Cargo}

def triple (d r : Nat) : Mat := [(d,r,0),(d+1,r+1,1),(d+2,r+1,0)]

theorem copy_triple (he : N = A ++ triple d r ++ R) (j : Nat) :
    Above N A.length (A++triple d r).length (d+1) ∧
    Copies N A.length A.length j (triple d r) (triple (d+j) (r+j)) := by
  let i := A.length
  have hc (t : Nat) (ht : t < 3) : col N (i+t) = col (triple d r) t := by
    rw [he,← col_take _ (by rw [List.length_append];exact Nat.add_lt_add_left ht _ :
      i+t < (A++triple d r).length),List.take_left]
    exact Blocks.col_right _ _ _
  have he0 : col N i = (d,r,0) := hc 0 (by decide)
  have he1 : col N (i+1) = (d+1,r+1,1) := hc 1 (by decide)
  have he2 : col N (i+2) = (d+2,r+1,0) := hc 2 (by decide)
  have hl : i+3 ≤ N.length := by rw [he,List.length_append,List.length_append];exact Nat.le_add_right _ _
  have hp1 : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col he0,e0_of_col he1];exact ⟨by omega,by omega,fun l h h' => by omega⟩
  have hp2 : par N 0 (i+2) = some (i+1) := by
    rw [par0_spec,e0_of_col he1,e0_of_col he2];exact ⟨by omega,by omega,fun l h h' => by omega⟩
  have h1 : TRIO.le1 N i (i+1) := by
    refine ⟨by omega,by omega,.single ((par1_iff N (by omega : i+1 < N.length)).mp ?_)⟩
    rw [par,hp1,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he0,e1_of_col he1];omega)]
  have h2 : TRIO.le1 N i (i+2) := by
    refine ⟨by omega,by omega,.single ((par1_iff N (by omega : i+2 < N.length)).mp ?_)⟩
    rw [par,hp2,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col he1,e1_of_col he2];omega),
      hp1,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he0,e1_of_col he2];omega)]
  constructor
  · rw [List.length_append]
    change Above N i (i+3) (d+1)
    refine ⟨by omega,?_⟩
    intro l h h'
    rcases (by omega : l = i+1 ∨ l = i+2) with rfl|rfl
    · exact (e0_of_col he1).symm.le
    rw [e0_of_col he2];omega
  refine ⟨rfl,?_⟩
  intro k hk
  change k < 3 at hk
  change col _ _ = printCol N i (i+k) j
  interval_cases k
  · change (d+j,r+j,0) = printCol N i i j
    rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col he0,e1_of_col he0,e2_of_col he0]
  · change (d+j+1,r+j+1,1) = _
    rw [printCol,if_pos h1,e0_of_col he1,e1_of_col he1,e2_of_col he1];simp [Nat.add_right_comm]
  · change (d+j+2,r+j+1,0) = _
    rw [printCol,if_pos h2,e0_of_col he2,e1_of_col he2,e2_of_col he2];simp [Nat.add_right_comm]

def unit (d r : Nat) (L : Cargo) := triple d r ++ row (d+1) r L

def rises (d r : Nat) (L : Cargo) (n : Nat) :=
  (List.range n).flatMap fun j => unit (d+j) (r+j) L

theorem rises_next (d r : Nat) (L : Cargo) (n : Nat) :
    rises d r L (n+1) = unit d r L ++ rises (d+1) (r+1) L n := by
  simp [rises,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem rises_end (d r : Nat) (L : Cargo) (n : Nat) :
    rises d r L (n+1) = rises d r L n ++ unit (d+n) (r+n) L := by
  simp [rises,List.range_succ]

theorem expand_rises (A : Mat) (d r n : Nat) (hs : Sound L) :
    expand (A ++ unit d r L ++ [(d+1,r+1,1)]) n = A ++ rises d r L n := by
  let B := unit d r L
  let M := A ++ B
  let N := M ++ [(d+1,r+1,1)]
  have hl : M.length = A.length+B.length := List.length_append
  have hm : A.length < M.length := by rw [hl];simp [B,unit,triple]
  have hn : N.length = M.length+1 := by simp [N]
  have he : N.length-1 = M.length := by omega
  have hd : col N A.length = (d,r,0) := by
    rw [← col_take _ hm,show N.take M.length = M from List.take_left]
    exact Blocks.col_right A B 0
  have hc : col N M.length = (d+1,r+1,1) := Blocks.col_right M [(d+1,r+1,1)] 0
  have hw : N = (A++triple d r) ++ row (d+1) r L ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unit]
  have hpre : N = A ++ triple d r ++ (row (d+1) r L ++ [(d+1,r+1,1)]) := by rw [hw,List.append_assoc]
  have ha := (copy_triple hpre 0).1
  have hf : Floor (d+1) (row (d+1) r L) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r L (i := i))
  have hx := above_append hw ha (fun hi => hf hi)
  rw [show (A++triple d r ++ row (d+1) r L) = M by simp [M,B,unit]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unit (d+j) (r+j) L := by
    have h1 := (copy_triple hpre j).2
    have h2 := copy_row hw hs hd ha j
    rw [List.length_append,show d+1+j = d+j+1 by omega] at h2
    have hg : Copies N A.length A.length j B (unit (d+j) (r+j) L) := h1.join h2
    apply List.ext_getElem (by simp [hg.1])
    intro k hk hk'
    have hh := hg.2 k (by simpa using hk)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unit (d+j) (r+j) L)[k] = printCol N A.length (A.length+k) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+k)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,rises,hl]

#print axioms expand_rises
end Ytosk.Inverse.Port
