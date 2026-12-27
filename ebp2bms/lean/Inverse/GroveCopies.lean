import Inverse.GroveAfter

/-! # The first two columns rise together, and a zero stays zero -/
namespace Ytosk.Inverse.Grove
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
namespace AfterPeak
open Peak (top pair)
open Mountain (bare bare_row bare_weight bare_bundle)
variable {S : Cargo}

open Mountain (Above above_append above_tag Copies printCol row_floor)
open Normal (block)

theorem copy_top (he : N = A ++ top r (d+1) ++ R)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (top r (d+1)) (top (r+j) (d+j+1)) := by
  have ha : N = A ++ core (d+1) r ++ ((d+2,0,0)::R) := by simp [he,core,top]
  have hh := March.copy_core ha hc hp j
  have hl : col N (A.length+2) = (d+2,0,0) := by
    rw [he,← col_take _ (by simp [top] : A.length+2 < (A++top r (d+1)).length),List.take_left]
    exact Blocks.col_right _ _ 2
  have hn : ¬ TRIO.le1 N p (A.length+2) := by
    rintro ⟨_,_,ht⟩
    have := hp.1
    generalize hu : A.length+2 = k at ht hl
    cases ht with
    | refl => omega
    | tail _ hh =>
      have hv := hh.2.2.2.1
      rw [← entry_eq,← entry_eq,e1_of_col hl] at hv;omega
  refine hh.join (Q:=[(d+2,0,0)]) (R:=[(d+j+2,0,0)]) (Copies.single ?_)
  change (d+j+2,0,0) = printCol N p (A.length+2) j
  rw [printCol,if_neg hn,e0_of_col hl,e1_of_col hl,e2_of_col hl];simp [Nat.add_right_comm]

theorem form_floor (d r : Nat) (S : Cargo) : Floor d (form S r d) := by
  have hh : Layout d [] := ⟨by simp,by simp⟩
  have hf : Floor d (row d r S) := by
    intro i;simpa using (row_floor hh r S (i:=i))
  rintro (_|_|_|j) hj
  · exact le_rfl
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  exact hf (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))

theorem copy (he : N = A ++ form S r (d+1) ++ R) (hs : Sound S)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (form S r (d+1)) (form S (r+j) (d+j+1)) := by
  have ha : N = A ++ top r (d+1) ++ (row (d+1) r S ++ R) := by simp [he,form]
  have hh := copy_top ha hc hp j
  have hf : Floor (d+1) (top r (d+1)) := by
    intro i;simpa [form,row] using form_floor (d+1) r [] (i:=i)
  have hb := above_append ha hp hf
  rw [form,← List.append_assoc] at he
  have hr := Mountain.copy_row he hs hc hb j
  rw [List.length_append,show d+1+j = d+j+1 by omega] at hr
  exact hh.join hr

def unit (d r : Nat) (S : Cargo) := (d,r,0)::form S r (d+1)


theorem expand_unit (hs : Sound S) (A : Mat) (d r n : Nat) :
    expand (A ++ unit d r S ++ [(d+1,r+1,1)]) n =
    A ++ (List.range n).flatMap (fun j => unit (d+j) (r+j) S) := by
  let B := unit d r S
  let M := A ++ B
  let N := M ++ [(d+1,r+1,1)]
  have hl : M.length = A.length+B.length := List.length_append
  have hm : A.length < M.length := by rw [hl];simp [B,unit]
  have hn : N.length = M.length+1 := by simp [N]
  have he : N.length-1 = M.length := by omega
  have hd : col N A.length = (d,r,0) := by
    rw [← col_take _ hm,show N.take M.length = M from List.take_left]
    exact Blocks.col_right A B 0
  have hc : col N M.length = (d+1,r+1,1) := Blocks.col_right M [(d+1,r+1,1)] 0

  let F := A++[(d,r,0)]
  have hw : N = F ++ form S r (d+1) ++ [(d+1,r+1,1)] := by simp [F,N,M,B,unit]
  have ha : Above N A.length F.length (d+1) := by
    simp [F,Above];intro l h h';omega
  have hx := above_append hw ha (form_floor _ _ _)
  rw [show F ++ form S r (d+1) = M by simp [M,B,unit,F]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hpar : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unit (d+j) (r+j) S := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]

    have h2 := copy hw hs hd ha j
    rw [show F.length = A.length+1 by simp [F]] at h2
    have hg : Copies N A.length A.length j B (unit (d+j) (r+j) S) := h1.join h2
    apply List.ext_getElem (by simp [hg.1])
    intro u hu hu'
    have hh := hg.2 u (by simpa using hu)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unit (d+j) (r+j) S)[u] = printCol N A.length (A.length+u) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+u)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hpar,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,hl]



theorem copies (hs : Sound S) : Rise.Copies (form S) := by
  intro P d r n
  have he := expand_unit hs P d (r+1) n
  simpa [unit,Rise.chain,block,Rise.append,Nat.add_right_comm] using he

#print axioms copies
end AfterPeak
end Ytosk.Inverse.Grove
