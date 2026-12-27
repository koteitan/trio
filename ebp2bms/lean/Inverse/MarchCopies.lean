import Inverse.MarchRead
import Inverse.PortCopies

/-! # Copying any number of pairs before a row of boxes -/
namespace Ytosk.Inverse.March
open T Levels Forest Graft
open Stack (Tree Roots)
open Principal (standard)
open Mountain (upper row bare weight)
open Ramp (ridge prior)
open Port (core)
open Locate (Readable Line roundTrip)
variable {n k i j d r : Nat} {x y a b : T} {M N : Mat}

open Badge (Layout Floor)
open Mountain (Copies Above above_tag above_append printCol copy_row row_floor Cargo)
open Groups (Sound)
variable {L S : Cargo} {A R : Mat} {p : Nat}

theorem core_floor (d r : Nat) : Floor d (core d r) := by
  rintro (_|_|j) hj
  · exact le_rfl
  · exact Nat.le_succ _
  simp [core] at hj

theorem chain_floor (d r k : Nat) : Floor d (chain d r k) := by
  induction k with
  | zero => simp [chain,Floor]
  | succ k ih =>
    rintro (_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    exact ih (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))

theorem copy_core (he : N = A ++ core (d+1) r ++ R)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (core (d+1) r) (core (d+j+1) (r+j)) := by
  let i := A.length
  have ht (t : Nat) (ht : t < 2) : col N (i+t) = col (core (d+1) r) t := by
    rw [he,← col_take _ (by rw [List.length_append];exact Nat.add_lt_add_left ht _ :
      i+t < (A++core (d+1) r).length),List.take_left]
    exact Blocks.col_right _ _ _
  have he1 : col N i = (d+1,r+1,1) := ht 0 (by decide)
  have he2 : col N (i+1) = (d+2,r+1,0) := ht 1 (by decide)
  have hl : i+2 ≤ N.length := by rw [he,List.length_append,List.length_append];exact Nat.le_add_right _ _
  have h0 : p < i := hp.1
  have hp1 : par N 0 i = some p := by
    rw [par0_spec,e0_of_col hc,e0_of_col he1];exact ⟨hp.1,by omega,hp.2⟩
  have hp2 : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col he1,e0_of_col he2];exact ⟨by omega,by omega,fun l h h' => by omega⟩
  have h1 : TRIO.le1 N p i :=
    ⟨by omega,by omega,.single ((par1_iff N (by omega : i < N.length)).mp (above_tag hp hc he1))⟩
  have h2 : TRIO.le1 N p (i+1) := by
    refine ⟨by omega,by omega,.single ((par1_iff N (by omega : i+1 < N.length)).mp ?_)⟩
    rw [par,hp2,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col he1,e1_of_col he2];omega),
      hp1,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hc,e1_of_col he2];omega)]
  refine ⟨rfl,?_⟩
  intro k hk
  change k < 2 at hk
  change col _ _ = printCol N p (i+k) j
  interval_cases k
  · change (d+j+1,r+j+1,1) = printCol N p i j
    rw [printCol,if_pos h1,e0_of_col he1,e1_of_col he1,e2_of_col he1];simp [Nat.add_right_comm]
  · change (d+j+2,r+j+1,0) = _
    rw [printCol,if_pos h2,e0_of_col he2,e1_of_col he2,e2_of_col he2];simp [Nat.add_right_comm]

theorem copy_chain (he : N = A ++ chain (d+1) r k ++ R)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (chain (d+1) r k) (chain (d+j+1) (r+j) k) := by
  induction k generalizing A with
  | zero => exact ⟨rfl,fun i hi => by contradiction⟩
  | succ k ih =>
    have hh : N = A ++ core (d+1) r ++ (chain (d+1) r k ++ R) := by simp [he,chain]
    have ht := ih (A := A++core (d+1) r) (by simp [hh]) (above_append hh hp (core_floor _ _))
    rw [List.length_append] at ht
    exact (copy_core hh hc hp j).join ht



def unit (d r k : Nat) (L : Cargo) := [(d,r,0)] ++ chain (d+1) r k ++ row (d+1) r L

def rises (d r k : Nat) (L : Cargo) (n : Nat) :=
  (List.range n).flatMap fun j => unit (d+j) (r+j) k L

theorem rises_next (d r k : Nat) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = unit d r k L ++ rises (d+1) (r+1) k L n := by
  simp [rises,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem rises_end (d r k : Nat) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = rises d r k L n ++ unit (d+n) (r+n) k L := by
  simp [rises,List.range_succ]


theorem expand_with (A : Mat) (d r k n : Nat)
    (copy : ∀ {N A R : Mat} {p : Nat}, N = A ++ row (d+1) r L ++ R →
      col N p = (d,r,0) → Above N p A.length (d+1) → ∀ j,
      Copies N p A.length j (row (d+1) r L) (row (d+1+j) (r+j) L)) :
    expand (A ++ unit d r k L ++ [(d+1,r+1,1)]) n = A ++ rises d r k L n := by
  let B := unit d r k L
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
  let G := F++chain (d+1) r k
  have hw : N = G ++ row (d+1) r L ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unit,G,F]
  have hp : N = F ++ chain (d+1) r k ++ (row (d+1) r L ++ [(d+1,r+1,1)]) := by
    rw [hw,List.append_assoc]
  have ha : Above N A.length F.length (d+1) := by
    simp [F,Above];intro l h h';omega
  have hb : Above N A.length G.length (d+1) := above_append hp ha (chain_floor _ _ _)
  have hf : Floor (d+1) (row (d+1) r L) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r L (i := i))
  have hx := above_append hw hb (fun hi => hf hi)
  rw [show (G ++ row (d+1) r L) = M by simp [M,B,unit,G,F]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hpar : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unit (d+j) (r+j) k L := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]

    have h2 := copy_chain hp hd ha j
    have h3 := copy hw hd hb j
    simp only [G,F,List.length_append,show d+1+j = d+j+1 by omega] at h2 h3
    have hg : Copies N A.length A.length j B (unit (d+j) (r+j) k L) := by
      apply Copies.join (h1.join h2)
      rw [List.length_append,← Nat.add_assoc];exact h3
    apply List.ext_getElem (by simp [hg.1])
    intro u hu hu'
    have hh := hg.2 u (by simpa using hu)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unit (d+j) (r+j) k L)[u] = printCol N A.length (A.length+u) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+u)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hpar,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,rises,hl]


theorem expand_rises (A : Mat) (d r k n : Nat) (hs : Sound L) :
    expand (A ++ unit d r k L ++ [(d+1,r+1,1)]) n = A ++ rises d r k L n :=
  expand_with A d r k n (fun he => copy_row he hs)

#print axioms expand_rises
end Ytosk.Inverse.March
