import Inverse.ArchRead

/-! # Copies at the rising finite indices -/
namespace Ytosk.Inverse.Arch
open T Levels Forest 
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Grove.Peak (top)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Mountain (Copies printCol Above above_append above_tag row_floor copy_row)
open Groups (Sound)
variable {p : Nat} {m : Count}

theorem chain_floor (d r : Nat) (m : Count) : Floor d (chain d r m) := by
  have h : Layout d [] := ⟨by simp,by simp⟩
  intro i;simpa [train,row] using train_floor h r m [] (i:=i)

theorem copy_chain (he : N = A ++ chain (d+1) r m ++ R)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (chain (d+1) r m) (chain (d+j+1) (r+j) m) := by
  unfold chain at he ⊢
  generalize m.triples = h at he ⊢
  induction h generalizing A with
  | zero => exact March.copy_chain he hc hp j
  | succ k ih =>
    rw [many_next,List.append_assoc] at he
    rw [many_next,many_next,List.append_assoc,List.append_assoc]
    have hh : N = A ++ top r (d+1) ++
        ((many (top r (d+1)) k ++ March.chain (d+1) r m.pairs) ++ R) := by simp [he]
    have hf : Floor (d+1) (top r (d+1)) := by
      intro i;simpa [Grove.AfterPeak.form,row] using Grove.AfterPeak.form_floor (d+1) r [] (i:=i)
    have ht := ih (A := A++top r (d+1)) (above_append hh hp hf) (by simp [hh])
    rw [List.length_append] at ht
    exact (Grove.AfterPeak.copy_top hh hc hp j).join ht


section
variable {L : Cargo}
def unit (d r : Nat) (k : Count) (L : Cargo) := [(d,r,0)] ++ chain (d+1) r k ++ row (d+1) r L

def rises (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :=
  (List.range n).flatMap fun j => unit (d+j) (r+j) k L

theorem rises_next (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = unit d r k L ++ rises (d+1) (r+1) k L n := by
  simp [rises,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem rises_end (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = rises d r k L n ++ unit (d+n) (r+n) k L := by
  simp [rises,List.range_succ]


theorem expand_with (A : Mat) (d r : Nat) (k : Count) (n : Nat)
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


theorem expand_bare (A : Mat) (d r : Nat) (k : Count) (n : Nat) (hs : Sound L) :
    expand (A ++ unit d r k L ++ [(d+1,r+1,1)]) n = A ++ rises d r k L n :=
  expand_with A d r k n (fun he => copy_row he hs)

#print axioms expand_bare
end
end Ytosk.Inverse.Arch
