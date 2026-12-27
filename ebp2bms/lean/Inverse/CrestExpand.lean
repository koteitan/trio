import Inverse.RampEnd

/-! # Copying an entire block with a common row-one parent -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Climb (ramp pair tip)
open Normal (block)
open Mountain (Between)
variable {A B L M N : Mat} {d r i j k n m : Nat}

theorem common_parent (hd : col N m = (d,r,0))
    (hc : ∀ j, m < j → j < N.length → d < entry N 0 j ∧ entry N 1 j = r+1)
    (hi : m < i) (hl : i < N.length) : par N 1 i = some m := by
  have ha (j : Nat) (hh : m ≤ j) (hj : j < N.length) : Anc0 N m j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases hh.eq_or_lt with rfl|hh
      · exact .refl _
      have he := (e0_of_col hd).trans_lt (hc _ hh hj).1
      obtain ⟨u,hu⟩ := par0_exists ⟨_,hh,he⟩
      obtain ⟨hh',_,hb⟩ := (par0_spec _).mp hu
      exact .step hu (ih u hh' (le_of_not_gt fun h => he.not_ge (hb _ h hh)) (by omega))
  obtain ⟨j,hj,hm,_⟩ := par1_near (ha i hi.le hl) hi.ne (by rw [e1_of_col hd,(hc _ hi hl).2];omega)
  rcases hm.eq_or_lt with rfl|hh
  · exact hj
  have := ((par1_some_iff _ _ _).mp hj).2.1
  rw [(hc _ hh ((par_lt _ _ _ _ hj).trans hl)).2,(hc _ hi hl).2] at this
  exact (lt_irrefl _ this).elim

def part (d r : Nat) (L : Mat) := (d,r,0)::TRIO.shiftr01 d r L
def repeatPart (d r : Nat) (L : Mat) (n : Nat) :=
  (List.range n).flatMap fun j => part (d+j) (r+j) L

theorem repeat_next (d r n : Nat) (L : Mat) :
    repeatPart d r L (n+1) = part d r L ++ repeatPart (d+1) (r+1) L n := by
  simp [repeatPart,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem expand_part (A : Mat) (d r n : Nat) (L : Mat)
    (h : ∀ q ∈ L, 0 < q.1 ∧ q.2.1 = 1) :
    expand (A ++ (part d r L ++ [(d+1,r+1,1)])) n = A ++ repeatPart d r L n := by
  let B := part d r L
  let N := A ++ (B ++ [(d+1,r+1,1)])
  let m := A.length
  have hl : N.length = m+B.length+1 := by simp [N,m,Nat.add_assoc]
  have hb : B.length = L.length+1 := by simp [B,part,TRIO.shiftr01]
  have he : N.length-1 = m+B.length := by omega
  have hd : col N m = (d,r,0) := Blocks.col_right A (B++[(d+1,r+1,1)]) 0
  have ht : col N (m+B.length) = (d+1,r+1,1) := by
    rw [show N = A ++ B ++ [(d+1,r+1,1)] by simp [N],← show (A ++ B).length = m+B.length from List.length_append]
    exact Blocks.col_right _ [(d+1,r+1,1)] 0
  have hh (i : Nat) (hi : i < L.length) : col N (m+(i+1)) =
      (L[i].1+d,L[i].2.1+r,L[i].2.2) := by
    rw [show m = A.length from rfl]
    unfold N
    rw [Blocks.col_right,← col_take _ (by rw [hb];omega : i+1 < B.length),List.take_left]
    simp [B,part,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hi]
  have hc (i : Nat) (hi : m < i) (hj : i < N.length) : d < entry N 0 i ∧ entry N 1 i = r+1 := by
    rcases (show i ≤ m+B.length by omega).eq_or_lt with rfl|hg
    · rw [e0_of_col ht,e1_of_col ht];omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hj' : j < L.length := by omega
    have hx := h _ (List.getElem_mem hj')
    rw [show m+1+j = m+(j+1) by omega,e0_of_col (hh j hj'),e1_of_col (hh j hj')]
    omega
  have hs : TRIO.srow N (N.length-1) = 2 := by
    simp [TRIO.srow,he,← entry_eq,e2_of_col ht]
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some m := by
    rw [hs,he,par,common_parent hd hc (by omega) (by omega),climb,if_pos (by rw [e2_of_col hd,e2_of_col ht];decide)]
  have hg (j : Nat) : TRIO.gcopy N m B.length 1 1 j = part (d+j) (r+j) L := by
    apply List.ext_getElem (by simp [part,TRIO.shiftr01,hb])
    intro i hi _
    have hi' : i < L.length+1 := by simpa [hb] using hi
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    cases i with
    | zero =>
      simp [part,e0_of_col hd,e1_of_col hd,e2_of_col hd,TRIO.le1_refl (by omega : m < N.length)]
    | succ i =>
      have hx := hh i (by omega)
      have hu : TRIO.le1 N m (m+(i+1)) :=
        ⟨by omega,by omega,.single ((par1_iff N (by omega : m+(i+1)<N.length)).mp
          (common_parent hd hc (by omega) (by omega)))⟩
      simp [part,TRIO.shiftr01,hu,e0_of_col hx,e1_of_col hx,e2_of_col hx,Nat.add_assoc]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col ht] at this;omega) hp,hs,he]
  have hz : N.take m = A := List.take_left
  simp only [← entry_eq,e0_of_col ht,e0_of_col hd,e1_of_col ht,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,repeatPart]


def duo : Mat := [(1,1,1),(2,1,0)]

theorem part_duo (d r : Nat) : part d (r+1) duo = block r d (pair d r) := by
  simp [part,duo,TRIO.shiftr01,block,pair,tip,Nat.add_comm];omega

theorem repeat_duo (d r n : Nat) : repeatPart d (r+1) duo n = ramp d r n := by
  induction n generalizing d r with
  | zero => rfl
  | succ n ih =>
    rw [repeat_next,part_duo,ih,ramp];simp [block]

theorem expand_crest (A : Mat) (d r n : Nat) :
    expand (A ++ block r d (crest (d+1) r)) n = A ++ ramp d r n := by
  have h := expand_part A d (r+1) n duo (by simp [duo])
  rw [repeat_duo,part_duo] at h
  exact h

theorem between_crest (A : Mat) (d r n : Nat) :
    Between (A ++ block r d (crest (d+1) r)) (A ++ ramp d r (n+1)) n := by
  refine ⟨[],part (d+(n+1)) (r+1+(n+1)) duo,?_,?_⟩
  · rw [expand_crest,List.append_nil]
  rw [expand_crest,← repeat_duo,← repeat_duo]
  simp [repeatPart,List.range_succ]

#print axioms between_crest
end Ytosk.Inverse.Ramp

