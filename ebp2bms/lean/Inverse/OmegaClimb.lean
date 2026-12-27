import Inverse.OmegaSeed

/-! # Reading an arbitrary nonempty initial part of the last train -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)


theorem one_part (he : M = P ++ (cell d r n).take l)
    (hl : 0 < l) (hu : l ≤ (cell d r n).length) (hc : Cons M ρ)
    (ctx : Context M ρ P.length r) :
    ∃ x, Lower n r x ∧ ρ.o P.length = psi (natT r) x z ∧
      (l < (cell d r n).length → x < peak n r) := by
  have hs : M.length = P.length + l := by
    rw [he,List.length_append,List.length_take,min_eq_left hu]
  have h0 : col M P.length = (d,r,0) := by
    rw [he,show col (P ++ _) P.length = _ from Blocks.col_right P ((cell d r n).take l) 0,col_take _ hl];rfl
  by_cases h : l = 1
  · have hp : z < peak n r := z_lt_psi _ _ _
    exact ⟨z,⟨rfl,by simp,hp.le⟩,ctx.leaf hc (by omega) h0,fun _ => hp⟩
  have h1 : col M (P.length+1) = (d+1,r+1,1) := by
    rw [he,Blocks.col_right,col_take _ (by omega : 1 < l)];rfl
  have hv := ctx.sub hc (by omega) h0 h1
  rcases hu.eq_or_lt with hh|hh
  · rw [hh,List.take_length] at he
    have he' : M = P ++ runs d r n (0+1) := by
      simpa [runs_next,show runs (d+1) (r+1) n 0 = [] from rfl] using he
    exact ⟨_,lower_full n r,read he' hc hv,by omega⟩
  obtain ⟨x,hx,hv'⟩ := short (k := 0) he hl hu (by omega) hc hv
  exact ⟨_,⟨hx.ot,hx.high,hx.lt.le⟩,hv',fun _ => hx.lt⟩


theorem climb_step (h : Train M p d r n 0) (hc : Cons M ρ) (ctx : Context M ρ p r)
    (ht : p+(n+3) < M.length) (hz : entry M 2 (p+(n+3)) = 0)
    (hx : Lower n r x) (hh : ρ.o (p+(n+3)) = psi (natT r) (climbArg n r x q) z) :
    ρ.o p = psi (natT r) (climbArg n r x (q+1)) z := by
  have hv := ctx.sub hc (by omega) h.root h.tag
  have ho := hx.node_ot (q+1)
  rw [climbArg,tower,← tower_move] at ho ⊢
  apply h.through (x := psi wT (psi (natT r) (climbArg n r x q) z) z) hc hv _ ho
  have hu : isOT (psi wT (psi (natT r) (climbArg n r x q) z) z) = true := by
    have ha (t : T) (l : Nat) (hh : isOT (tower wT t l) = true) : isOT t = true := by
      induction l with
      | zero => exact hh
      | succ l ih => exact ih (isOT_arg hh)
    exact ha _ (n+1) (isOT_arg ho)
  rw [show p+(n+3) = p+2+n+1 by omega] at hz hh
  rw [(hc _ (by omega : p+2+n < M.length)).1,oRhs,h.raised hc hv le_rfl (by omega) hz,
    h.only (by omega) (by omega),List.map_singleton,Lift.clean hz,hh,sumN_single (isOT_arg hu)]
  exact sf_ot hu


theorem portion {M P : Mat} {ρ : Valn} {d r n j l : Nat} (he : M = P ++ (train d r n (j+1)).take l)
    (hl : 0 < l) (hu : l ≤ (train d r n (j+1)).length) (hc : Cons M ρ)
    (ctx : Context M ρ P.length r) :
    ∃ y, Partial (n+1) r 0 y ∧ ρ.o P.length = psi (natT r) y z ∧
      (l < (train d r n (j+1)).length → y < climbArg n r (peak n r) j) ∧
      ∃ x q, Lower n r x ∧ y = climbArg n r x q := by
  by_cases h : l ≤ (cell d r n).length
  · rw [train_next,List.take_append_of_le_length h] at he
    obtain ⟨x,hx,ho,hs⟩ := one_part he hl h hc ctx
    refine ⟨_,hx.partialAt 0,ho,?_,_,0,hx,rfl⟩
    intro hlt
    cases j with
    | zero =>
      rw [train_next,show train (d+(n+3)) r n 0 = [] from rfl,List.append_nil] at hlt
      exact hs hlt
    | succ j => exact hx.le.trans_lt (climb_limit n r (Nat.succ_pos j))
  cases j with
  | zero => rw [train_next,show train (d+(n+3)) r n 0 = [] from rfl,List.append_nil] at hu;omega
  | succ j =>
    let L := cell d r n
    let R := train (d+(n+3)) r n (j+1)
    let A := P ++ L
    let m := l-L.length
    have ha : A.length = P.length+(n+3) := by simp [A,L]
    have hm : 0 < m := Nat.sub_pos_of_lt (by unfold L;omega)
    have hu' : m ≤ R.length := by
      rw [train_next,List.length_append] at hu
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm];exact hu)
    have hh : M = A ++ R.take m := by
      rw [train_next,List.take_append,List.take_of_length_le (by omega),← List.append_assoc] at he
      exact he
    have ht : P.length+(n+3) < M.length := by
      rw [hh,← ha,show (A ++ R.take m).length = A.length + (R.take m).length from List.length_append,List.length_take,min_eq_left hu'];omega
    have hv : Train M P.length d r n 0 := by
      have hl' : train d r n (0+1) = L := by
        rw [train_next,show train (d+(n+3)) r n 0 = [] from rfl,List.append_nil]
      constructor
      · rw [hl',show P.length+L.length = A.length from List.length_append.symm,ha];exact ht.le
      · intro i hi hi'
        obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [he,List.length_append,List.length_take] at hi'
        have hp := lt_min_iff.mp (Nat.lt_of_add_lt_add_left hi')
        rw [he,Blocks.ent_right,entry_take _ _ hp.1,train_depth hp.2,Nat.add_sub_cancel_left]
      intro i hi
      rw [hl'] at hi ⊢
      have hi' : P.length+i < A.length := by
        rw [show A.length = P.length+L.length from List.length_append];omega
      rw [← col_take _ hi',hh,List.take_left]
      exact Blocks.col_right _ _ _
    have hs := hv.advance ctx ht
    rw [← ha] at hs
    obtain ⟨_,_,ho,hs',x,q,hx,rfl⟩ := portion hh hm hu' hc hs
    have hz : col M A.length = (d+(n+3),r,0) := by
      rw [hh,show col (A ++ _) A.length = _ from Blocks.col_right A (R.take m) 0,col_take _ hm]
      unfold R;rw [train_next];rfl
    rw [ha] at hz ho
    refine ⟨_,hx.partialAt (q+1),climb_step hv hc ctx ht (e2_of_col hz) hx ho,?_,_,_,hx,rfl⟩
    intro hl'
    rw [train_next,List.length_append] at hl'
    have hlt : m < R.length := by unfold m L R;omega
    rw [climbArg,climbArg]
    exact tower_rise (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hs' hlt⟩)) _
termination_by j
decreasing_by omega

#print axioms portion
end Ytosk.Inverse.Index.OmegaTower

