import Inverse.OmegaActual

/-! # Ending a horizontal repetition at the first column of the next block -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

@[simp] theorem train_len (d r n m : Nat) : (train d r n m).length = (n+3)*m := by
  induction m generalizing d with
  | zero => rw [Nat.mul_zero];rfl
  | succ m ih => rw [train_next,List.length_append,ih,cell_len,Nat.mul_succ,Nat.add_comm]

def capped (d r n j : Nat) :=
  train d r n (j+1) ++ [(d+(n+3)*(j+1),r,0)]

theorem snoc (d r n j : Nat) :
    train d r n (j+1) = train d r n j ++ cell (d+(n+3)*j) r n := by
  rw [train,copies,List.range_succ,List.flatMap_append,List.flatMap_singleton,shift_cell,Nat.mul_comm j]
  rfl

theorem tip_eq (d r n j : Nat) :
    capped d r n j = (train d r n (j+2)).take ((n+3)*(j+1)+1) := by
  rw [snoc,List.take_append,train_len,List.take_of_length_le (by rw [train_len];omega),
    Nat.add_sub_cancel_left];rfl

theorem train_tip (he : M = P ++ capped d r n j) : Train M P.length d r n j := by
  let L := train d r n (j+1)
  let q := d+(n+3)*(j+1)
  have hh : M = P ++ L ++ [(q,r,0)] := by rw [he,capped,← List.append_assoc]
  have hl : M.length = P.length + L.length + 1 := by rw [hh,List.length_append,List.length_append];rfl
  refine ⟨by change P.length+L.length ≤ _;omega,?_,?_⟩
  · intro i hi hi'
    by_cases hu : i < (P++L).length
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [← entry_take _ _ hu,hh,List.take_left,Blocks.ent_right,train_depth (by rw [List.length_append] at hu;exact Nat.lt_of_add_lt_add_left hu),
          Nat.add_sub_cancel_left]
    have hv : i = (P++L).length := by rw [List.length_append] at hu ⊢;omega
    rw [hv,hh,show entry _ 0 (P++L).length = q from Blocks.ent_right (P++L) [(q,r,0)] 0 0,
      List.length_append,Nat.add_sub_cancel_left]
    unfold q L;rw [train_len]
  intro i hi
  rw [← col_take _ (by rw [List.length_append];exact Nat.add_lt_add_left hi _ : P.length+i < (P++L).length),
      hh,List.take_left,Blocks.col_right]

theorem Context.leaf (h : Context M ρ p r) (hc : Cons M ρ) (hl : p+1 = M.length)
    (he : col M p = (d,r,0)) : ρ.o p = Om (natT r) := by
  have hv : ρ.v p = natT r := by
    rw [(hc _ (by omega : p < M.length)).2,vRhs,e1_of_col he,e2_of_col he]
    by_cases hz : r = 0
    · rw [if_pos hz,hz];rfl
    obtain ⟨q,hq,hv,hv',hh⟩ := h.resolve_left hz
    have hp : par M 1 p = some q := by
      rw [par1_some_iff,e1_of_col he]
      exact ⟨hq,by omega,fun i hi hi' => (hh _ hi hi').1⟩
    rw [if_neg hz,if_pos rfl,hp,vOpt,hv',upg,if_pos (.inr (.inr hl))]
    change sf (add _ one) = _
    rw [nat_succ,idx,Nat.sub_add_cancel (by omega),sf_ot (isOT_natT _)]
  rw [(hc _ (by omega : p < M.length)).1,oRhs,hv,children_last_nil hl,List.map_nil,sumN_nil]
  exact sf_ot (isOT_om.mpr (isOT_natT _))

theorem tip_step (h : Train M p d r n j) (hc : Cons M ρ) (ctx : Context M ρ p r)
    (ht : p+(n+3) < M.length) : entry M 2 (p+(n+3)) = 0 ∧ ρ.o (p+(n+3)) = original n r j → ρ.o p = original n r (j+1) := by
  have hv := ctx.sub hc (by omega) h.root h.tag
  rintro ⟨hz,hh⟩
  have ho := exact_node n r j r
  rw [next_original]
  rw [exactArg,tower,← tower_move] at ho ⊢
  apply h.through (x := psi wT (original n r j) z) hc hv _ ho
  have hu : isOT (psi wT (original n r j) z) = true := by
    have ha (t : T) (l : Nat) (hh : isOT (tower wT t l) = true) : isOT t = true := by
      induction l with
      | zero => exact hh
      | succ l ih => exact ih (isOT_arg hh)
    exact ha _ (n+1) (isOT_arg ho)
  rw [show p+(n+3) = p+2+n+1 by omega] at hz hh
  rw [(hc _ (by omega : p+2+n < M.length)).1,oRhs,h.raised hc hv le_rfl (by omega) hz,
    h.only (by omega) (by omega),List.map_singleton,Lift.clean hz,hh,sumN_single (isOT_arg hu)]
  exact sf_ot hu

theorem tip_read (h : Train M p d r n j) (hc : Cons M ρ) (ctx : Context M ρ p r)
    (hl : p+(n+3)*(j+1)+1 = M.length)
    (he : col M (p+(n+3)*(j+1)) = (q,r,0)) : ρ.o p = original n r (j+1) := by
  induction j generalizing d p with
  | zero =>
    have ht : p+(n+3) < M.length := by rw [Nat.mul_succ] at hl;omega
    have hs := h.advance ctx ht
    apply tip_step h hc ctx ht
    rw [Nat.mul_one] at he hl
    exact ⟨e2_of_col he,hs.leaf hc hl he⟩
  | succ j ih =>
    have ht : p+(n+3) < M.length := by rw [Nat.mul_succ] at hl;omega
    have hs := h.advance ctx ht
    apply tip_step h hc ctx ht
    rw [Nat.mul_succ (n+3) (j+1),show p+((n+3)*(j+1)+(n+3)) = p+(n+3)+(n+3)*(j+1) by omega] at hl he
    exact ⟨e2_of_col h.more.root,ih h.more hs hl he⟩


#print axioms tip_read
end Ytosk.Inverse.Index.OmegaTower
