import Inverse.SuccExact

/-! # Ending a run immediately before a repeated marker -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)


@[simp] theorem train_len (d r n j : Nat) : (train d r n j).length = (n+2)*j := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih => rw [train_next,List.length_append,cell_len,ih,Nat.mul_succ,Nat.add_comm]

theorem tipped_depth (hi : i < (tipped d r n j).length) :
    entry (tipped d r n j) 0 i = d+i := by
  rw [tipped] at hi ⊢
  by_cases hl : i < (train d r n j).length
  · rw [← entry_take _ _ hl,List.take_left,train_depth hl]
  rw [show i = (train d r n j).length+0 by rw [List.length_append,List.length_singleton] at hi;omega,
    Blocks.ent_right,train_len];rfl

namespace Train
variable (h : Train M p d r n j t)
include h

theorem end_parent (hl : t = p+(n+2)*(j+1)+1)
    (hr : entry M 1 (t-1) = r) : par M 1 (t-1) = par M 1 p := by
  induction j generalizing p d with
  | zero =>
    have ht : t-1 = p+(n+2) := by omega
    conv => lhs; rw [par]
    conv => rhs; rw [par]
    rw [hr,e1_of_col h.root,ht]
    exact h.skip le_rfl (by omega) (fun _ hk => decide_eq_false (not_lt_of_ge (h.plain hk).1))
  | succ j ih =>
    rw [Nat.mul_succ] at hl
    rw [ih h.more (by omega)]
    conv => lhs; rw [par]
    conv => rhs; rw [par]
    rw [e1_of_col h.more.root,e1_of_col h.root]
    exact h.skip le_rfl (by omega) (fun _ hk => decide_eq_false (not_lt_of_ge (h.plain hk).1))

theorem end_read (hc : Cons M ρ) (hv : ρ.v p = a) (hl : t = p+(n+2)*(j+1)+1)
    (hz : entry M 2 (t-1) = 0) (hx : ρ.o (t-1) = Om x)
    (ho : isOT (endValue a x n (j+1)) = true) :
    ρ.o p = endValue a x n (j+1) := by
  induction j generalizing p d with
  | zero =>
    rw [end_step] at ho ⊢
    have ht : t-1 = p+(n+2) := by omega
    rw [ht] at hz hx
    exact h.through (x := Om x) hc hv (.inr ⟨by omega,hz,hx⟩) ho
  | succ j ih =>
    rw [end_step] at ho ⊢
    rw [Nat.mul_succ] at hl
    exact h.through hc hv (.inr ⟨by have := h.more.size;omega,e2_of_col h.more.root,
      ih h.more ((h.again h.more hc).trans hv) (by omega) (base_ot (isOT_arg ho))⟩) ho

end Train

theorem stopped (he : M = P ++ tipped d r n (j+1) ++ Q) (hs : entry Q 0 0 ≤ d) :
    Train M P.length d r n j (P.length+(n+2)*(j+1)+1) := by
  have ht : P.length+(n+2)*(j+1)+1 = (P ++ tipped d r n (j+1)).length := by
    simp [tipped,Nat.add_assoc]
  rw [ht]
  refine ⟨by rw [he];simp,fun _ => by rw [he];exact (Blocks.ent_right _ _ 0 0).trans_le hs,
    by simp [tipped],?_,?_⟩
  · intro i hi hl
    rw [← entry_take _ _ hl,he,List.take_left]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [List.length_append] at hl
    rw [Blocks.ent_right,tipped_depth (Nat.lt_of_add_lt_add_left hl),Nat.add_sub_cancel_left]
  intro i hi
  rw [he,List.append_assoc,Blocks.col_right,tipped,List.append_assoc,← col_take _ hi,List.take_left]

#print axioms Train.end_read
#print axioms stopped
end Ytosk.Inverse.Index.SuccTower
