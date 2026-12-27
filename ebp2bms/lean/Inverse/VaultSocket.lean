import Inverse.VaultJointTest

/-! # Restricting the evaluator to the first column of a shifted tree -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

structure Hole (N : Mat) (p : Nat) : Prop where
  size : p < N.length
  zero : entry N 2 p = 0
  below : ∀ i, p < i → i < N.length → entry N 0 p < entry N 0 i
  after : ∀ i j, p ≤ i → i < N.length → upg N i = some j → p < j

namespace Hole
variable (h : Hole N p)
include h

theorem kids (hi : i < p) : children (N.take (p+1)) i = children N i := by
  rw [children_take,List.filter_eq_self]
  intro j hj
  apply decide_eq_true
  obtain ⟨hl,he⟩ := mem_children_iff.mp hj
  by_contra! hn
  exact (h.below j hn hl).not_ge (((par0_spec _).mp he).2.2 p hi hn)

theorem upgrade (i : Nat) : isUpg (N.take (p+1)) i = isUpg N i ∨ p < i := by
  rcases lt_or_ge p i with he|he
  · exact .inr he
  left
  apply Bool.eq_iff_iff.mpr
  rw [isUpg_take N h.size i]
  unfold isUpg
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j,hj,hu⟩
    exact ⟨j,List.mem_range.mpr (lt_trans (Nat.lt_of_succ_lt_succ hj) h.size),by simp [hu]⟩
  rintro ⟨j,hj,hu⟩
  have hh : upg N j = some i := by simpa using hu
  exact ⟨j,Nat.succ_lt_succ (lt_of_not_ge (fun hg => he.not_gt (h.after j i hg (List.mem_range.mp hj) hh))),hh⟩

theorem top (hi : i < p) : topped (N.take (p+1)) i = topped N i := by
  unfold topped
  rw [h.kids hi]
  cases he : (children N i).getLast? with
  | none => rfl
  | some j =>
    have hh := List.mem_of_getLast? he
    rw [← h.kids hi] at hh
    have := (mem_children hh).2
    rw [List.length_take] at this
    simp only
    rw [col_take N (by omega : j < p+1),bump_take N (by omega : i < p+1)]

theorem cnt_eq (hi : i < p) (hj : j ∈ children (N.take (p+1)) i) :
    cnt (N.take (p+1)) ρ i j = cnt N ρ i j := by
  have hl := (mem_children hj).2
  rw [List.length_take] at hl
  rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
  · rw [Lift.clean (show entry (N.take (j+1)) 2 j = 0 by rw [entry_take _ _ (by omega),h.zero]),Lift.clean h.zero]
  unfold cnt
  rw [col_take _ (by omega : j < p+1),bump_take N (by omega : i < p+1),
    (h.upgrade j).resolve_right (by omega),h.top hh]

theorem same_o (hi : i < p) : oRhs (N.take (p+1)) ρ i = oRhs N ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => h.cnt_eq (ρ:=ρ) hi hc),h.kids hi]

theorem same_v (hi : i < p) : vRhs (N.take (p+1)) ρ i = vRhs N ρ i := by
  have hil : i < p+1 := by omega
  unfold vRhs
  rw [entry_take N 1 hil,entry_take N 2 hil,par_take N 1 i hil,upg_take N (by omega : i+1 < p+1)]
  have he : ∀ j ∈ children (N.take (p+1)) i, bumpTerm (N.take (p+1)) ρ i j = bumpTerm N ρ i j := by
    intro j hj
    have hl := (mem_children hj).2
    rw [List.length_take] at hl
    unfold bumpTerm
    rw [col_take N (by omega : j < p+1),bump_take N hil]
    rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
    · have hn : col N j ≠ bump N i := fun h' => by
        have := h.zero;rw [e2_of_col h'] at this;contradiction
      rw [if_neg hn,if_neg hn]
    rw [h.kids hh]
  rw [List.map_congr_left he,h.kids hi]
end Hole

#print axioms Hole.same_o
#print axioms Hole.same_v
end Ytosk.Inverse.Socket
