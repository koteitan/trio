import Inverse.VaultSocketOrbit

/-! # The prefix cannot distinguish two final columns with equal depth and zero third entry. -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

structure Twin (N Q : Mat) (p : Nat) : Prop where
  left : N.length = p+1
  right : Q.length = p+1
  pre : N.take p = Q.take p
  depth : entry N 0 p = entry Q 0 p
  a : entry N 2 p = 0
  b : entry Q 2 p = 0

namespace Twin
variable (t : Twin N Q p)
include t

theorem ent (r : Nat) (h : i < p) : entry N r i = entry Q r i := by
  rw [← entry_take N r h,t.pre,entry_take Q r h]

theorem column (h : i < p) : col N i = col Q i := by
  rw [← col_take N h,t.pre,col_take Q h]

theorem parent (r : Nat) (h : i < p) : par N r i = par Q r i := by
  rw [← par_take N r i h,t.pre,par_take Q r i h]

theorem kids (i : Nat) : children N i = children Q i := by
  unfold children
  rw [t.left,t.right]
  apply List.filter_congr
  intro j hj
  have := List.mem_range.mp hj
  rcases (show j ≤ p by omega).eq_or_lt with rfl|h
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,par0_spec]
    apply and_congr_right
    intro hi
    rw [t.ent 0 hi,t.depth]
    refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ =>
      imp_congr_right fun hk => ?_
    rw [t.ent 0 hk]
  rw [t.parent 0 h]

theorem upgrade (hi : i < N.length) : upg N i = upg Q i := by
  rw [t.left] at hi
  by_cases he : i = p
  · subst i;unfold upg;rw [t.left,t.right,if_pos (Or.inr (Or.inr rfl)),if_pos (Or.inr (Or.inr rfl))]
  have hh : i < p := by omega
  by_cases hh' : i+1 < p
  · rw [← upg_take N hh',t.pre,upg_take Q hh']
  have hi' : i+1 = p := by omega
  unfold upg
  rw [t.left,t.right,t.ent 1 hh,t.ent 2 hh,t.parent 1 hh]
  split
  · rfl
  split
  · rfl
  · rename_i m hm
    have hmp := (par_lt _ _ _ _ hm).trans hh
    simp only
    rw [t.ent 0 hmp,t.ent 2 hmp,t.parent 0 hh,hi',t.depth]
    rw [if_neg (fun h => by have z := t.a;rw [e2_of_col h.2] at z;contradiction),
      if_neg (fun h => by have z := t.b;rw [e2_of_col h.2] at z;contradiction)]
    apply climb_congr p
    · intro q hq;exact t.parent 0 hq
    · intro q hq;rw [t.parent 1 hq,t.column hq,t.ent 0 hq]
    · exact par_lt _ _
    · intro q h;exact (par_lt _ _ _ _ h).trans hh

theorem is_upgrade (i : Nat) : isUpg N i = isUpg Q i := by
  unfold isUpg
  rw [t.right,← t.left]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [t.upgrade (List.mem_range.mp hj)]

theorem topped_eq (hi : i < p) : topped N i = topped Q i := by
  unfold topped
  rw [← t.kids i,← bump_take N hi,t.pre,bump_take Q hi]
  cases he : (children N i).getLast? with
  | none => rfl
  | some j =>
    have hl := (mem_children (List.mem_of_getLast? he)).2
    rw [t.left] at hl
    rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
    · have hn : col N j ≠ bump Q i := fun h => by have z := t.a;rw [e2_of_col h] at z;contradiction
      have hq : col Q j ≠ bump Q i := fun h => by have z := t.b;rw [e2_of_col h] at z;contradiction
      simp [hn,hq]
    simp only [t.column hh]

end Twin
#print axioms Twin.upgrade
end Ytosk.Inverse.Socket

