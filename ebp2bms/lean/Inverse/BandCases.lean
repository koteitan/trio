import Inverse.LinkSteps

/-! # All three possibilities for the end of a limit index -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace Band
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}

open LinkCell (not_plain Aligned Linked)

theorem last_data (ha : AllNil α) (ho : α.OT) :
    AllNil (lastExp α) ∧ (lastExp α).OT ∧
      (α.dom = Term.tw ↔ lastExp α ≠ .nil) := by
  induction α with
  | nil => exact ⟨trivial,by decide,by decide⟩
  | cons a b t _ _ ih =>
    cases t with
    | cons =>
      rw [lastExp,if_neg (by simp)]
      exact ih ha.2.2 (Term.OT_tail ho)
    | nil =>
      refine ⟨ha.2.1,Term.OT_snd ho,?_,fun h => (not_plain ha ho h).1⟩
      intro hd h
      change b = .nil at h
      subst b
      exact Bool.noConfusion (show true = false from (lim_of_dom _ ha hd).2)

theorem mul_end (h : α ≠ .nil) (hl : lastOne α = false) (d r : Nat) :
    ∃ P i, mulUnits d r α = P ++ [[i,0,0]] := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    cases t with
    | cons c e u =>
      obtain ⟨P,i,hp⟩ := ih (by simp) hl
      rw [mulUnits,hp,← List.append_assoc]
      exact ⟨_,_,rfl⟩
    | nil =>
      have hb : b ≠ .nil := by rintro rfl;contradiction
      have hn : unread 0 b ≠ [] := by
        cases b with
        | nil => contradiction
        | cons => rw [unread_cons];simp
      have he := (List.dropLast_append_getLast hn).symm
      rw [mulUnits,mulUnits,List.append_nil,prSS,he,List.map_append,← List.cons_append]
      exact ⟨_,_,rfl⟩

theorem digit_of_limit (ha : AllNil α) (hd : α.dom = Term.tw) (d r : Nat) :
    internal (ofL (bodyU α d r)) := by
  obtain ⟨hn,hl⟩ := lim_of_dom _ ha hd
  obtain ⟨P,i,he⟩ := mul_end hn hl d r
  rw [bodyU,peelOne_of_not_lastOne hn hl,he,← List.cons_append,ofL,List.map_append,internal]
  let A := ofL ([d,r,1]::P)
  change entry (A ++ [(i,0,0)]) 2 ((A ++ [(i,0,0)]).length-1) = 0
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact e2_of_col (Blocks.col_right A [(i,0,0)] 0)

theorem inside_iff : Inside X ↔ (lastExp X.1).dom = Term.tw := by
  obtain ⟨ha,ho,he⟩ := last_data (allNil_of_state X) X.2.1
  constructor
  · intro h
    exact inside_limit ha ho (he.mp h.dom) h.digit
  intro h
  have hn : lastExp X.1 ≠ .nil := (lim_of_dom _ ha h).1
  exact ⟨fun e => hn (by rw [e];rfl),(not_plain (allNil_of_state X) X.2.1 hn).2 0 0 1,
    digit_of_limit ha h _ _⟩

theorem split_limit (hd : Term.dom X.1 = Term.tw) : Linked X.1 ∨ Inside X := by
  obtain ⟨ha,ho,he⟩ := last_data (allNil_of_state X) X.2.1
  rw [inside_iff]
  exact Term.dom_eq_one_or_tw _ ho (Term.lt_trans (small ha) te0_lt_tW) (he.mp hd)

theorem all_limits (hd : Term.dom X.1 = Term.tw) (n : Nat) :
    Remaining.At (state X n).1 ∧ (LinkCell.Aligned X n ∨ Locate.Closed (member X (n+1)) (state X n)) := by
  rcases split_limit hd with h|h
  · exact ⟨(h.aligned n).bounds,.inl (h.aligned n)⟩
  exact ⟨h.bounds n,.inr (h.closed n)⟩

end Band


namespace Extension
open Term (exbOT)
open Locate
variable {c : exbOT.State}

theorem tower_bounds (n : Nat) : Remaining.At (Band.state X n).1 := by
  by_cases hn : X.1 = .nil
  · have hh := closed_below (member_dom X (n+1)) (Term.le_iff_lt_or_eq.mpr (.inl
      (term_cross X omegaIndex (by rw [hn];decide) _ _)))
    exact hh.bounds (member_hit X _) LinkCell.Aligned.nonempty
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    obtain rfl : X = next Y := Subtype.ext he
    exact SuccTower.local_bounds Y n
  exact (Band.all_limits hd n).1

theorem domain_bounds (hc : Domain c) (hn : (output _ hc).1 ≠ []) :
    Remaining.At (output _ hc).1 := by
  have h := hc
  rcases h with ⟨n,rfl⟩|⟨Y,n,rfl⟩
  · exact (closed_below hc (Term.le_iff_lt_or_eq.mpr (.inl (num_member _ _ _)))).bounds (search hc) hn
  cases n with
  | zero =>
    rw [out_zero] at hn ⊢
    exact (source_closed Y).bounds (original_hit Y) hn
  | succ n => exact tower_bounds Y n

#print axioms Band.inside_iff
#print axioms Band.all_limits
#print axioms domain_bounds
end Extension
end Ytosk.Inverse.Index

