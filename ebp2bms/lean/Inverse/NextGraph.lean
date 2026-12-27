import Inverse.NextSteps

/-! # Combining the second layer with the first one and the initial segment -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next)
open Googology.Goals
variable {Y : exbE0.State} {m k : Nat}

open Extension (Domain zero search)
structure Base (a : exbOT.State) (D : trio.State) : Prop where
  hit : Hit a D
  range : Domain a ∨ ∃ n, readTerm a.1 ≤ readTerm (member zero n).1

inductive Graph : exbOT.State → trio.State → Prop
  | base {a : exbOT.State} {D : trio.State} (h : Base a D) : Graph a D
  | point {X : exbE0.State} {n : Nat} {a : exbOT.State} {D : trio.State} (h : Point X n a D) : Graph a D

theorem Graph.old (h : Domain a) : Graph a (Extension.output _ h) :=
  .base ⟨Extension.search h,.inl h⟩

theorem Base.cut (h : Base a D) (p : Point X n b E)
    (hl : a.1 < (member X (n+1)).1) : readTerm a.1 < readTerm b.1 ∧ rank D < rank E := by
  rcases h.range with hd|⟨j,hj⟩
  · rw [h.hit.unique (Extension.search hd)]
    exact p.before hd hl
  have hh : zero.1 < X.1 := by
    rw [← read_lt]
    exact lt_of_le_of_ne (z_le _) (by
      intro he
      exact p.ne (read_inj (show readTerm X.1 = readTerm Term.nil from he.symm)))
  have hu := hj.trans_lt ((read_lt _ _).mpr (Extension.term_cross zero X hh j n))
  exact ⟨hu.trans p.above.1,(Peel.lex.mpr (h.hit.mono (Extension.member_hit X n) hu)).trans p.above.2⟩

theorem Base.cross (h : Base a D) (p : Point X n b E) :
    (rank D < rank E ↔ readTerm a.1 < readTerm b.1) ∧
    (rank E < rank D ↔ readTerm b.1 < readTerm a.1) := by
  by_cases hl : a.1 < (member X (n+1)).1
  · obtain ⟨ht,hr⟩ := h.cut p hl
    exact ⟨iff_of_true hr ht,iff_of_false hr.not_gt ht.not_gt⟩
  have he : readTerm (member X (n+1)).1 ≤ readTerm a.1 :=
    le_of_not_gt (fun h => hl ((read_lt _ _).mp h))
  have hh : rank (Band.state X n) ≤ rank D := le_of_not_gt fun h' =>
    he.not_gt ((h.hit.lex (Extension.member_hit X _)).mp (Peel.lex.mp h'))
  have ht := p.below.1.trans_le he
  have hr := p.below.2.trans_le hh
  exact ⟨iff_of_false hr.not_gt ht.not_gt,iff_of_true hr ht⟩

theorem Graph.order (h : Graph a D) (g : Graph b E) :
    rank D < rank E ↔ readTerm a.1 < readTerm b.1 := by
  cases h with
  | base h =>
    cases g with
    | base g => exact Peel.lex.trans (h.hit.lex g.hit)
    | point g => exact (h.cross g).1
  | point h =>
    cases g with
    | base g => exact (g.cross h).2
    | point g => exact h.order g

theorem Graph.val (h : Graph a D) : Val D.1 (readTerm a.1) := by
  cases h with
  | base h => exact h.hit.sound
  | point h => exact h.val

theorem Graph.unique (h : Graph a D) (g : Graph a E) : D = E :=
  Common.injective (le_antisymm (le_of_not_gt (fun hl => lt_irrefl _ ((g.order h).mp hl)))
    (le_of_not_gt (fun hl => lt_irrefl _ ((h.order g).mp hl))))

theorem Graph.inj (h : Graph a D) (g : Graph b D) : a = b :=
  Subtype.ext (read_inj (val_unique h.val g.val))

theorem Graph.reach (h : Graph a D) (g : Graph b E) :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) ↔ TransGen exbOT.Rel a b := by
  rw [Extension.raw_reach,h.order g,source_reach]

theorem Graph.compare_rank (h : Graph a D) (g : Graph b E) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) < Rewrite.rank (bmsAllL_wf 2) (embed E) ↔
    Rewrite.rank Term.exbOT_wf a < Rewrite.rank Term.exbOT_wf b := by
  rw [embed,embed,← bm4_rank,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Rewrite.rank_def Term.exbOT_wf,
    Term.rank_exbOT_eq_val,Term.rank_exbOT_eq_val]
  exact ((h.order g).trans (read_lt _ _)).trans ⟨Term.val_lt_val a.2.1 b.2.1,Term.lt_of_val_lt_OT a.2.1 b.2.1⟩

theorem Graph.previous (h : SuccTower.Graph a D) : Graph a D := by
  cases h with
  | old _ h => exact .old h
  | step u => exact .point (.succ u.index u.level u.step)

#print axioms Graph.reach
#print axioms Graph.val
#print axioms Graph.unique
#print axioms Graph.compare_rank
end Ytosk.Inverse.Index.NextLayer

