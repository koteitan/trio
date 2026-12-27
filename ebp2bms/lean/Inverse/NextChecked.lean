import Inverse.NextBoundary

/-! # googology-lean transformation goals on the exact second domain -/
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

open Extension (Domain zero omegaIndex)
open TrioStd TrioCofPsi
variable {α β : Term} {M : Mat}

theorem injective : ∀ (_ : Unit) (a b : exbOT.State),
    Range a → Range b → asGoal a = asGoal b → a = b := by
  intro _ a b ha hb he
  obtain ⟨D,h⟩ := range_iff.mp ha
  obtain ⟨E,g⟩ := range_iff.mp hb
  rw [h.goal,g.goal] at he
  obtain rfl := embed_injective he
  exact h.inj g

theorem not_preserves : ¬ (∀ (_ : Unit) (a b : exbOT.State),
    Range a → Range b → exbOT.Rel b a → (bmsAllL 2).Rel (asGoal b) (asGoal a)) := by
  intro h
  apply Extension.not_preserves
  intro i a b ha hb hr
  rw [Extension.asGoal_eq ha,Extension.asGoal_eq hb,Extension.raw,Extension.raw,
    ← (Graph.old ha).goal,← (Graph.old hb).goal]
  exact h i a b (Graph.old ha).range (Graph.old hb).range hr

theorem not_commutes : ¬ (∃ ρ : Unit → Nat → Nat, ∀ i,
    (∀ (a : exbOT.State) k, Range a → Range (exbOT.step a k) ∧
      asGoal (exbOT.step a k) = (bmsAllL 2).step (asGoal a) (ρ i k)) ∧
    (∀ a, Range a → (bmsAllL 2).halted (asGoal a) → exbOT.halted a)) := by
  rintro ⟨ρ,h⟩
  have p := Point.succ zero 0 0
  obtain ⟨_,⟨_,i,rfl⟩,hu⟩ := p.escapes
  exact hu (((h ()).1 _ i (Graph.point p).range).1)

theorem not_surjective : ¬ (∀ (_ : Unit) C, ∃ a, Range a ∧ asGoal a = C) := by
  intro h
  obtain ⟨C,_,hu⟩ := (Point.succ zero 0 0).misses
  obtain ⟨a,ha,he⟩ := h () C
  exact hu a ha he

theorem not_globally_cofinal : ¬ (∀ (_ : Unit) a, Range a → CofinalAt a) := by
  intro h
  have p := Point.succ zero 0 0
  exact p.not_cofinal (h () _ (Graph.point p).range)

def RankGoal := ∀ (_ : Unit), ∃ (hR : exbOT.WF) (hQ : (bmsAllL 2).WF),
  ∀ a, Range a → Rewrite.rank hQ (asGoal a) = Rewrite.rank hR a

theorem Graph.correct (g : Graph a D) :
    Rewrite.rank (bmsAllL_wf 2) (asGoal a) = Rewrite.rank Term.exbOT_wf a ↔ Correct D := by
  have he := val_unique (evaluate_val D.2.1 D.2.2) g.val
  rw [g.goal,embed,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val,
    Correct,he,value,write_read,and_iff_right ((read_ot _).mpr a.2.1)]
  rfl

theorem rank_goal_iff : RankGoal ↔ ∀ X n b D, Point X n b D →
    TRIO.seqlex Fan.summit.1 D.1 → Correct D := by
  constructor
  · intro h X n b D p _
    obtain ⟨_,_,hr⟩ := h ()
    exact (Graph.point p).correct.mp (hr b (Graph.point p).range)
  intro h _
  have hp : ∀ X n b D, Point X n b D → Correct D := by
    intro X n b D p
    by_cases he : TRIO.seqlex Fan.summit.1 D.1
    · exact h _ _ _ _ p he
    have hi := (Fan.segment.inside_iff Fan.contains_high D).mpr he
    exact BMRank.of_tree (Fan.summit_tree.path Fan.summit rfl hi)
  refine ⟨Term.exbOT_wf,bmsAllL_wf 2,?_⟩
  intro a ha
  obtain ⟨D,g⟩ := range_iff.mp ha
  cases g with
  | point p => exact (Graph.point p).correct.mpr (hp _ _ _ _ p)
  | base g =>
    rcases g.range with hd|hl
    · rw [(Graph.old hd).goal]
      exact rank_of_points hp a hd
    rw [(Graph.base g).goal,Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val]
    exact (Locate.Fan.rank_iff (.inl ((below_first.mp hl).le.trans first_lt))).mp (Locate.run_iff.mp g.hit)

def checked : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => Range) (fun _ => asGoal) where
  sourceEn := "Extended Buchholz, two fundamental-sequence steps from TrioDom and below A(1)"
  sourceJa := "拡張ブーフホルツの TrioDom から基本列を 2 回までたどった項と A(1) 未満の項"
  targetEn := exbToTrioGoals.targetEn
  targetJa := exbToTrioGoals.targetJa
  preserves := .refuted not_preserves
  commutes := .refuted not_commutes
  injective := .proved injective
  surjective := .refuted not_surjective
  cofinal := .refuted not_globally_cofinal
  rank := .todo

#print axioms checked
#print axioms rank_goal_iff
end Ytosk.Inverse.Index.NextLayer

