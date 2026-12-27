import Inverse.OmegaBundleRank

/-! # googology-lean goals on the third domain -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next Domain zero omegaIndex)
open Googology.Goals
namespace Deeper
open Grove.Diagonal (roof ceiling segment)
open OmegaTower (source)
open OmegaTower.Bundle (origin)
variable {k m : Nat} {x : T} {α : Term} {M : Mat}


def toBMS (a : exbOT.State) : (bmsAllL 2).State :=
  if h : (convert? a.1).isSome = true then
    embed ⟨(convert? a.1).get h,by
      obtain ⟨b,D,_,_,hm⟩ := sound (Option.some_get h).symm
      rw [← hm];exact D.2⟩
  else embed (Witness.zeros 0)

theorem Pair.goal (h : Pair a D) : toBMS a = embed D := by
  unfold toBMS
  rw [dif_pos (accepted h.admits)]
  congr 1
  apply Subtype.ext
  exact Option.some.inj ((Option.some_get _).trans (spec.mpr h))

theorem old_goal (ha : Range a) : toBMS a = asGoal a := by
  obtain ⟨D,g⟩ := range_iff.mp ha
  exact (Pair.goal (.inl g)).trans g.goal.symm

theorem original_goal (X : exbE0.State) (hx : X.1 ≠ .nil) :
    toBMS (trioSource X) = exbToTrio (trioSource X) := by
  rw [Pair.goal (.inl (.old (Extension.source X)))]
  exact Extension.raw_source X hx

theorem injective : ∀ (_ : Unit) (a b : exbOT.State),
    Admits a → Admits b → toBMS a = toBMS b → a = b := by
  intro _ a b ha hb he
  obtain ⟨D,h⟩ := admits_iff.mp ha
  obtain ⟨E,g⟩ := admits_iff.mp hb
  rw [h.goal,g.goal] at he
  obtain rfl := embed_injective he
  exact Subtype.ext (read_inj (val_unique h.val g.val))

theorem not_preserves : ¬ (∀ (_ : Unit) (a b : exbOT.State),
    Admits a → Admits b → exbOT.Rel b a → (bmsAllL 2).Rel (toBMS b) (toBMS a)) := by
  intro h
  apply NextLayer.not_preserves
  intro i a b ha hb hr
  rw [← old_goal ha,← old_goal hb]
  exact h i a b (.inl ha) (.inl hb) hr

def witness : Input := ⟨0,0,2⟩
theorem failure : ¬ Supported witness.term := fresh 0 0 2 (by decide)

theorem not_commutes : ¬ (∃ ρ : Unit → Nat → Nat, ∀ i,
    (∀ (a : exbOT.State) k, Admits a → Admits (exbOT.step a k) ∧
      toBMS (exbOT.step a k) = (bmsAllL 2).step (toBMS a) (ρ i k)) ∧
    (∀ a, Admits a → (bmsAllL 2).halted (toBMS a) → exbOT.halted a)) := by
  rintro ⟨ρ,h⟩
  obtain ⟨_,⟨_,i,rfl⟩,hu⟩ := escapes witness.pair.admits failure
  exact hu (((h ()).1 _ i witness.pair.admits).1)

theorem not_surjective : ¬ (∀ (_ : Unit) C, ∃ a, Admits a ∧ toBMS a = C) := by
  intro h
  obtain ⟨C,_,hu⟩ := witness.pair.missing failure
  obtain ⟨a,ha,he⟩ := h () C
  obtain ⟨D,g⟩ := admits_iff.mp ha
  exact hu a D g (g.goal.symm.trans he)

def CofinalAt (a : exbOT.State) :=
  ∀ C, (bmsAllL 2).Rel C (toBMS a) →
    ∃ b, Admits b ∧ exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel C (toBMS b)

theorem cofinal_iff (ha : Admits a) : CofinalAt a ↔ Supported a := by
  obtain ⟨D,p⟩ := admits_iff.mp ha
  rw [CofinalAt,p.goal,← p.cofinal_iff]
  constructor
  · intro h C hc
    obtain ⟨b,hb,hr,hu⟩ := h C hc
    obtain ⟨E,g⟩ := admits_iff.mp hb
    exact ⟨_,hr,_,g,by rwa [← g.goal]⟩
  intro h C hc
  obtain ⟨b,hb,E,g,hu⟩ := h C hc
  exact ⟨_,g.admits,hb,by rwa [g.goal]⟩

theorem not_globally_cofinal : ¬ (∀ (_ : Unit) a, Admits a → CofinalAt a) :=
  fun h => failure ((cofinal_iff witness.pair.admits).mp (h () _ witness.pair.admits))

def RankGoal := ∀ (_ : Unit), ∃ (hR : exbOT.WF) (hQ : (bmsAllL 2).WF),
  ∀ a, Admits a → Rewrite.rank hQ (toBMS a) = Rewrite.rank hR a

theorem rank_goal_iff : RankGoal ↔ AllRanks := by
  constructor
  · intro h a D p
    obtain ⟨_,_,hr⟩ := h ()
    exact p.correct.mp (by rw [← p.goal];exact hr _ p.admits)
  intro h _
  refine ⟨Term.exbOT_wf,bmsAllL_wf 2,?_⟩
  intro a ha
  obtain ⟨D,p⟩ := admits_iff.mp ha
  rw [p.goal];exact p.correct.mpr (h _ _ p)

def checked : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => Admits) (fun _ => toBMS) where
  sourceEn := "Extended Buchholz through the diagonal cutoff, two steps from TrioDom, and one more below A(omega+1)"
  sourceJa := "対角線の上端以下の項、TrioDom から 2 手以内の項、及び後者のうち A(omega+1) 以下からのもう 1 手"
  targetEn := exbToTrioGoals.targetEn
  targetJa := exbToTrioGoals.targetJa
  preserves := .refuted not_preserves
  commutes := .refuted not_commutes
  injective := .proved injective
  surjective := .refuted not_surjective
  cofinal := .refuted not_globally_cofinal
  rank := .todo

#guard convert? Term.tw = some [(0,0,0),(1,0,0)]
#guard convert? Term.tW = none
#guard convert? witness.term.1 = some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#guard NextLayer.convert? witness.term.1 = none
#guard convert? (Input.term ⟨2,0,3⟩).1 =
  some [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(4,1,0),(4,1,0),(4,1,0),(1,1,1)]
#guard convert? (Input.term ⟨1,2,3⟩).1 = some (Input.out ⟨1,2,3⟩).1
#guard convert? (writeTerm ceiling) = some roof.1
#print axioms checked
#print axioms cofinal_iff
#print axioms rank_goal_iff
#print axioms original_goal
end Deeper
end Ytosk.Inverse.Index.NextLayer

