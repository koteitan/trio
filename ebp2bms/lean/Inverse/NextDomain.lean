import Inverse.NextRank

/-! # Exact domain of the second extension -/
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

def Range (a : exbOT.State) : Prop :=
  readTerm a.1 < readTerm first.1 ∨ Domain a ∨ ∃ b, Domain b ∧ exbOT.Rel a b

theorem Graph.range (h : Graph a D) : Range a := by
  cases h with
  | base h => exact h.range.elim (fun hd => .inr (.inl hd)) (fun hl => .inl (below_first.mp hl))
  | point h => exact .inr (.inr ⟨_,member_dom _ _,h.rel⟩)

theorem range_iff : Range a ↔ ∃ D, Graph a D := by
  refine ⟨?_,fun ⟨_,h⟩ => h.range⟩
  rintro (h|h|⟨b,hb,hn,i,rfl⟩)
  · obtain ⟨D,hh,_⟩ := small_spec h
    exact ⟨D,.base ⟨hh,.inr (below_first.mpr h)⟩⟩
  · exact ⟨_,.old h⟩
  exact all_steps hb hn i

theorem graph_iff : convert? a.1 = some D.1 ↔ Graph a D := by
  refine ⟨?_,Graph.convert⟩
  intro h
  obtain ⟨b,E,g,he,hm⟩ := convert_iff.mp h
  obtain rfl : b = a := Subtype.ext he
  obtain rfl : E = D := Subtype.ext hm
  exact g

theorem accepted_iff : (convert? α).isSome = true ↔ ∃ a, Range a ∧ a.1 = α := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨M,h⟩
    obtain ⟨a,D,g,he,_⟩ := convert_iff.mp h
    exact ⟨a,g.range,he⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨_,g⟩ := range_iff.mp ha
  exact ⟨_,g.convert⟩

instance decidableRange (a : exbOT.State) : Decidable (Range a) :=
  decidable_of_iff ((convert? a.1).isSome = true) (by
    rw [accepted_iff]
    exact ⟨fun ⟨b,g,he⟩ => (Subtype.ext he : b = a) ▸ g, fun g => ⟨a,g,rfl⟩⟩)

def asGoal (a : exbOT.State) : (bmsAllL 2).State :=
  if h : (convert? a.1).isSome = true then
    embed ⟨(convert? a.1).get h,
      (convert_val (Option.some_get h).symm).1⟩
  else embed (Witness.zeros 0)

theorem Graph.goal (h : Graph a D) : asGoal a = embed D := by
  unfold asGoal
  rw [dif_pos (Option.isSome_iff_exists.mpr ⟨_,h.convert⟩)]
  congr 1
  apply Subtype.ext
  exact Option.some.inj ((Option.some_get _).trans h.convert)

theorem reach (ha : Range a) (hb : Range b) :
    TransGen (bmsAllL 2).Rel (asGoal a) (asGoal b) ↔ TransGen exbOT.Rel a b := by
  obtain ⟨_,g⟩ := range_iff.mp ha
  obtain ⟨_,h⟩ := range_iff.mp hb
  rw [g.goal,h.goal,g.reach h]

#print axioms accepted_iff
#print axioms reach
end Ytosk.Inverse.Index.NextLayer

