import Inverse.NextLive

/-! # Exact boundary of cofinality with witnesses in the second layer -/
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

def CofinalAt (a : exbOT.State) :=
  ∀ C, (bmsAllL 2).Rel C (asGoal a) →
    ∃ b, Range b ∧ exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel C (asGoal b)

theorem Point.gap (h : Point X n a D) :
    ∃ C, (bmsAllL 2).Rel C (asGoal a) ∧
      ∀ b, Range b → readTerm b.1 < readTerm a.1 → TransGen (bmsAllL 2).Rel (asGoal b) C := by
  obtain ⟨b,E,g,hl,hu⟩ := h.prev
  obtain ⟨i,hi⟩ := Extension.intermediate h.live ((g.order (.point h)).mpr hl)
  have hn : D.1 ≠ [] := by
    have hv := h.live
    intro he
    rw [he] at hv
    exact hv rfl
  rw [(Graph.point h).goal]
  refine ⟨embed (trio.step D (i+1)),⟨?_,i,expand_bridge D.2.1 i⟩,?_⟩
  · change toL D.1 ≠ []
    simpa [toL] using hn
  intro c hc hca
  obtain ⟨F,hf⟩ := range_iff.mp hc
  rw [hf.goal,Extension.raw_reach]
  exact lt_of_le_of_lt (le_of_not_gt (fun e => (hu _ _ hf hca).not_gt ((g.order hf).mp e))) hi

theorem Point.not_cofinal (h : Point X n a D) : ¬ CofinalAt a := by
  intro hc
  obtain ⟨C,hr,hu⟩ := h.gap
  obtain ⟨b,hb,hba,he⟩ := hc C hr
  have ht := rank_lt_of_transGen (hu b hb ((source_reach _ _).mp (.single hba)))
  rcases reflTransGen_iff_eq_or_transGen.mp he with rfl|he
  · exact lt_irrefl _ ht
  exact ht.not_gt (rank_lt_of_transGen he)

theorem Point.misses (h : Point X n a D) :
    ∃ C, (bmsAllL 2).Rel C (asGoal a) ∧ ∀ b, Range b → asGoal b ≠ C := by
  obtain ⟨C,hc,hu⟩ := h.gap
  refine ⟨C,hc,?_⟩
  intro b hb he
  rw [← he] at hc hu
  have hl := (reach hb (Graph.point h).range).mp (.single hc)
  exact lt_irrefl _ (rank_lt_of_transGen (hu b hb ((source_reach _ _).mp hl)))

theorem of_small (hl : readTerm a.1 < readTerm first.1) : CofinalAt a := by
  obtain ⟨D,hd,_⟩ := small_spec hl
  have hg : Graph a D := .base ⟨hd,.inr (below_first.mpr hl)⟩
  have hb := hl.le.trans first_lt
  have hi : Fan.segment.Inside D := by
    let b : Fan.segment.terms.State := ⟨a,(Fan.domain a).mpr hb⟩
    rw [hd.unique (Locate.Fan.endpoint.hit b)]
    exact Subtype.property _
  have hc : Locate.Closed a D := by
    constructor
    · intro b hr
      exact Locate.Fan.total_below (((source_reach _ _).mp (.single hr)).le.trans hb)
    intro E hr
    exact roundTrip_iff.mp (Locate.Fan.endpoint.down ((ReflTransGen.single hr).trans hi))
  intro C hr
  rw [hg.goal] at hr
  obtain ⟨b,hr,E,he,hu⟩ := hc.raw_cofinal hd hr
  have hh : Graph b E :=
    .base ⟨he,.inr (below_first.mpr (((source_reach _ _).mp (.single hr)).trans hl))⟩
  exact ⟨b,hh.range,hr,by rw [hh.goal];exact hu⟩

theorem of_old (ha : Domain a) : CofinalAt a := by
  intro C hr
  rw [(Graph.old ha).goal] at hr
  obtain ⟨b,D,hb,hg,hu⟩ := cofinal ha hr
  exact ⟨b,hg.range,hb,by rw [hg.goal];exact hu⟩

theorem cofinal_iff (ha : Range a) :
    CofinalAt a ↔ Domain a ∨ readTerm a.1 < readTerm first.1 := by
  refine ⟨?_,fun h => h.elim of_old of_small⟩
  intro h
  obtain ⟨D,g⟩ := range_iff.mp ha
  cases g with
  | base g => exact g.range.imp id below_first.mp
  | point g => exact (g.not_cofinal h).elim

theorem step_closed_iff (ha : Range a) :
    (∀ b, exbOT.Rel b a → Range b) ↔ CofinalAt a := by
  constructor
  · intro hc
    obtain ⟨D,g⟩ := range_iff.mp ha
    cases g with
    | base g => exact (cofinal_iff ha).mpr (g.range.imp id below_first.mp)
    | point g =>
      obtain ⟨b,hb,hu⟩ := g.escapes
      exact (hu (hc b hb)).elim
  intro hc b hr
  rcases (cofinal_iff ha).mp hc with h|h
  · exact .inr (.inr ⟨_,h,hr⟩)
  exact .inl (((source_reach _ _).mp (.single hr)).trans h)

#print axioms Point.misses
#print axioms cofinal_iff
#print axioms step_closed_iff
end Ytosk.Inverse.Index.NextLayer

