import Inverse.CanopySup

/-! # Domain and strict reachability in googology-lean, with executable examples -/
namespace Ytosk.Inverse.Canopy
open T Forest Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)

theorem run_input {L : List T} (h : Valid L) :
    run? (writeTerm (input L)) = some (output L) := by
  apply extends_new
  rw [read_write]
  exact convert_iff.mpr ⟨L,h,rfl,rfl⟩

theorem domain (a : exbOT.State) : (∃ M, run? a.1 = some M) ↔
    readTerm a.1 ≤ Arch.ceiling ∨ ∃ L, Valid L ∧ readTerm a.1 = input L := by
  constructor
  · rintro ⟨M,h⟩
    unfold run? at h
    split at h
    · exact .inl (by assumption)
    obtain ⟨L,hl,he,_⟩ := convert_iff.mp h
    exact .inr ⟨L,hl,he⟩
  rintro (hu|⟨L,hl,he⟩)
  · exact ⟨_,extends_old (Arch.segment.run_spec ⟨a,(Arch.domain a).mpr hu⟩)⟩
  exact ⟨_,extends_new (convert_iff.mpr ⟨L,hl,he,rfl⟩)⟩

private theorem all_lt {A B : (bmsAllL 2).State} (h : TransGen (bmsAllL 2).Rel A B) :
    Rewrite.rank (bmsAllL_wf 2) A < Rewrite.rank (bmsAllL_wf 2) B := by
  letI : IsWellFounded (bmsAllL 2).State (bmsAllL 2).Rel := ⟨bmsAllL_wf 2⟩
  rw [Rewrite.rank_def,Rewrite.rank_def]
  induction h with
  | single h => exact IsWellFounded.rank_lt_of_rel h
  | tail _ h ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel h)

theorem bms_reach {a b : exbOT.State} {D E : trio.State}
    (hx : run? a.1 = some D.1) (hy : run? b.1 = some E.1) :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) ↔ TransGen exbOT.Rel a b := by
  rw [← reach hx hy]
  constructor
  · intro h
    have hl := all_lt h
    rw [embed,embed,← bm4_rank,← bm4_rank] at hl
    exact BMRank.rank_lt_iff.mp hl
  intro h
  rcases reflTransGen_iff_eq_or_transGen.mp (embed_reach h.to_reflTransGen) with he|he
  · exact ((BMRank.lt h).ne (congrArg BMRank.rank (embed_injective he).symm)).elim
  exact he

#guard run? (writeTerm (input [natT 3])) ==
  some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(2,0,0),(2,0,0)]
#guard run? (writeTerm (input [natT 2,one])) ==
  some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(2,0,0),(1,1,1),(2,1,0),(2,0,0)]
#guard run? (writeTerm (input [wT])) == some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(3,0,0)]
#guard convert? (input [one,natT 2]) == none
#guard convert? (input [z]) == none

#print axioms run_input
#print axioms domain
#print axioms bms_reach
#print axioms run_sound
#print axioms rank_iff
end Ytosk.Inverse.Canopy
