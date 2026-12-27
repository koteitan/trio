import Inverse.LocateCut
import Inverse.ClimbRamp

/-! # Prefix search and googology-lean on the certified initial segment -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}

theorem Endpoint.iff_rank {U : Cut} (h : Endpoint U) (ha : U.Below a ∨ U.Inside D) :
    Hit a D ↔ Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 := by
  rw [← U.run_iff_rank a D ha]
  rcases ha with ha|hd
  · exact h.iff_run ha
  refine ⟨fun hh => U.run_iff.mpr ⟨⟨D,rfl,hd⟩,hh.sound⟩,fun hh => ?_⟩
  have hv := (U.run_iff.mp hh).2
  exact (h.iff_run (show U.Below a from
    (val_unique hv (evaluate_val D.2.1 D.2.2)).trans_le (U.upper hd))).mpr hh

theorem Endpoint.cofinal {U : Cut} (h : Endpoint U) (ha : U.Below a)
    (hh : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C := by
  let x : U.terms.State := ⟨a,ha⟩
  rw [hh.unique (h.hit x)] at hr
  obtain ⟨b,hb,he⟩ := U.full_cofinal x E hr
  exact ⟨b.1,hb,_,h.hit b,he⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem endpoint : Endpoint AlternatingCut.segment := by
  change roundTrip Alternating.summit.1 = true
  decide

theorem rank_iff (ha : readTerm a.1 ≤ AlternatingCut.ceiling ∨ ¬ TRIO.seqlex Alternating.summit.1 D.1) :
    run a.1 (budget D.1.length) = some D.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  run_iff.symm.trans (endpoint.iff_rank (ha.imp (AlternatingCut.domain a).mpr
    (AlternatingCut.segment.inside_iff AlternatingCut.contains_high D).mpr))

theorem agrees (ha : readTerm a.1 ≤ AlternatingCut.ceiling) :
    (∃ k, run a.1 k = some D.1) ↔ ∃ k, search a k = some D.1 :=
  (endpoint.iff_run ((AlternatingCut.domain a).mpr ha)).trans (AlternatingCut.search_iff ha).symm

theorem total_below (ha : readTerm a.1 ≤ AlternatingCut.ceiling) : ∃ D, Hit a D :=
  ⟨_,endpoint.hit ⟨a,(AlternatingCut.domain a).mpr ha⟩⟩

theorem onto_below (hd : ¬ TRIO.seqlex Alternating.summit.1 D.1) : ∃ a, Hit a D :=
  roundTrip_iff.mp (endpoint.down ((AlternatingCut.segment.inside_iff AlternatingCut.contains_high D).mpr hd))

theorem cofinal (ha : readTerm a.1 ≤ AlternatingCut.ceiling) (hh : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((AlternatingCut.domain a).mpr ha) hh hr

theorem larger : Complete ↔
    (∀ M, accepts M = true → TRIO.seqlex Alternating.summit.1 M → roundTrip M = true) ∧
    (∀ a : exbOT.State, AlternatingCut.ceiling < readTerm a.1 → ∃ D, Hit a D) := by
  rw [complete_iff]
  refine ⟨fun h => ⟨fun M hm _ => descent_iff.mp (onto_iff.mp h.1) M hm,
    fun a _ => h.2 a⟩,?_⟩
  rintro ⟨h,g⟩
  exact ⟨fun D => (em _).elim (fun hh => roundTrip_iff.mp (h _ (accepts_iff.mpr D.2) hh))
    onto_below,fun a => (lt_or_ge _ _).elim (g a) total_below⟩

#guard accepts SRO == false
#guard accepts [] == true
#guard accepts [(0,0,0),(1,1,1),(2,1,1)] == true
#guard accepts [(0,0,0),(1,1,1),(2,2,1)] == false
#guard run (writeTerm AlternatingCut.ceiling) 32 == some Alternating.summit.1
#guard run (writeTerm Climb.ceiling) 32 == some Climb.summit.1

#print axioms rank_iff
#print axioms agrees
#print axioms cofinal
#print axioms larger
end Ytosk.Inverse.Locate
