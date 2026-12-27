import Inverse.ArborCut

/-! # Rank and the two executable inverses through (000)(111)(210)(210) -/
namespace Ytosk.Inverse.Canopy
open T Levels Forest
open Stack (Tree Roots)
open Witness (highM)

open Relation Graft Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
def path := [1,1,2,2,2,2,1,1,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem route_checked : Search.route roof.1 ceiling SRO path = true := by decide

theorem succeeds (x : segment.terms.State) :
    ∃ k, search x.1 k = some (segment.convert x).1.1 := by
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route roof.1 (evaluate roof.1) _ _ = true
    rw [roof_tree.eval]; exact route_checked
  exact (Search.traverse segment x contains_high .sro hc).2

theorem agrees (ha : readTerm a.1 ≤ ceiling) :
    ∃ k, ∀ l ≥ k, search a l = some (Common.convert a).1 := by
  let x : segment.terms.State := ⟨a,(segment_domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Common.convert a = (segment.convert x).1 :=
    (Common.agrees_with_cut segment (segment.run_spec x)).2
  refine ⟨k,fun l hl => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [he]
  exact searchFrom_mono hk d

theorem search_iff (ha : readTerm a.1 ≤ ceiling) :
    (∃ k, search a k = some M) ↔ segment.run? a.1 = some M := by
  let x : segment.terms.State := ⟨a,(segment_domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : segment.run? a.1 = some (segment.convert x).1.1 := segment.run_spec x
  rw [he,Option.some.injEq]
  exact ⟨fun ⟨_,h⟩ => Search.stable hk h,fun h => ⟨k,h ▸ hk⟩⟩

theorem exact_below (ha : readTerm a.1 ≤ ceiling) : Search.Exact a := by
  obtain ⟨k,hk⟩ := agrees ha
  exact ⟨k,_,hk k le_rfl,segment.rank_of_run ((search_iff ha).mp ⟨_,hk k le_rfl⟩)⟩

theorem test_below (h : Criterion.Hit a A) (ha : readTerm a.1 ≤ ceiling) :
    Criterion.Test a A := by
  refine Criterion.of_exact ((bm4_rank A).trans ((run_iff_rank a A (.inl ha)).mp
    ((search_iff ha).mp h))) ?_
  intro b hb
  exact exact_below (((read_lt _ _).mpr hb).le.trans ha)

theorem exact_iff : Complete ↔ ∀ a : exbOT.State, ceiling < readTerm a.1 → Search.Exact a := by
  constructor
  · intro h a _
    obtain ⟨k,hk⟩ := Search.complete_iff.mp h a
    exact ⟨k,_,hk,(bm4_rank _).symm.trans (Common.rank_convert ((Common.convert_iff.mp h).1 _))⟩
  intro h
  apply Crest.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) ceiling with hl|hl
  · exact exact_below hl
  exact h a hl

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff

#print axioms rank_inverse_iff_above
end Ytosk.Inverse.Canopy

namespace Ytosk.Inverse.Locate.Canopy
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}

theorem endpoint : Endpoint Canopy.segment := Ytosk.Inverse.Canopy.endpoint

theorem agrees (ha : readTerm a.1 ≤ Canopy.ceiling) :
    (∃ k, run a.1 k = some D.1) ↔ ∃ k, search a k = some D.1 :=
  (endpoint.iff_run ((Canopy.segment_domain a).mpr ha)).trans (Canopy.search_iff ha).symm

theorem total_below (ha : readTerm a.1 ≤ Canopy.ceiling) : ∃ D, Hit a D :=
  ⟨_,endpoint.hit ⟨a,(Canopy.segment_domain a).mpr ha⟩⟩

theorem onto_below (hd : ¬ TRIO.seqlex Canopy.roof.1 D.1) : ∃ a, Hit a D :=
  roundTrip_iff.mp (endpoint.down ((Canopy.segment.inside_iff Canopy.contains_high D).mpr hd))

theorem cofinal (ha : readTerm a.1 ≤ Canopy.ceiling) (hh : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((Canopy.segment_domain a).mpr ha) hh hr

theorem larger : Complete ↔
    (∀ M, accepts M = true → TRIO.seqlex Canopy.roof.1 M → roundTrip M = true) ∧
    (∀ a : exbOT.State, Canopy.ceiling < readTerm a.1 → ∃ D, Hit a D) := by
  rw [complete_iff]
  refine ⟨fun h => ⟨fun M hm _ => descent_iff.mp (onto_iff.mp h.1) M hm,
    fun a _ => h.2 a⟩,?_⟩
  rintro ⟨h,g⟩
  exact ⟨fun D => (em _).elim (fun hh => roundTrip_iff.mp (h _ (accepts_iff.mpr D.2) hh))
    onto_below,fun a => (lt_or_ge _ _).elim (g a) total_below⟩

#print axioms cofinal
#print axioms agrees
#print axioms larger
end Ytosk.Inverse.Locate.Canopy
