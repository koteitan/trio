import Inverse.ArborNext

/-! # Rank and both inverse searches through 000 111 210 210 110 221 320 -/
namespace Ytosk.Inverse.Canopy.Larger
open T Forest
open Stack (Tree Roots)

variable {M : Mat}
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {B C : trio.State}

def roof := Canopy.nextRoof
def ceiling := Canopy.nextCeiling
theorem roof_tree : Tree roof.1 ceiling := Canopy.next_tree
def segment := roof_tree.cut

theorem formula : ceiling =
    psi z (app (fruit (Om one)) (psi one (Mountain.upper (Om two)) z)) z := by decide

theorem high_lt : rank Canopy.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem includes (h : Canopy.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans high_lt.le)

theorem contains_high : segment.Inside Witness.highM := includes Canopy.contains_high

theorem segment_domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex roof.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

theorem locate_iff_rank (a : exbOT.State) (C : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 C.1) :
    Locate.run a.1 (Locate.budget C.1.length) = some C.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed C) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank
    (h.imp (segment_domain a).mpr (segment.inside_iff contains_high C).mpr))

theorem run_top : segment.run? (writeTerm ceiling) = some roof.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val roof_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_omega+Omega_1)+psi_1(psi_omega(Omega_2)))"
  "拡張ブーフホルツの記法で (000)(111)(210)(210)(110)(221)(320) の値以下"
  "standard BM4 matrices through (000)(111)(210)(210)(110)(221)(320)"
  "(000)(111)(210)(210)(110)(221)(320) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (segment_domain a).mpr (segment.inside_iff contains_high B).mpr)

theorem extends_segment {a : Term} (h : Canopy.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨D,he,hi⟩,hv⟩ := Canopy.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨D,he,includes hi⟩,hv⟩

theorem rank_all (D : trio.State) (hd : ¬ TRIO.seqlex roof.1 D.1) : BMRank.Correct D :=
  BMRank.of_tree (roof_tree.path roof rfl ((segment.inside_iff contains_high D).mpr hd))

variable {a : exbOT.State} {A : trio.State}
def path := [1,1,2,2,2,2,1,1,3,2,1,1,1,2,1,1,2,1]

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
  apply Canopy.exact_iff.mpr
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
theorem cofinal {D E : trio.State} (ha : readTerm a.1 ≤ ceiling)
    (hh : Locate.Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Locate.Hit b C ∧ Relation.ReflTransGen trio.Rel E C :=
  endpoint.cofinal ((segment_domain a).mpr ha) hh hr

theorem onto {D : trio.State} (hd : ¬ TRIO.seqlex roof.1 D.1) :
    ∃ a, Locate.Hit a D :=
  Locate.roundTrip_iff.mp (endpoint.down ((segment.inside_iff contains_high D).mpr hd))

#print axioms rank_all
#print axioms locate_iff_rank
#print axioms cofinal
#print axioms onto
#print axioms goalsAll
end Ytosk.Inverse.Canopy.Larger

namespace Ytosk.Inverse.Index.Strip
open Forest (Earlier)
open Canopy.Larger (roof ceiling roof_tree segment)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem arbor_barrier : Barrier roof ceiling := by
  refine ⟨roof_tree.eval,?_,?_,Stack.bounds segment (A:=roof) .refl (by decide)⟩
  · intro A h
    exact (segment.smaller (A:=roof) .refl (BMRank.rank_lt_iff.mp h)
      (evaluate_val roof.2.1 roof.2.2) (evaluate_val A.2.1 A.2.2)).trans_eq roof_tree.eval
  refine ⟨by decide,fun i hi hl => ?_⟩
  change i < 7 at hl
  interval_cases i <;> decide

def BeyondArbor := Bridge roof (layer 2) ceiling (point .row 2)

theorem arbor_iff : First ↔ BeyondArbor := by
  rw [← first_iff,bridge_iff arbor_barrier (row 1) (by decide)]
  exact and_iff_right (arbor_barrier.tree_iff.mpr roof_tree)

theorem arbor_partition : Earlier wall ↔ BeyondArbor ∧ ∀ n, Left n ∧ Right n := by
  rw [partition,arbor_iff]

#print axioms arbor_partition
end Ytosk.Inverse.Index.Strip
