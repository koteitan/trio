import Inverse.ArborTop

/-! # Agreement with prefix search and rank on the closed Canopy interval -/
namespace Ytosk.Inverse.Canopy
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

def segment := roof_tree.cut

theorem high_lt : rank Arch.summit < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem includes (h : Arch.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans high_lt.le)

theorem contains_high : segment.Inside Witness.highM := includes Arch.contains_high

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
  "extended Buchholz through psi_0(psi_omega(Omega_omega+Omega_1))"
  "拡張ブーフホルツの記法で (000)(111)(210)(210) の値以下"
  "standard BM4 matrices through (000)(111)(210)(210)"
  "(000)(111)(210)(210) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (segment_domain a).mpr (segment.inside_iff contains_high B).mpr)

theorem output_lt {L : List T} (h : Valid L) : TRIO.seqlex (output L) roof.1 := by
  cases L with
  | nil => exact (h.1 rfl).elim
  | cons x L =>
    obtain ⟨ht,hn⟩ : Stack.Tree (bits x) x ∧ bits x ≠ [] := h.data.1 _ List.mem_cons_self
    have he : col (bits x) 0 = (0,0,0) := Principal.head ⟨_,ht.data.1,ht.data.2.1⟩
    rw [output,pairs,List.map_cons,trunk,entries_cons,piece_eq]
    generalize bits x = M at hn he ⊢
    cases M with
    | nil => contradiction
    | cons a M =>
      change a = _ at he
      subst a
      exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inl (.inr ⟨rfl,.inl (by decide)⟩)⟩⟩⟩

theorem extends_run {a : Term} (h : run? a = some M) : segment.run? a = some M := by
  obtain ⟨⟨hs,hn⟩,hv⟩ := run_sound h
  refine run_iff.mpr ⟨hs,hn,?_,hv⟩
  unfold run? at h
  split at h
  · have hh := (Arch.run_iff.mp h).2.2.1
    exact fun e => hh (TRIO.seqlex_trans (Peel.lex.mp high_lt) e)
  obtain ⟨L,hl,_,rfl⟩ := convert_iff.mp h
  exact fun e => seqlex_irrefl _ (TRIO.seqlex_trans e (output_lt hl))

theorem direct_rank (a : exbOT.State) (B : trio.State) (h : run? a.1 = some B.1) :
    Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 := by
  have hh := extends_run h
  exact (run_iff_rank a B (.inr (run_iff.mp hh).2.2.1)).mp hh

theorem direct_locate (a : exbOT.State) (B : trio.State) (h : run? a.1 = some B.1) :
    Locate.run a.1 (Locate.budget B.1.length) = some B.1 :=
  (locate_iff_rank a B (.inr (run_iff.mp (extends_run h)).2.2.1)).mpr (direct_rank a B h)

#print axioms direct_rank
#print axioms direct_locate

theorem complete_above : Complete ↔
    ∀ B, Earlier B → Weak.Blocks.Pending Grove.Peak.rule B → rank roof < rank B → Correct B := by
  rw [Grove.Peak.rank_iff]
  refine ⟨fun f B ih h _ => f B ih h,fun f B ih h => ?_⟩
  rcases le_or_gt (rank B) (rank roof) with hl|hl
  · exact BMRank.of_tree (roof_tree.path roof rfl ((Locate.inside_rank segment B).mpr hl))
  exact f B ih h hl

#print axioms complete_above
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Ytosk.Inverse.Canopy

namespace Ytosk.Inverse.Index.Strip
open Forest (Earlier)
open Canopy (roof ceiling roof_tree segment)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem canopy_barrier : Barrier roof ceiling := by
  refine ⟨roof_tree.eval,?_,?_,Stack.bounds segment (A:=roof) .refl (by decide)⟩
  · intro A h
    exact (segment.smaller (A:=roof) .refl (BMRank.rank_lt_iff.mp h)
      (evaluate_val roof.2.1 roof.2.2) (evaluate_val A.2.1 A.2.2)).trans_eq roof_tree.eval
  refine ⟨by decide,fun i hi hl => ?_⟩
  change i < 4 at hl
  interval_cases i <;> decide

def BeyondCanopy := Bridge roof (layer 2) ceiling (point .row 2)

theorem canopy_iff : First ↔ BeyondCanopy := by
  rw [← first_iff,bridge_iff canopy_barrier (row 1) (by decide)]
  exact and_iff_right (canopy_barrier.tree_iff.mpr roof_tree)

theorem canopy_partition : Earlier wall ↔ BeyondCanopy ∧ ∀ n, Left n ∧ Right n := by
  rw [partition,canopy_iff]

#print axioms canopy_partition
end Ytosk.Inverse.Index.Strip
