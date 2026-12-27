import Inverse.ArchTop
import Inverse.OmegaPartition

/-! # Unconditional rank and agreement up to psi_0(psi_w(W_w+2)) -/
namespace Ytosk.Inverse.Arch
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

def segment := summit_tree.cut

theorem high_lt : rank Grove.Diagonal.roof < rank summit := Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem includes (h : Grove.Diagonal.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans high_lt.le)

theorem contains_high : segment.Inside Witness.highM := includes Grove.Diagonal.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip summit.1 = true
  decide

theorem locate_iff_rank (a : exbOT.State) (C : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit.1 C.1) :
    Locate.run a.1 (Locate.budget C.1.length) = some C.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed C) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank
    (h.imp (domain a).mpr (segment.inside_iff contains_high C).mpr))

theorem run_top : segment.run? (writeTerm ceiling) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_omega+2))"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(200) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(200)"
  "(000)(111)(210)(200)(200) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (domain a).mpr (segment.inside_iff contains_high B).mpr)



theorem complete_above : Complete ↔
    ∀ B, Earlier B → Weak.Blocks.Pending Grove.Peak.rule B → rank summit < rank B → Correct B := by
  rw [Grove.Peak.rank_iff]
  refine ⟨fun f B ih h _ => f B ih h,fun f B ih h => ?_⟩
  rcases le_or_gt (rank B) (rank summit) with hl|hl
  · exact BMRank.of_tree (summit_tree.path summit rfl ((Locate.inside_rank segment B).mpr hl))
  exact f B ih h hl

#print axioms complete_above
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Ytosk.Inverse.Arch


namespace Ytosk.Inverse.Index.Strip
open Forest (Earlier)
open Arch (summit ceiling summit_tree segment)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem arch_barrier : Barrier summit ceiling := by
  refine ⟨summit_tree.eval,?_,?_,Stack.bounds segment (A:=summit) .refl (by decide)⟩
  · intro A h
    exact (segment.smaller (A:=summit) .refl (BMRank.rank_lt_iff.mp h)
      (evaluate_val summit.2.1 summit.2.2) (evaluate_val A.2.1 A.2.2)).trans_eq summit_tree.eval
  refine ⟨by decide,fun i hi hl => ?_⟩
  change i < 5 at hl
  interval_cases i <;> decide

def BeyondArch := Bridge summit (layer 2) ceiling (point .row 2)

theorem arch_iff : First ↔ BeyondArch := by
  rw [← first_iff,bridge_iff arch_barrier (row 1) (by decide)]
  exact and_iff_right (arch_barrier.tree_iff.mpr summit_tree)

theorem arch_partition : Earlier wall ↔ BeyondArch ∧ ∀ n, Left n ∧ Right n := by
  rw [partition,arch_iff]

#print axioms arch_partition
end Ytosk.Inverse.Index.Strip

