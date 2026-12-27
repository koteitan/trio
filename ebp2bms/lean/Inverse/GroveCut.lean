import Inverse.GroveTower

/-! # The inverse and rank preservation through psi_0(psi_w(W_w+1) + W_2) -/
namespace Ytosk.Inverse.Grove
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
namespace Peak

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {B C : trio.State}

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem roof_gt : rank Weak.Stairs.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

def segment := roof_tree.cut

theorem includes (h : Weak.Stairs.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans roof_gt.le)

theorem contains_high : segment.Inside Witness.highM := includes Weak.Stairs.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ ceiling := by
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
    (h.imp (domain a).mpr (segment.inside_iff contains_high C).mpr))

theorem run_top : segment.run? (writeTerm ceiling) = some roof.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val roof_tree

def goals := segment.goals contains_high
  "extended Buchholz through the (110)(221)(320)(300)(220) extension of the fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(110)(221)(320)(300)(220) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(110)(221)(320)(300)(220)"
  "(000)(111)(210)(200)(110)(221)(320)(300)(220) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (B : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex roof.1 B.1) :
    segment.run? a.1 = some B.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val a.1 :=
  segment.run_iff_rank a B (h.imp (domain a).mpr (segment.inside_iff contains_high B).mpr)

theorem line_run (n : Nat) :
    Locate.run (writeTerm (term n)) (Locate.budget (trio.step roof n).1.length) =
      some (Fan.summit.1 ++ blocks 1 n) := by
  have hl := BMRank.decrease (B := roof) (A := trio.step roof n) ⟨show roof.1 ≠ [] by decide,n,rfl⟩
  have hh := endpoint.down ((Locate.inside_rank segment (trio.step roof n)).mpr hl.le)
  rw [Locate.roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded] at hh
  rw [← expansion,← (line_tree n).eval]
  apply Locate.found_bounded.mp
  rw [read_write];exact hh.2

theorem complete_above : Complete ↔
    ∀ B, Earlier B → Weak.Stairs.PendingAll B → rank roof < rank B → Correct B := by
  rw [Weak.Stairs.rank_iff]
  refine ⟨fun f B ih h _ => f B ih h,fun f B ih h => ?_⟩
  rcases le_or_gt (rank B) (rank roof) with hl|hl
  · exact BMRank.of_tree (roof_tree.path roof rfl ((Locate.inside_rank segment B).mpr hl))
  exact f B ih h hl

#print axioms complete_above
#print axioms line_run
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Peak
end Ytosk.Inverse.Grove

