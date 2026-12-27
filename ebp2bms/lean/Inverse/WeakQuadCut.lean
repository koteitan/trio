import Inverse.WeakQuadEnd

/-! # A certified inverse up to the shifted Fan fixed point -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem fan_bound (t : T) : Low.Large Fan.summit.1 t := by
  intro q hq
  have he : Snoc.arg Fan.summit.1 = threshold := by decide
  rw [he] at hq
  rw [show q = threshold from List.mem_singleton.mp hq]
  exact (psi_lt_psi_z_iff.mpr (.inl (by decide : one < wT))).le

def roof : trio.State :=
  ⟨End.put Fan.summit.1,Locate.accepts_iff.mp (by decide)⟩
def term := End.ceiling threshold

theorem roof_tree : Tree roof.1 term :=
  End.tree fan_regular.toLarge fan_base (fan_bound _) le_rfl roof.2

theorem roof_gt : rank Cap.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

def line (n : Nat) := trio.step roof n

theorem line_tree (n : Nat) : Tree (line n).1 (End.tower threshold n) :=
  End.limit_kid fan_regular.toLarge fan_base (fan_bound _) le_rfl roof.2 n

theorem line_value (n : Nat) :
    Val (line (n+1)).1 (fs term (natT n)) := by
  rw [term,End.limit_fs_eq];exact Tower.val (line_tree _)

theorem line_below (n : Nat) : rank (line n) < rank roof :=
  BMRank.rank_lt_iff.mpr (.single ⟨show roof.1 ≠ [] by decide,n,rfl⟩)

def segment := roof_tree.cut
def stage (n : Nat) := (line_tree n).cut

theorem includes (h : Cap.segment.Inside A) : segment.Inside A :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans roof_gt.le)

theorem contains_high : segment.Inside Witness.highM := includes Cap.contains_high

theorem domain (a : exbOT.State) : segment.Below a ↔ readTerm a.1 ≤ term := by
  change readTerm a.1 ≤ evaluate roof.1 ↔ _
  rw [roof_tree.eval]

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex roof.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

theorem endpoint : Locate.Endpoint segment := by
  change Locate.roundTrip roof.1 = true
  decide

theorem stages (n : Nat) : Locate.Endpoint (stage n) :=
  endpoint.down ((Locate.inside_rank _ (line n)).mpr (line_below n).le)

theorem extends_line (n : Nat) {a : Term} (h : (stage n).run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := (stage n).run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,(Locate.inside_rank _ _).mpr
    ((BMRank.le ha).trans (line_below n).le)⟩,hv⟩

theorem locate_iff_rank (a : exbOT.State) (D : trio.State)
    (h : readTerm a.1 ≤ term ∨ ¬ TRIO.seqlex roof.1 D.1) :
    Locate.run a.1 (Locate.budget D.1.length) = some D.1 ↔
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  Locate.run_iff.symm.trans (endpoint.iff_rank
    (h.imp (domain a).mpr (segment.inside_iff contains_high D).mpr))

theorem run_top : segment.run? (writeTerm term) = some roof.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write];exact Tower.val roof_tree

def goals := segment.goals contains_high
  "extended Buchholz through the (110)(221)(320)(300)(210) extension of the fan"
  "拡張ブーフホルツの記法で (000)(111)(210)(200)(110)(221)(320)(300)(210) の値以下"
  "standard BM4 matrices through (000)(111)(210)(200)(110)(221)(320)(300)(210)"
  "(000)(111)(210)(200)(110)(221)(320)(300)(210) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ term ∨ ¬ TRIO.seqlex roof.1 A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)


#print axioms roof_tree
#print axioms line_value
#print axioms stages
#print axioms locate_iff_rank
#print axioms run_iff
#print axioms goalsAll
#print axioms rank_val
end Quad
end Ytosk.Inverse.Weak
