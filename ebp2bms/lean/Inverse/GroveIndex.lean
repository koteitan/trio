import Inverse.GroveConvert
import Inverse.NextChecked

/-! # The gap in the second layer containing the diagonal cutoff -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next Domain zero omegaIndex)
open Googology.Goals
namespace Joined
open Grove.Diagonal (roof ceiling segment)

def leftEnd := member omegaIndex 1
def rightEnd := exbOT.step (member omegaIndex 2) 0
def L := lower omegaIndex 1
def R := LinkFirst.first (X:=omegaIndex) (by unfold LinkCell.Linked; decide) 1

theorem left : Graph leftEnd L := .old (member_dom _ _)
theorem right : Graph rightEnd R :=
  .point (.link (X:=omegaIndex) (by unfold LinkCell.Linked; decide) 1 0)

theorem low : rank L < rank roof := by
  apply Peel.lex.mpr
  change TRIO.seqlex (Extension.translate (member omegaIndex 1).1) _
  rw [Extension.on_member]
  exact Search.lex_iff.mp (by decide)
theorem high : rank roof < rank R := Peel.lex.mpr (Search.lex_iff.mp (by decide))
theorem left_lt : readTerm leftEnd.1 < ceiling := by
  rw [leftEnd,Extension.member_eq]
  decide
theorem right_lt : ceiling < readTerm rightEnd.1 := by
  unfold rightEnd
  rw [Band.actual (X:=omegaIndex) (by decide) 1]
  decide


theorem gap (g : Graph a D) : readTerm a.1 ≤ readTerm leftEnd.1 ∨
    readTerm rightEnd.1 ≤ readTerm a.1 := by
  by_cases h : readTerm a.1 ≤ readTerm leftEnd.1
  · exact .inl h
  right
  by_contra! hh
  have p : Point omegaIndex 1 rightEnd R :=
    .link (X:=omegaIndex) (by unfold LinkCell.Linked; decide) 1 0
  obtain ⟨_,k,rfl⟩ := interval g p.ne (lt_of_not_ge h) (hh.trans p.below.1)
  exact hh.not_ge ((strict p.ne 1).monotone (Nat.zero_le k))

theorem split (g : Graph a D) :
    (readTerm a.1 ≤ readTerm leftEnd.1 ∧ rank D ≤ rank L) ∨
    (readTerm rightEnd.1 ≤ readTerm a.1 ∧ rank R ≤ rank D) := by
  rcases gap g with h|h
  · exact .inl ⟨h,le_of_not_gt fun e => h.not_gt ((left.order g).mp e)⟩
  exact .inr ⟨h,le_of_not_gt fun e => h.not_gt ((g.order right).mp e)⟩

theorem sides (g : Graph a D) : readTerm a.1 ≤ ceiling ↔ rank D ≤ rank roof := by
  rcases split g with ⟨h,k⟩|⟨h,k⟩
  · exact iff_of_true (h.trans left_lt.le) (k.trans low.le)
  exact iff_of_false (right_lt.trans_le h).not_ge (high.trans_le k).not_ge

theorem overlap (g : Graph a D) (ha : readTerm a.1 ≤ ceiling) :
    segment.run? a.1 = some D.1 :=
  Grove.Diagonal.run_iff.mpr ⟨D.2.1,D.2.2,fun h => ((sides g).mp ha).not_gt (Peel.lex.mpr h),g.val⟩

theorem below (g : Graph a D) (ha : readTerm a.1 ≤ ceiling) : Correct D :=
  BMRank.of_tree (Grove.Diagonal.roof_tree.path roof rfl
    (show segment.Inside D from (inside_rank _ _).mpr ((sides g).mp ha)))


def Uncovered (X : exbE0.State) (n : Nat) :=
  Term.tw < X.1 ∨ X.1 = Term.tw ∧ 0 < n

theorem levels (X : exbE0.State) : StrictMono (fun i => readTerm (member X i).1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [member,step_value (next X) X rfl]
  exact term_lt _ i

theorem cutoff (p : Point X n a D) :
    Uncovered X n ↔ readTerm rightEnd.1 ≤ readTerm a.1 := by
  constructor
  · intro h
    have hl : readTerm leftEnd.1 ≤ readTerm (member X n).1 := by
      rcases h with h|⟨he,h⟩
      · exact ((read_lt _ _).mpr (Extension.term_cross omegaIndex X h 1 n)).le
      obtain rfl : X = omegaIndex := Subtype.ext he
      exact (levels omegaIndex).monotone h
    exact (gap (.point p)).resolve_left (hl.trans_lt p.above.1).not_ge
  intro h
  rcases Term.lt_trichotomy Term.tw X.1 with h'|he|h'
  · exact .inl h'
  · obtain rfl : X = omegaIndex := Subtype.ext he.symm
    refine .inr ⟨rfl,Nat.pos_of_ne_zero ?_⟩
    rintro rfl
    exact (h.trans_lt p.below.1).not_gt (left_lt.trans right_lt)
  have ht := (read_lt _ _).mpr (Extension.term_cross X omegaIndex h' (n+1) 1)
  exact ((h.trans_lt (p.below.1.trans ht)).not_gt (left_lt.trans right_lt)).elim

theorem covered (p : Point X n a D) (h : ¬ Uncovered X n) : Correct D := by
  have hl := (gap (.point p)).resolve_right (mt (cutoff p).mpr h)
  exact below (.point p) (hl.trans left_lt.le)

theorem rank_iff : RankGoal ↔ ∀ X n, Uncovered X n → ∀ i,
    let a := exbOT.step (member X (n+1)) i
    Rewrite.rank (bmsAllL_wf 2) (asGoal a) = Rewrite.rank Term.exbOT_wf a := by
  constructor
  · intro h X n _ i
    obtain ⟨_,_,hr⟩ := h ()
    exact hr _ (.inr (.inr ⟨_,member_dom X (n+1),LinkCell.Aligned.ne,i,rfl⟩))
  intro h
  apply rank_goal_iff.mpr
  intro X n a D p _
  by_cases hn : Uncovered X n
  · apply (Graph.point p).correct.mp
    obtain ⟨_,i,rfl⟩ := p.rel
    exact h X n hn i
  exact covered p hn

#print axioms gap
#print axioms cutoff
#print axioms rank_iff

end Joined
end Ytosk.Inverse.Index.NextLayer

