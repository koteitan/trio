import Inverse.VaultLimit

/-! # Rank through 000 111 210 210 110 221 320 300 411 510 510 220 310 300 -/
namespace Ytosk.Inverse.Vault.Bound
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

/-- The outer term must be standard. Normalization is allowed inside the 210 column. -/
theorem forest_rank {x g : T} {D : trio.State} (hw : Arbor.Body g (Levels.idx 0) 3 M x)
    (hl : x ≤ Inlay.stop)
    (hd : D.1 = Canopy.roof.1 ++ (Inlay.fixed ++ (2,1,0)::M))
    (ho : isOT (Spire.base.val Inlay.arg (Low.part x)) = true) :
    evaluate D.1 = Spire.base.val Inlay.arg (Low.part x) ∧
    rank D = BMRank.value (Spire.base.val Inlay.arg (Low.part x)) ∧
    ∀ E : trio.State, ¬ TRIO.seqlex D.1 E.1 → Correct E := by
  have ht : Tree D.1 (Spire.base.val Inlay.arg (Low.part x)) := by
    rw [hd]
    exact (normalized (a':=first) hw hl (Spire.Scope.root Inlay.Sub.initial) ⟨_,start,le_rfl,rfl⟩ Canopy.large.toBase
      le_rfl (hd ▸ D.2) ho).seed.tree
  have hr := BMRank.of_tree (A:=D) (ht.path D rfl .refl)
  refine ⟨ht.eval,hr.2.trans (congrArg BMRank.value ht.eval),?_⟩
  intro E he
  rcases (Criterion.lex_le (A:=E) (B:=D) he).eq_or_lt with he'|he'
  · rw [Common.injective he'];exact hr
  exact BMRank.of_tree (ht.path D rfl (BMRank.rank_lt_iff.mp he').to_reflTransGen)

#print axioms forest_rank

def roof := Upper.top
def ceiling := Upper.value
theorem roof_tree : Tree roof.1 ceiling := Upper.top_tree
def segment := roof_tree.cut

theorem formula : ceiling =
    psi z (app (Canopy.fruit (Om one))
      (psi one (app (Canopy.fruit Canopy.ceiling) (psi two (app (Om one) one) z)) z)) z := rfl

theorem expand_roof (n : Nat) :
    expand roof.1 n = Crown.Q ++ Normal.many [(2,2,0),(3,1,0)] n := Upper.step_matrix n

theorem eval_expand (n : Nat) :
    evaluate (expand roof.1 n) = fs ceiling (natT n) := Upper.step_eval n

theorem intermediate : rank Vault.top < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

#print axioms expand_roof
#print axioms eval_expand

theorem high_lt : rank Crown.Bound.roof < rank roof := Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem includes (h : Crown.Bound.segment.Inside B) : segment.Inside B :=
  (Locate.inside_rank _ _).mpr ((BMRank.le h).trans high_lt.le)

theorem contains_high : segment.Inside Witness.highM := includes Crown.Bound.contains_high

theorem rank_all (D : trio.State) (hd : ¬ TRIO.seqlex roof.1 D.1) : BMRank.Correct D :=
  BMRank.of_tree (roof_tree.path roof rfl ((segment.inside_iff contains_high D).mpr hd))

#print axioms rank_all
end Ytosk.Inverse.Vault.Bound
