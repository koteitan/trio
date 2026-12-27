import Inverse.OmegaBridge

/-! # Decomposing the first infinite successor case into disjoint intervals -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)
open OmegaTower (top matrixAt)
open Forest (Earlier Atomic Certified)
variable {D E : trio.State} {u : Mode}
open Grove
variable {a b : exbOT.State}

theorem start : Barrier Diagonal.roof Diagonal.ceiling := by
  refine ⟨Diagonal.roof_tree.eval,?_,?_,Stack.bounds Diagonal.segment
    (A := Diagonal.roof) .refl (by decide)⟩
  · intro A h
    exact (Diagonal.segment.smaller (A := Diagonal.roof) .refl
      (BMRank.rank_lt_iff.mp h) (evaluate_val Diagonal.roof.2.1 Diagonal.roof.2.2)
      (evaluate_val A.2.1 A.2.2)).trans_eq Diagonal.roof_tree.eval
  refine ⟨by decide,fun i hi hl => ?_⟩
  change i < 6 at hl
  interval_cases i <;> decide

theorem interleave (n : Nat) :
    point .row (n+1) < term wT (n+1) ∧ term wT (n+1) < point .row (n+2) := by
  have hl := (sandwich (next omegaIndex) omegaIndex rfl (by decide) (by decide) (n+1)).1
  rw [step_value _ _ rfl,OmegaTower.row_eq] at hl
  rw [← layer_value,← layer_value]
  exact ⟨OmegaTower.base_lt _ (by omega : 0 < n+1),hl⟩

theorem earlier_rows : Earlier wall ↔ ∀ n, Earlier (layer (n+2)) := by
  constructor
  · intro h n A ha
    exact h _ (BMRank.rank_lt_iff.mp ((BMRank.lt ha).trans (layer_lt _)))
  intro h A ha
  obtain ⟨m,hm⟩ := safe_iff.mpr (BMRank.lt ha)
  exact h m A (BMRank.rank_lt_iff.mp ((fits_iff.mp hm).trans (increasing (by omega : m < m+2))))

def First := Bridge Diagonal.roof (layer 2) Diagonal.ceiling (point .row 2)
def Left (n : Nat) :=
  Bridge (layer (n+2)) (matrixAt (n+1)) (point .row (n+2)) (term wT (n+2))
def Right (n : Nat) :=
  Bridge (matrixAt (n+1)) (layer (n+3)) (term wT (n+2)) (point .row (n+3))

theorem first_iff : Earlier (layer 2) ↔ First := by
  rw [bridge_iff start (row 1) (by decide)]
  exact and_iff_right (start.tree_iff.mpr Diagonal.roof_tree)

theorem split (n : Nat) :
    Earlier (layer (n+3)) ↔ Earlier (layer (n+2)) ∧ Left n ∧ Right n := by
  rw [bridge_iff (tag (n+1)) (row (n+2)) (interleave (n+1)).2,
    bridge_iff (row (n+1)) (tag (n+1)) (interleave (n+1)).1,and_assoc]
  rfl

theorem partition : Earlier wall ↔ First ∧ ∀ n, Left n ∧ Right n := by
  rw [earlier_rows]
  constructor
  · intro h
    exact ⟨first_iff.mp (h 0),fun n => ((split n).mp (h (n+1))).2⟩
  rintro ⟨h,h'⟩ n
  induction n with
  | zero => exact first_iff.mpr h
  | succ n ih => exact (split n).mpr ⟨ih,h' n⟩

theorem rank_at (h : First) (h' : ∀ n, Left n ∧ Right n) :
    TrioRankAt (next omegaIndex) := wall_rank (partition.mpr ⟨h,h'⟩)

theorem tower_at (h : First) (h' : ∀ n, Left n ∧ Right n) (m : Nat) :
    Extension.EqualRank _ (Extension.member_dom omegaIndex (m+1)) := by
  rw [Extension.rank_iff,OmegaTower.image]
  have he := earlier_rows.mp (partition.mpr ⟨h,h'⟩) m
  exact BMRank.of_tree (A := matrixAt m) (he _ (BMRank.rank_lt_iff.mp
    (((tag m).compare (row (m+1))).mpr (interleave m).2)))

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.partition
#print axioms Ytosk.Inverse.Index.Strip.rank_at
#print axioms Ytosk.Inverse.Index.Strip.tower_at
