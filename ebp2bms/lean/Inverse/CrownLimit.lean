import Inverse.CrownGeneral

/-! # The limit of the lifted staircase -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem peak_lim (f : Front) (b : T) (n : Nat) :
    cof (f.val b peak) = .omega ∧
    fs (f.val b peak) (natT n) = f.val b (Low.part (Om (natT n))) := by
  have h := f.val_lim b (by decide : peak ≠ z) (by decide) n
  have he : fs peak (natT n) = Low.part (fs Lift.W (natT n)) :=
    (omega_psi one (by decide : cof Lift.W = .omega) n).2
  rw [he,Mountain.fs_W] at h
  exact h

theorem limit_good : Good limitM peak := by
  intro f hf P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (f.val b peak) := ((Spire.Scope.root f).data s peak_read hs ho).2.2
  have hc := (peak_lim f b 0).1
  apply close peak_read s hs
  refine Scheme.solved_seq (D:=D) (by simp [D,limitM]) hr hc ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot hc (n+2)
  refine ⟨_,?_,hot,(Nested.increasing hc (by omega : n < n+2)).le,hlt⟩
  have he : D.1 = P ++ f.fixed ++ limitM := (List.append_assoc _ _ _).symm
  rw [(peak_lim f b _).2] at hot ⊢
  rw [he,expand_limit]
  exact (stair n).known hf s hb hot

def Q := Canopy.roof.1 ++ initial.fixed
def top : trio.State := ⟨Q ++ limitM,Locate.accepts_iff.mp (by decide)⟩
def value := initial.val Inlay.arg peak

theorem closed_top : After.Closed Canopy.roof.1 top.1 (initial.arg Inlay.arg peak) := by
  have hs := top.2
  change standard (Canopy.roof.1 ++ initial.fixed ++ limitM) at hs
  change After.Closed _ (Canopy.roof.1 ++ initial.fixed ++ limitM) _
  rw [List.append_assoc] at hs ⊢
  exact limit_good initial initial_large Canopy.large.toBase le_rfl hs (by decide)

theorem top_tree : Tree top.1 value := closed_top.seed.tree

theorem top_range : Low.Range Witness.highM.1 top.1 :=
  Canopy.full_range.trans closed_top.range

theorem step_matrix (n : Nat) : expand top.1 n = Q ++ steps n := expand_limit Q n

theorem step_eval (n : Nat) :
    evaluate (expand top.1 (n+2)) = fs value (natT (n+2)) := by
  have hv := (omega_ot top_tree.data.2.2.ot (by decide) (n+2)).1
  have he : fs value (natT (n+2)) = initial.val Inlay.arg (Low.part (Om (natT (n+2)))) :=
    (peak_lim _ _ _).2
  have hs : standard (expand top.1 (n+2)) := (trio.step top _).2
  rw [he] at hv ⊢
  rw [step_matrix] at hs ⊢
  exact ((stair n).known initial_large Canopy.large.toBase le_rfl hv hs).1.eval

theorem step_zero : evaluate (expand top.1 0) = initial.val Inlay.arg z := by decide
theorem step_one : evaluate (expand top.1 1) = initial.val Inlay.arg (Om one) := by decide

theorem exact_indices (n : Nat) :
    evaluate (expand top.1 n) = fs value (natT n) ↔ 2 ≤ n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 => exact iff_of_true (step_eval n) (by omega)

#print axioms limit_good
#print axioms top_tree
#print axioms top_range
#print axioms step_eval
#print axioms exact_indices
end Ytosk.Inverse.Crown

