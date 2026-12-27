import Inverse.OmegaPrefix

/-! # Closure of the prefix search at towers indexed by omega -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Term (exbOT)
open Locate
open Relation

theorem live_top (n : Nat) : live (top n) := by
  have h : col (top n) (cell 0 0 n).length = (1,1,1) := Blocks.col_right _ _ 0
  unfold live
  rw [show (top n).length-1 = (cell 0 0 n).length by simp [top],h];decide

theorem cross {c : Cursor} (hc : c.Valid) (ht : c.top = top n) (hl : c.size < (expand (top n) (k+1)).length) :
    Visit (compareTerm (psi z (peak n k) z)) c (expand (top n) (k+1)) := by
  have he := stream_eq hc ht hl
  rcases (show c.size+1 ≤ (expand (top n) (k+1)).length from hl).eq_or_lt with h|h
  · rw [h,List.take_length] at he
    have hu := (data n k).value (.exp _ (top_data n).1.1) (expand_ne_SRO (top_data n).1.1 _)
    rw [← he]
    exact .here (by rw [compareTerm,he,if_pos hu])
  exact .right (lt_test (by rw [he];exact bound h)) (cross hc.right.1 ht h)
termination_by (expand (top n) (k+1)).length-c.size
decreasing_by change _ - (c.size+1) < _;omega

theorem positive (n k : Nat) :
    Hit (exbOT.step (source n) (k+1)) (trio.step (matrixAt n) (k+1)) := by
  rw [Hit,step_eq,value,(limit_seq _ _).2]
  change Found (compareTerm (psi z (peak n k) z)) (expand (top n) (k+1))
  have hv := (data n k).value (.exp _ (top_data n).1.1) (expand_ne_SRO (top_data n).1.1 _)
  cases k with
  | zero =>
    rw [← hv,expand_top,runs_next,show runs 1 1 n 0 = [] from rfl,List.append_nil]
    exact (row_path n).found
  | succ k =>
    have hi : Found (compareTerm (evaluate (top n))) (top n) := by
      have h : Found (compareTerm (readTerm (source n).1)) (top n) := hit n
      rw [show readTerm (source n).1 = term wT (n+1) from step_value (next omegaIndex) omegaIndex rfl _] at h
      rw [value];exact h
    have hl : (top n).length-1 < (expand (top n) (k+2)).length := by
      have hh := Cursor.growth (top_data n).1.1 (live_top n) (show 1 < k+2 by omega)
      simpa [expand_one] using hh
    apply enter hi _ _ (live_top n) (fun d hd he hs => cross hd he (by rw [hs];exact hl))
    · intro i hh
      have h1 : i ≤ (expand (top n) 1).length := by rw [expand_one,List.length_take];omega
      have hh' := bound (n := n) (k := k+1) (j := i) (by change i < (expand (top n) (k+2)).length;omega)
      rw [Cursor.keep (by omega : 1 ≤ k+2) h1,expand_one,List.take_take,min_eq_left (by omega)] at hh'
      exact hh'
    rw [← hv,eval_step,value]
    exact (Normal.omega_ot (top_data n).2.ot (limit_seq n 0).1 _).2

def child (n : Nat) : Nat → trio.State
  | 0 => first n
  | k+1 => trio.step (matrixAt n) (k+1)

theorem child_hit (n k : Nat) : Hit (exbOT.step (source n) k) (child n k) := by
  cases k with
  | zero => exact first_hit n
  | succ k => exact positive n k

theorem closed (n : Nat) : Locate.Closed (source n) (matrixAt n) := by
  constructor
  · rintro _ ⟨_,k,rfl⟩;exact ⟨_,child_hit n k⟩
  rintro _ ⟨_,k,rfl⟩
  cases k with
  | zero =>
    refine ⟨Witness.num 0,?_⟩
    change Found (compareTerm z) (expand (top n) 0)
    rw [expand_top]
    exact found_iff.mpr (.inl ⟨rfl,rfl⟩)
  | succ k => exact ⟨_,positive n k⟩

#print axioms positive
#print axioms closed
end Ytosk.Inverse.Index.OmegaTower
