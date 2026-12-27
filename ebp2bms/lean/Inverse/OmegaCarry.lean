import Inverse.OmegaClimb

/-! # Passing a final term through earlier cells -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)


open Normal (feed)
open Mountain (reset)
variable {y : T}

def carry (n r : Nat) (x : T) :=
  if x ≤ peak n r then app (peak n r) (node r x) else x

theorem carry_gt (n r : Nat) (x : T) : peak n r < carry n r x := by
  unfold carry
  split
  · exact Partial.rise
  · exact lt_of_not_ge ‹_›

theorem Partial.carry_eq (h : Partial n (r+1) k x) :
    sf (psi (natT r) (app (peak n r) (Levels.node r x)) z) = psi (natT r) (carry n r x) z := by
  have hr : natT r < idx r := Strip.mono (Nat.lt_succ_self _)
  have he : spArg (natT r) z (peak n r) = peak n r := by
    have hh := sf_psi_spArg (isOT_natT r) (peak_ot n r)
    exact (psi.inj (hh.symm.trans (sf_ot ((valid n r).valid (isOT_natT _))))).2.1
  rw [sf_psi_spArg (isOT_natT _) h.order,spArg_app,he]
  change psi _ (feed _ _ _ _) _ = _
  rcases le_or_gt x (peak n r) with hh|hh
  · rw [feed,step_append h.node h.order (fun h => (hh.not_gt h).elim),carry,if_pos hh];rfl
  rw [reset hr hh,Ramp.high_feed (h.high ((z_le _).trans_lt hh).ne') hr h.node,carry,if_neg hh.not_ge]

theorem Partial.up (h : Partial n (r+1) k x) : Partial n r (k+1) (carry n r x) := by
  obtain ⟨y,hy,he⟩ := h.merge
  rw [h.carry_eq] at he
  rw [(psi.inj he).2.1];exact hy

def finish (n r j : Nat) : Nat → T
  | 0 => climbArg n r (peak n r) j
  | k+1 => carry (n+1) r (finish n (r+1) j k)

theorem finish_partial (n r j k : Nat) : Partial (n+1) r k (finish n r j k) := by
  induction k generalizing r with
  | zero => exact (lower_full n r).partialAt j
  | succ k ih => exact (ih _).up

theorem finish_stage (n r k j : Nat) : finish n r (j+1) k = stage n (r+k) j := by
  induction k generalizing r with
  | zero => exact climb_stage n r j
  | succ k ih =>
    rw [finish,ih,carry,if_neg (above_prev _ _ _ (by omega : r < r+1+k)).not_ge,
      show r+1+k = r+(k+1) by omega]

theorem finish_head (hi : i < r) (hl : peak (n+1) i < finish n r j k) :
    peak (n+1) i < head (finish n r j k) := by
  induction k generalizing r with
  | zero =>
    cases j with
    | zero => exact hl
    | succ j => exact hl
  | succ k ih =>
    rw [finish,carry] at hl ⊢
    by_cases h : finish n (r+1) j k ≤ peak (n+1) r
    · rw [if_pos h];exact mono _ hi
    · rw [if_neg h] at hl ⊢;exact ih (by omega) hl

theorem carry_lt (hl : x < finish n (r+1) j k) :
    carry (n+1) r x < finish n r j (k+1) := by
  let y := finish n (r+1) j k
  rw [finish,carry,carry]
  by_cases h : y ≤ peak (n+1) r
  · rw [if_pos (hl.le.trans h),if_pos h]
    exact (app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩))
  rw [if_neg h]
  split
  · have hh := finish_head (Nat.lt_succ_self r) (lt_of_not_ge h)
    change peak (n+1) r < head y at hh
    change app _ _ < y
    generalize y = v at hh ⊢
    cases v with
    | z => exact (not_lt_z _ hh).elim
    | psi => exact lt_of_head_lt hh
  exact hl

#print axioms carry_lt
end Ytosk.Inverse.Index.OmegaTower

