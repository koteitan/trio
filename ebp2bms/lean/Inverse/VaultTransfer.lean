import Inverse.VaultRead
import Inverse.VaultCut

/-! # First arguments and order of the SRO markers -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem base (k : Nat) (ih : Earlier (A k)) : After.Base (A k).1 (tw one (k+2)) := by
  obtain ⟨hc,ho⟩ := Markers.direct_ready k ih
  unfold Certified at hc
  rw [Markers.eval_top] at hc
  refine ⟨⟨Forest.base _,hc,ho,?_⟩,Gaps.first_arg k⟩
  rw [Gaps.first_arg];exact large k z

theorem monotone : StrictMono Markers.top := by
  apply strictMono_nat_of_lt_succ
  intro k
  have ht := Markers.tw_lt (show one < Om one by decide) (k+2)
  rw [Markers.tw_snoc] at ht
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ht⟩)

theorem unbounded (D : trio.State) : ∃ k, rank D ≤ rank (A k) := by
  have h := Common.below D
  rw [Common.height_eq,Ordinal.lt_iSup_iff] at h
  obtain ⟨k,hk⟩ := h
  exact ⟨k,Order.lt_succ_iff.mp hk⟩

#print axioms base
#print axioms unbounded
end Ytosk.Inverse.Vault.Replay
