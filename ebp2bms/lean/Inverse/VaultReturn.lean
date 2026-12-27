import Inverse.VaultForestSucc

/-! # After a 200, a minimal failure must return to depth one -/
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

namespace Rise
open Groups (pack label Placed)
open Peak (rest level witness)

def returns (M : Mat) : Bool :=
  decide (col M 0 ≠ (2,0,0)) || (List.range M.length).any (fun i => decide (entry M 0 i < 2))

theorem back (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : returns (rest k D.1) = true := by
  have hl := long_rest hc hd ih hn
  rcases hc.place with ⟨_,_,Q,he,_⟩|⟨W,h,c,Q,he,hc'⟩
  · rw [Peak.rest_low he];rfl
  have hs : Peak.skip (c::Q) = c::Q := by rcases hc' with rfl|rfl|rfl|rfl <;> rfl
  rw [Peak.rest_high he,hs] at hl ⊢
  rw [returns,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  change c ≠ _ ∨ _
  by_cases hz : c = (2,0,0)
  · subst c
    right
    by_contra hf
    let R := (2,0,0)::Q
    have hb : Badge.Floor 2 R := by
      intro i hi
      exact le_of_not_gt fun hh => hf ⟨i,List.mem_range.mpr hi,decide_eq_true hh⟩
    let M := Deep.shift 2 0 R
    have hm : 2 ≤ M.length := by simpa [M,Deep.shift,R] using hl
    have he' : D.1 = Groups.chain k (W.map label) ++ Groups.liftBy 2 M := by
      rw [show Groups.liftBy 2 M = R from Deep.shift_back hb];exact he
    have hr := core hc hd
    have d := (Gaps.base_high hr ih h).2
    obtain ⟨_,h₁,h₂⟩ := Gaps.branch hr ih h
    obtain ⟨ht,n,hu⟩ := Incline.Projection.earlier d h₂ ih he'
      (List.length_pos_iff.mp (by omega)) rfl
    exact hn (certify hc ih (Incline.Projection.bounds d h₁ ht hm he' D.2 hu))
  exact .inl hz

def unresolved (M : Mat) :=
  pending M && (List.range ((M.length-2)/3+1)).any
    (fun k => level k M && decide (2 ≤ (rest k M).length) && returns (rest k M))

theorem unresolved_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : unresolved D.1 = true := by
  have hl := Peak.length_bound hc
  simp only [unresolved,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨pending_of hc hd ih hn,k,by omega,⟨Peak.level_of hc hd,long_rest hc hd ih hn⟩,back hc hd ih hn⟩

theorem complete_iff_unresolved :
    Complete ↔ ∀ M, unresolved M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_pending.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (unresolved_of hc hd ih hn))))

#print axioms back
#print axioms complete_iff_unresolved
end Rise
end Ytosk.Inverse.Vault.Replay
