import Inverse.VaultSweep

/-! # Exhaustive finite lists of possible least disagreements -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


open Rise Peak
def potential (M : Mat) :=
  (List.range M.length).all (columnOK M) &&
    decide (col M (M.length-1) ≠ (1,1,0)) &&
    (List.range ((M.length-2)/3+1)).any (fun k =>
        level k M && decide (2 ≤ (rest k M).length) && returns (rest k M))

def localTest (M : Mat) :=
  Horizontal.found M || Horizontal.Short.found M || Horizontal.Delay.found M ||
    Horizontal.Layers.found M || Horizontal.Bumps.found M ||
    Ladder.found M || ThirdRow.High.found M || ThirdRow.Moving.found M ||
    ThirdRow.Rising.found M || ThirdRow.Stride.found M ||
    Socket.Path.found M || Pivot.Trace.found M || Pivot.Trace.Raised.found M

def remain (n : Nat) := list (fun M => potential M && !localTest M) n

theorem missed (h : outsideLayers M = true) : localTest M = false := by
  simp only [outsideLayers,outsideRaised,outsideBumps,outsideStride,outsideRising,outsideThird,
    outsideDelay,outsideLadder,outsideShort,outsideFlat,outsideTrace,outsidePath,
    Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  simp only [localTest,Bool.or_eq_false_iff]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,⟨h₇,h₈⟩⟩,h₉⟩,ha⟩,hb⟩,hc⟩,hd⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₃,h₄⟩,h₆⟩,hd⟩,hb⟩,h₅⟩,h₇⟩,h₈⟩,h₉⟩,ha⟩,h₁⟩,h₂⟩,hc⟩

theorem retained (hc : Candidate k D) (hd : Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) (hl : D.1.length ≤ n) : D.1 ∈ remain n := by
  apply covers D.2 hc.regular.atomic hc.regular.free _ hl
  have hb := Peak.length_bound hc
  simp only [potential,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,List.mem_range]
  exact ⟨⟨⟨fun _ hi => column_of hc hi,hc.regular.final⟩,
    k,by omega,⟨level_of hc hd,long_rest hc hd ih hn⟩,back hc hd ih hn⟩,
    missed (outsideLayers_of hc hd ih hn)⟩

theorem eligible_of_mem (h : M ∈ remain n) :
    standard M ∧ M.length ≤ n ∧ eligible M = true := by
  obtain ⟨hs,hl,hh⟩ := spec Cursor.initial h
  simp only [potential,Bool.and_eq_true,List.any_eq_true] at hh
  obtain ⟨⟨⟨ha,hb⟩,k,hk,⟨hc,_⟩,_⟩,_⟩ := hh
  simp only [eligible,Bool.and_eq_true,List.any_eq_true]
  exact ⟨hs,hl,⟨⟨Locate.accepts_iff.mpr hs,hb⟩,ha⟩,k,hk,hc⟩

theorem complete_iff :
    Complete ↔ ∀ n, ∀ M ∈ remain n, Remaining.At M := by
  constructor
  · exact fun h _ _ hm => witnessed.mp (complete_iff_witness.mp h _ (eligible_of_mem hm).2.2)
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (h _ _ (retained hc hd ih hn le_rfl)))

theorem complete_of_empty (h : ∀ n, remain n = []) : Complete :=
  complete_iff.mpr (fun n _ hm => by rw [h n] at hm;contradiction)

#print axioms retained
#print axioms complete_iff
#print axioms complete_of_empty
end Ytosk.Inverse.Vault.Sweep
