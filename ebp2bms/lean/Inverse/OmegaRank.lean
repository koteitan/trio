import Inverse.OmegaSeek
import Inverse.LocateRank

/-! # Using either fundamental-sequence terms or expansions to compare ranks -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

open Term (exbOT)
open Locate
variable {D : trio.State} {a : exbOT.State} {c : Cursor}

open BMRank (rank Correct)
open Extension (member_dom EqualRank)

theorem sub_rank (n k : Nat)
    (h : ∀ i, ∃ j ≥ i, Correct (second n k (j+1)) ∨ Correct (trio.step (stepState n k) (j+2))) :
    Correct (stepState n k) := by
  apply rank_of_cofinal (sub_hit _ _) (sub_closed _ _).input
  rintro _ ⟨hn,i,rfl⟩
  obtain ⟨j,hj,hc⟩ := h i
  have hle := BMRank.le (expansion_reach (stepState n k) (by omega : i ≤ j+2))
  have hl (m : Nat) := BMRank.decrease 
    (show trio.Rel (trio.step (stepState n k) m) (stepState n k) from ⟨hn,m,rfl⟩)
  rcases hc with hc|hc
  · exact ⟨_,hle.trans (middle n k j).1.le,(middle n k j).2.trans (hl _),hc,_,second_hit _ _ _⟩
  exact ⟨_,hle,hl _,hc,trail_hit _ _ _⟩

def CopiesCorrect (n k : Nat) := ∀ i, ∃ j ≥ i,
  Correct (second n k (j+1)) ∨ Correct (trio.step (stepState n k) (j+2))

theorem omega_rank (n : Nat) (h : ∀ i, ∃ k > i, CopiesCorrect n k) :
    EqualRank _ (member_dom omegaIndex (n+2)) := by
  apply rank_at
  intro i
  obtain ⟨k,hk,hh⟩ := h i
  refine ⟨_,hk,?_⟩
  change Correct (child (n+1) (k+1))
  rw [child_eq];exact sub_rank n k hh

theorem next_rank (h : ∀ m, ∃ n > m, ∀ i, ∃ k > i, CopiesCorrect n k) :
    Googology.Goals.TrioRankAt (next omegaIndex) := by
  apply successor_rank
  intro m
  obtain ⟨n,hn,hh⟩ := h m
  refine ⟨n+1,by omega,?_⟩
  intro i
  obtain ⟨k,hk,hh'⟩ := hh i
  refine ⟨_,hk,?_⟩
  change Correct (child (n+1) (k+1))
  rw [child_eq];exact sub_rank n k hh'

#print axioms omega_rank
#print axioms next_rank
end Ytosk.Inverse.Index.OmegaTower

