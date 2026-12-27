import Inverse.VaultLadderTest

/-! # Excluding certified third-row expansions from the first failure -/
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

def outsideLadder (M : Mat) := outsideShort M && !(Ladder.found M)

theorem outsideLadder_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : outsideLadder D.1 = true := by
  rw [outsideLadder,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨outsideShort_of hc hd ih hn,fun h => hn (certify hc ih
    (Ladder.found_sound D.2 hc.regular.atomic h).1)⟩

theorem complete_iff_outsideLadder :
    Complete ↔ ∀ M, outsideLadder M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_outsideShort.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (outsideLadder_of hc hd ih hn))))

#print axioms complete_iff_outsideLadder
end Rise
end Ytosk.Inverse.Vault.Replay
