import Inverse.VaultThirdExact

/-! # Excluding both root cases for third-row copies from the first failure -/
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

def outsideThird (M : Mat) := outsideDelay M && !(ThirdRow.High.found M || ThirdRow.Moving.found M)

theorem outsideThird_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : outsideThird D.1 = true := by
  rw [outsideThird,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  refine ⟨outsideDelay_of hc hd ih hn,fun h => hn (certify hc ih ?_)⟩
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · exact ThirdRow.High.found_sound D.2 hc.regular.atomic hh
  exact ThirdRow.Moving.found_sound D.2 hc.regular.atomic hh

theorem complete_iff_outsideThird :
    Complete ↔ ∀ M, outsideThird M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_outsideDelay.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (outsideThird_of hc hd ih hn))))

#print axioms complete_iff_outsideThird
end Rise
end Ytosk.Inverse.Vault.Replay
