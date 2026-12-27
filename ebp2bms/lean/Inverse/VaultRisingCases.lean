import Inverse.VaultRisingRoute
import Inverse.VaultRecurrenceLimit

/-! # Excluding successive shifts at an interior copy root from the first failure -/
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

def outsideRising (M : Mat) := outsideThird M && !(ThirdRow.Rising.found M)

theorem outsideRising_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : outsideRising D.1 = true := by
  rw [outsideRising,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨outsideThird_of hc hd ih hn,fun h => hn (certify hc ih
    (ThirdRow.Rising.found_sound D.2 hc.regular.atomic h))⟩

theorem complete_iff_outsideRising :
    Complete ↔ ∀ M, outsideRising M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_outsideThird.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (outsideRising_of hc hd ih hn))))

#print axioms complete_iff_outsideRising
end Rise
end Ytosk.Inverse.Vault.Replay

namespace Ytosk.Inverse.Recurrence
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Vault.Replay

theorem complete_iff_rising :
    Complete ↔ ∀ M, standard M → Fixed.Large M → Rise.outsideRising M = true →
      Limit (sequence M) (evaluate M) := by
  constructor
  · intro hc M hs hl _
    let D : trio.State := ⟨M,hs⟩
    exact (limit_iff hl (earlier hc D)).mp (BMRank.complete_iff.mp hc D)
  intro hall
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn ((limit_iff hc.regular.toLarge ih).mpr
    (hall _ D.2 hc.regular.toLarge (Rise.outsideRising_of hc hd ih hn)))

#print axioms complete_iff_rising
end Ytosk.Inverse.Recurrence
