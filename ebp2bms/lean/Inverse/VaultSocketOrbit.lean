import Inverse.VaultSocketTree

/-! # Every diagonal whose row-one parent is the root, at arbitrary depth -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

open Incline.Projection (Diag)
variable (h : Diag P E d) (ha : Atomic P)

include h
theorem first : (trio.step E 1).1 = P := by
  rw [h.step 0,h.zero,Woods.lift_nil,List.append_nil]

include ha
theorem copy_atom (i : Nat) : Atomic (trio.step E (i+1)).1 :=
  atomic (h.step i) ha

theorem recurrence (i : Nat) :
    evaluate (expand E.1 (i+2)) = applyAt P (d+1) (evaluate (expand E.1 (i+1))) :=
  plug (h.step (i+1)) (trio.step E (i+2)).2 ha (trio.step E (i+1)).2 (copy_atom h ha i)

theorem orbit (i : Nat) : evaluate (expand E.1 (i+1)) =
    (applyAt P (d+1))^[i] (evaluate P) := by
  induction i with
  | zero => rw [show expand E.1 1 = P from first h];rfl
  | succ i ih => rw [recurrence h ha i,ih,Function.iterate_succ_apply']

def Converges (f : T → T) (x y : T) : Prop :=
  isOT y = true ∧ ∀ n : Nat, ∃ j : Nat, n < j ∧
    fs y (natT n) ≤ f^[j] x ∧ f^[j] x < y

theorem criterion :
    Remaining.At E.1 ↔ Converges (applyAt P (d+1)) (evaluate P) (evaluate E.1) := by
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  constructor
  · rintro ⟨_|j,hj,h₁,h₂⟩
    · omega
    rw [orbit h ha] at h₁ h₂
    exact ⟨j,by omega,h₁,h₂⟩
  rintro ⟨j,hj,h₁,h₂⟩
  exact ⟨j+1,by omega,by rw [orbit h ha];exact ⟨h₁,h₂⟩⟩

theorem action {B : trio.State} (hb : rank B < rank E) (hat : Atomic B.1) :
    evaluate (h.embed B hb).1 = applyAt P (d+1) (evaluate B.1) :=
  plug rfl (h.embed B hb).2 ha B.2 hat

#print axioms action
#print axioms orbit
#print axioms criterion
end Ytosk.Inverse.Socket
