import Inverse.VaultRegularDirect

/-! # One expansion from the previous copy count and the root inequality -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open ThirdRow OrderProof
variable (good : Terms) (H : ThirdRow.Case M r L) (hg : Good3 M (valuation M))
include good H hg
theorem extend (hp : Good3 (expand M (k+1)) (valuation (expand M (k+1))))
    (hc : AtCentre M r (k+2)) : Good3 (expand M (k+2)) (valuation (expand M (k+2))) := by
  obtain ⟨q,hq⟩ := H.prev
  have S : Scene M (expand M (k+2)) r L q (k+2) := ⟨H,hq,by omega,rfl⟩
  apply of_dec S.std (good _ S.std).ot_o
  intro i hi
  rcases Nat.lt_or_ge i (r+L) with hl|hl
  · exact (old good S hg hc i hl).1
  cases k with
  | zero => exact copy2 good H hg i hl hi
  | succ k => exact ((H.copied (by omega : 2 ≤ k+2) hp).2 i hl hi).2.2

theorem single : Good3 (expand M 1) (valuation (expand M 1)) := by
  rw [H.one_step];exact (shorter good H.std hg _).1

#print axioms extend

end Ytosk.Inverse.Regularity

