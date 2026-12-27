import Inverse.VaultRegularShort

/-! # Third-row expansion reduced to its root -/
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

open OrderProof ThirdRow

def AtCentre (M : Mat) (r n : Nat) :=
    Dec (expand M n) r ∧ (valuation (expand M n)).o r ≤ (valuation M).o r

def Centres := ∀ {M r L}, ThirdRow.Case M r L → Good3 M (valuation M) →
  ∀ n, AtCentre M r (n+2)

theorem of_regular (hg : Regular) : Terms := fun M hs => ⟨(hg M hs).ot_o,(hg M hs).ot_v⟩

theorem centres (hg : Regular) : Centres := by
  intro M r L h _ k
  obtain ⟨q,hq⟩ := h.prev
  have H : Scene M (expand M (k+3)) r L q (k+3) := ⟨h,hq,by omega,rfl⟩
  have hu := H.atRoot hg (matching hg _ h.std) rfl
  have hh := earlierStep (of_regular hg) h.std (Nat.le_succ (k+2)) (hg _ H.std)
  have hi : r < (expand M (k+2)).length := by have := (h.cut (by omega : 2 ≤ k+2)).size;omega
  exact ⟨hh.1.dec r hi,(hh.2 r hi).trans hu⟩

theorem third (good : Terms) (h : ThirdRow.Case M r L) (hg : Good3 M (valuation M))
    (hc : ∀ k, AtCentre M r (k+2)) (k : Nat) :
    Good3 (expand M (k+2)) (valuation (expand M (k+2))) := by
  obtain ⟨q,hq⟩ := h.prev
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have H : Scene M (expand M (k+2)) r L q (k+2) := ⟨h,hq,by omega,rfl⟩
    apply of_dec H.std (good _ H.std).ot_o
    intro i hi
    rcases Nat.lt_or_ge i (r+L) with hl|hl
    · exact (old good H hg (hc k) i hl).1
    cases k with
    | zero => exact copy2 good h hg i hl hi
    | succ k => exact ((h.copied (by omega : 2 ≤ k+2) (ih k (by omega))).2 i hl hi).2.2

#print axioms centres
#print axioms third

end Ytosk.Inverse.Regularity

